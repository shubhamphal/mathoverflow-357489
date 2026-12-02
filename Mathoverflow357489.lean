module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group
public import Mathoverflow357489.LabelledStructure

/-!
# MathOverflow 357489: Are most semigroups nilpotent of degree 3?

We give a complete, self-contained affirmative proof of the conjecture that asymptotically almost
all finite semigroups, up to isomorphism, are nilpotent of degree `3` (MathOverflow 357489, asked
by John C. Baez on April 14, 2020): if `S(n)` is the number of isomorphism classes of semigroups
of order `n` (OEIS A027851) and `S_3(n)` is the number of isomorphism classes of `3`-nilpotent
semigroups of order `n`, then `S_3(n) / S(n) -> 1` as `n -> infinity`, with the explicit
exponential rate `(S(n) - S_3(n)) / S_3(n) <= exp(-n / 3)` for all sufficiently large `n`.

Building on the structural and seven-fiber bounds in `Mathoverflow357489.LabelledStructure`, this
file proves:
1. A complete, self-contained formalization of the Kleitman-Rothschild-Spencer theorem (1976) that
   labelled `3`-nilpotent semigroups of order `n` have asymptotic density `1` among all labelled
   semigroups (OEIS A023814), with explicit rate `1 - O(exp(-4 n / 5))` (`labelledNil3_tendsto_one`,
   `eventually_labelledNonNil3_div_le`);
2. Baez's conjecture for isomorphism classes (`mathoverflow_357489`), its explicit `exp(-n / 3)`
   exponential convergence rate (`eventually_classesNonNil3_div_le`), and its strict index-`3`
   nilpotency refinement (`classesStrictNil3_tendsto_one`), via orbit-stabilizer combined with
   two-tier automorphism rigidity on the critical `q >= 1` peak window;
3. Asymptotic density `1` for `3`-nilpotent semigroups among equivalence classes up to isomorphism
   and anti-isomorphism, OEIS A001423 (`equivClassesNil3_tendsto_one`).
-/

@[expose] public section

namespace Mathoverflow357489

open Finset Filter Topology

/-- The number of isomorphism classes of binary operations on `Fin n` with property `P`. -/
noncomputable def classes (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b))

/-- Two binary operations on `Fin n` are isomorphic. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

section SmallM

/-! ### Section 5: Tight peak analysis, Kleitman-Rothschild-Spencer, and Baez's conjecture -/

/-- Image of subsets of `Fin N` of size `≤ k` has cardinality `≤ 2 * N ^ k` (`N ≥ 1`). -/
private lemma card_image_card_le_le {α : Type*} {N : ℕ} (hN : 1 ≤ N) (S : Finset α)
    (f : α → Finset (Fin N)) (k : ℕ) (hf : ∀ x ∈ S, (f x).card ≤ k) :
    (S.image f).card ≤ 2 * N ^ k := by
  classical
  have h1 : ((S.image f).filter fun T => T = ∅).card ≤ 1 :=
    (Finset.card_le_card (t := {∅}) fun T hT =>
      Finset.mem_singleton.mpr (Finset.mem_filter.mp hT).2).trans (by simp)
  have h2 : ((S.image f).filter fun T => ¬ T = ∅).card ≤ N ^ k := by
    rcases k with _ | k'
    · have hem : ((S.image f).filter fun T => ¬ T = ∅) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun T hT => by
          rcases Finset.mem_filter.mp hT with ⟨hi, hne⟩
          rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          exact hne (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hf x hx)))
      rw [hem]; simp
    · let imgFn : (Fin (k' + 1) → Fin N) → Finset (Fin N) := fun g => Finset.univ.image g
      have hsub : ((S.image f).filter fun T => ¬ T = ∅) ⊆ Finset.univ.image imgFn := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hi, hne⟩
        rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
        have hTk : Fintype.card (f x) ≤ k' + 1 := (Fintype.card_coe (f x)).trans_le (hf x hx)
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨e⟩ := Fintype.truncEquivFin (f x)
        let g : Fin (k' + 1) → Fin N := fun i =>
          if hi' : i.1 < Fintype.card (f x) then (e.symm ⟨i.1, hi'⟩).1 else u₀
        refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
        ext v; simp only [imgFn, Finset.mem_image, Finset.mem_univ, true_and, g]
        constructor
        · rintro ⟨i, rfl⟩
          split_ifs with hi'; exacts [(e.symm ⟨i.1, hi'⟩).2, hu₀]
        · intro hv
          refine ⟨⟨(e ⟨v, hv⟩).1, (e ⟨v, hv⟩).2.trans_le hTk⟩, ?_⟩
          rw [dif_pos (e ⟨v, hv⟩).2]; simp only [Fin.eta, Equiv.symm_apply_apply]
      calc ((S.image f).filter fun T => ¬ T = ∅).card
          ≤ (Finset.univ.image imgFn).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (k' + 1) → Fin N)).card := Finset.card_image_le
        _ = N ^ (k' + 1) := by simp
  have hadd := (Finset.card_filter_add_card_filter_not (s := S.image f) (fun T => T = ∅)).symm
  have hpos : 1 ≤ N ^ k := Nat.one_le_pow k N hN
  omega

/-- Elementary Stirling upper bound `log (N.choose m) ≤ m * (1 + log (N / m))` for `1 ≤ m ≤ N`. -/
private lemma log_choose_le {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    Real.log (Nat.choose N m : ℝ) ≤ (m : ℝ) * (1 + Real.log ((N : ℝ) / (m : ℝ))) := by
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hm.trans hmN)
  have hfp : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : (Nat.choose N m : ℝ) * (m.factorial : ℝ) ≤ (N : ℝ) ^ m := by
    rw [mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N m).symm.trans_le
      (Nat.descFactorial_le_pow N m)
  have h2 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) hmp.le m
  have h3 : (Nat.choose N m : ℝ) ≤ Real.exp (m : ℝ) * ((N : ℝ) / (m : ℝ)) ^ m := by
    rw [div_pow]
    have h2' : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) := (div_le_iff₀ hfp).mp h2
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hmp m)]
    have hm1 := mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg (α := ℝ) (Nat.choose N m))
    have hm2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (m : ℝ)).le
    linarith only [hm1, hm2,
      show (Nat.choose N m : ℝ) * (Real.exp (m : ℝ) * (m.factorial : ℝ)) =
        Real.exp (m : ℝ) * ((Nat.choose N m : ℝ) * (m.factorial : ℝ)) by ring]
  have hcp : (0 : ℝ) < (Nat.choose N m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmN)
  refine (Real.log_le_log hcp h3).trans (le_of_eq ?_)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]; ring

/-- Peak binomial bound: for `1 ≤ m` and `m ≤ 11/20 * N / L`, `log (N.choose m) ≤ N / 1000`. -/
private lemma log_choose_peak_le {N m : ℕ} (hL1 : 100000 ≤ Real.log (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hm : 1 ≤ m)
    (hm_lo : 9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ)) :
    Real.log (Nat.choose N m : ℝ) ≤ 1 / 1000 * (N : ℝ) := by
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := by linarith only [hL1]
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmN : m ≤ N := Nat.cast_le.mp (hm_hi.trans (by
    rw [div_le_iff₀ hLpos]
    linarith only [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith only [hL1]) hNpos.le]))
  have hNm : (N : ℝ) / (m : ℝ) ≤ 4 * L := by
    rw [div_le_iff₀ hmp]
    have h0 := (div_le_iff₀ hLpos).mp hm_lo
    linarith only [h0, mul_nonneg hmp.le hLpos.le]
  have hlogNm : 1 + Real.log ((N : ℝ) / (m : ℝ)) ≤ 1 / 600 * L := by
    have h1 : Real.log ((N : ℝ) / (m : ℝ)) ≤ Real.log 2 + Real.log (2 * L) := by
      refine (Real.log_le_log (by positivity) hNm).trans (le_of_eq ?_)
      rw [show 4 * L = 2 * (2 * L) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h2 : Real.log (2 * L) < 1 / 40000 * L := (div_lt_iff₀ hLpos).mp hrat
    have h3 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith only [h1, h2, h3, hL1]
  have hstep := (log_choose_le hm hmN).trans
    (mul_le_mul_of_nonneg_left hlogNm hmp.le)
  have hmL : (m : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
  linarith only [hstep, hmL, hNpos,
    show (m : ℝ) * (1 / 600 * L) = 1 / 600 * ((m : ℝ) * L) by ring]

/-- Constant-action lemma for `dParam op A = 0`: there exists a single element `z : Fin N` with
`op x b = z = op b x` for all `x ∈ A, b ∈ coreB0 op A`, and `op b₁ b₂ = op u z` for all
`b₁, b₂ ∈ coreB0 op A` and every `u ∈ A` (valid for arbitrary `q = (remB1 op A).card`). -/
lemma dParam_zero_action {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (ha : Assoc op) (hA : A.Nonempty) (hd : dParam op A = 0) :
    ∃ z : Fin N,
      (∀ x ∈ A, ∀ b ∈ coreB0 op A, op x b = z) ∧
      (∀ b ∈ coreB0 op A, ∀ x ∈ A, op b x = z) ∧
      (∀ b₁ ∈ coreB0 op A, ∀ b₂ ∈ coreB0 op A, ∀ u ∈ A, op b₁ b₂ = op u z) := by
  classical
  set B₀ := coreB0 op A
  rcases hA with ⟨x₀, hx₀⟩
  have hmemB : ∀ u ∈ A, ∀ v ∈ A, op u v ∈ B₀ := fun u hu v hv =>
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  set b₀ := op x₀ x₀
  have hb₀ : b₀ ∈ B₀ := hmemB x₀ hx₀ x₀ hx₀
  have hmx : max (B₀.image fun b (x : {x // x ∈ A}) => op x.1 b).card
      (B₀.image fun b (x : {x // x ∈ A}) => op b x.1).card ≤ 1 := by
    have hd' : max (B₀.image fun b (x : {x // x ∈ A}) => op x.1 b).card
        (B₀.image fun b (x : {x // x ∈ A}) => op b x.1).card - 1 = 0 := hd
    exact Nat.sub_eq_zero_iff_le.mp hd'
  have hcL : (B₀.image fun b (x : {x // x ∈ A}) => op x.1 b).card ≤ 1 :=
    (le_max_left _ _).trans hmx
  have hcR : (B₀.image fun b (x : {x // x ∈ A}) => op b x.1).card ≤ 1 :=
    (le_max_right _ _).trans hmx
  have hL : ∀ x ∈ A, ∀ b ∈ B₀, op x b = op x b₀ := fun x hx b hb =>
    congr_fun (Finset.card_le_one.mp hcL _ (Finset.mem_image_of_mem _ hb) _
      (Finset.mem_image_of_mem _ hb₀)) ⟨x, hx⟩
  have hR : ∀ b ∈ B₀, ∀ x ∈ A, op b x = op b₀ x := fun b hb x hx =>
    congr_fun (Finset.card_le_one.mp hcR _ (Finset.mem_image_of_mem _ hb) _
      (Finset.mem_image_of_mem _ hb₀)) ⟨x, hx⟩
  refine ⟨op b₀ x₀, ?_, ?_, ?_⟩
  · intro x hx b hb
    calc op x b = op x (op x₀ x₀) := hL x hx b hb
      _ = op (op x x₀) x₀ := (ha x x₀ x₀).symm
      _ = op b₀ x₀ := hR _ (hmemB x hx x₀ hx₀) x₀ hx₀
  · intro b hb x hx
    calc op b x = op (op x₀ x₀) x := hR b hb x hx
      _ = op x₀ (op x₀ x) := ha x₀ x₀ x
      _ = op x₀ (op x₀ x₀) := hL x₀ hx₀ _ (hmemB x₀ hx₀ x hx)
      _ = op b₀ x₀ := (ha x₀ x₀ x₀).symm
  · intro b₁ hb₁ b₂ hb₂ u hu
    have hAB : ∀ x ∈ A, ∀ b ∈ B₀, op x b = op b₀ x₀ := fun x hx b hb => by
      rw [hL x hx b hb]; change op x (op x₀ x₀) = _; rw [← ha]
      exact hR _ (hmemB x hx x₀ hx₀) x₀ hx₀
    have huz : ∀ v ∈ A, op v (op b₀ x₀) = op (op b₀ x₀) x₀ := fun v hv => by
      rw [← ha v b₀ x₀, hAB v hv b₀ hb₀]
    rcases Finset.mem_image.mp hb₁ with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [ha x y b₂, hAB y hy b₂ hb₂, huz x hx, huz u hu]

/-- Canonical `ValidFrame` for `dParam op A = 0` built from a single `x₀ ∈ A` and `b₀ = op x₀ x₀`,
whose `frameSide` is constantly equal to `z`. -/
private lemma validFrame_of_dParam_zero {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    {x₀ z : Fin N} (hx₀ : x₀ ∈ A)
    (hAB : ∀ x ∈ A, ∀ b ∈ coreB0 op A, op x b = z)
    (hBA : ∀ b ∈ coreB0 op A, ∀ x ∈ A, op b x = z) :
    let fr : ClassFrame N 0 :=
      (∅, ∅, fun _ => x₀, fun _ => x₀, fun _ => op x₀ x₀,
       fun _ => x₀, fun _ => x₀, fun _ => op x₀ x₀)
    ValidFrame op A fr ∧ ∀ p ∈ frameSide (coreB0 op A) fr, op p.1 p.2 = z := by
  have hb₀ : op x₀ x₀ ∈ coreB0 op A :=
    Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩, rfl⟩
  refine ⟨⟨Finset.empty_subset _, le_rfl, Finset.empty_subset _, le_rfl,
    fun _ => ⟨hx₀, hx₀, rfl, hb₀⟩, fun _ => ⟨hx₀, hx₀, rfl, hb₀⟩,
    fun _ _ => ⟨0, fun _ hs => absurd hs (Finset.notMem_empty _)⟩,
    fun b₁ hb₁ b₂ hb₂ _ x hx => (hAB x hx b₁ hb₁).trans (hAB x hx b₂ hb₂).symm,
    fun _ _ => ⟨0, fun _ hs => absurd hs (Finset.notMem_empty _)⟩,
    fun b₁ hb₁ b₂ hb₂ _ x hx => (hBA b₁ hb₁ x hx).trans (hBA b₂ hb₂ x hx).symm,
    Or.inl (Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hb₀⟩)⟩, ?_⟩
  intro p hp
  simp only [frameSide, Finset.empty_union, Finset.union_empty, Finset.mem_union,
    Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨⟨_, h1⟩, hb⟩ | ⟨hb, ⟨_, h2⟩⟩
  · rw [← h1]; exact hAB x₀ hx₀ p.2 hb
  · rw [← h2]; exact hBA p.1 hb x₀ hx₀

/-- Sub-factorial bound on non-`Nil3` peak semigroups with `q = 0` (`remB1 op A = ∅`), covering
both `d = 0` (where `z ∈ B₀` forces `Nil3 op`, while `z ∈ A` determines `z`'s entire row and
column) and `d ≥ 1` (where the Stage-2 cell restriction saves `≥ 1.7 d N log N`). -/
private lemma card_peak_q_zero_nonNil3_le {N : ℕ}
    (hL1 : 100000 ≤ Real.log (N : ℝ)) (hNL4 : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (P : SmallParams) (hm_sm : Dε * (P.m₁ + P.q) ≤ N)
    (hm_lo : 9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ))
    (hm_hi : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ))
    (hq0 : P.q = 0)
    (S : Finset (Fin N → Fin N → Fin N))
    (hS : ∀ op ∈ S, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
      paramsOf op (maxIndepSet op) = P ∧ ¬ Nil3 op) :
    (S.card : ℝ) ≤ Real.exp (-(3 / 2) * (N : ℝ) * Real.log (N : ℝ)) * (F0 N : ℝ) := by
  classical
  by_cases hne : S.card = 0
  · rw [hne, Nat.cast_zero]; positivity
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := by linarith only [hL1]
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos hLpos 4) hNL4
  have h10kL2 : 10000 * L ^ 2 ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    linarith only [mul_le_mul_of_nonneg_right t1 (sq_nonneg L), hNL4,
      show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hN100k : (100000 : ℝ) ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hN2 : 2 ≤ N := Nat.cast_le.mp (show (2 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hm1_pos_r : (1 : ℝ) ≤ (P.m₁ : ℝ) := le_trans
    (by rw [le_div_iff₀ hLpos]; nlinarith only [h10kL2, hL1]) hm_lo
  have hm1 : 1 ≤ P.m₁ := by exact_mod_cast hm1_pos_r
  have hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / 1000 := by
    have hD : (1000 : ℝ) ≤ (Dε : ℝ) := thousand_le_Dε
    have h1 : (Dε : ℝ) * (P.m₁ : ℝ) ≤ (N : ℝ) := by
      have : Dε * P.m₁ ≤ N := by rw [hq0, add_zero] at hm_sm; exact hm_sm
      exact_mod_cast this
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h1, mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) P.m₁)]
  have hm1_N : P.m₁ < N := by
    exact_mod_cast (show (P.m₁ : ℝ) < (N : ℝ) by linarith only [hm1_D, hNpos])
  set a := N - P.m₁
  have ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ) := by
    rw [Nat.cast_sub hm1_N.le]; linarith only [hm1_D, hNpos]
  have ha2 : 2 ≤ a := Nat.cast_le.mp (show (2 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN100k])
  have hlogm_ge : 95 / 100 * L ≤ Real.log (P.m₁ : ℝ) := by
    have h1 : (N : ℝ) / (3 * L) ≤ (P.m₁ : ℝ) := le_trans
      (by rw [div_le_div_iff₀ (by positivity) hLpos]; nlinarith only [hNpos, hLpos]) hm_lo
    refine le_trans ?_ (Real.log_le_log (by positivity) h1)
    rw [Real.log_div hNpos.ne' (by positivity),
      show 3 * L = (3 / 2) * (2 * L) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h2 : Real.log (2 * L) < 1 / 40000 * L := (div_lt_iff₀ hLpos).mp hrat
    have h3 : Real.log (3 / 2 : ℝ) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hdef : Real.log (N : ℝ) = L := rfl
    linarith only [hdef, h2, h3, hL1]
  have hch := log_choose_peak_le hL1 hrat hNpos hm1 hm_lo hm_hi
  have hphi : (a : ℝ) ^ 2 * Real.log (P.m₁ : ℝ) ≤ Real.log (F0 N : ℝ) := by
    simpa only [phi, a, Nat.cast_sub hm1_N.le] using phi_le_log_F0 hm1 hm1_N
  have hF0p : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos hN2)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  -- Helper: when `q = 0` and `IsMulIndep op A`, `A = B₀ᶜ` and `A.card = a`.
  have hpart0 : ∀ op ∈ S, let B₀ := coreB0 op (maxIndepSet op)
      B₀.card = P.m₁ ∧ maxIndepSet op = B₀ᶜ ∧ (maxIndepSet op).card = a ∧
      (∀ v : Fin N, v ∈ maxIndepSet op ∨ v ∈ B₀) := fun op hop => by
    obtain ⟨_, hi, hp, _⟩ := hS op hop
    set A := maxIndepSet op; set B₀ := coreB0 op A
    have hBc : B₀.card = P.m₁ := congr_arg SmallParams.m₁ hp
    have hrem : remB1 op A = ∅ := Finset.card_eq_zero.mp
      ((congr_arg SmallParams.q hp).trans hq0)
    have hdisj : ∀ v ∈ B₀, v ∉ A := fun v hv hvA => by
      rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, hxy, rfl⟩
      exact hi x (Finset.mem_product.mp hxy).1 y (Finset.mem_product.mp hxy).2 hvA
    have hor : ∀ v : Fin N, v ∈ A ∨ v ∈ B₀ := fun v => by
      by_cases hvA : v ∈ A; · exact Or.inl hvA
      · right; by_contra hvB
        have : v ∈ remB1 op A := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvA, hvB⟩
        rw [hrem] at this; exact Finset.notMem_empty v this
    have hAeq : A = B₀ᶜ := by
      ext v; rw [Finset.mem_compl]
      exact ⟨fun h hB => hdisj v hB h, fun h => (hor v).resolve_right h⟩
    have hAc : A.card = a := by
      have := card_partition_smallM hi; rw [hBc, hrem, Finset.card_empty] at this; omega
    exact ⟨hBc, hAeq, hAc, hor⟩
  have hBimg : (S.image fun op => coreB0 op (maxIndepSet op)).card ≤ Nat.choose N P.m₁ := by
    refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin N)).powersetCard P.m₁) ?_).trans
      (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
    intro B hB; rcases Finset.mem_image.mp hB with ⟨op, hop, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hpart0 op hop).1⟩
  rcases Nat.eq_zero_or_pos P.d with hd0 | hd1
  · -- Case `q = 0, d = 0`: `z ∈ B₀` implies `Nil3 op` (excluded); `z ∈ A` fixes row/col of `z`!
    have hnat : S.card ≤ Nat.choose N P.m₁ * (N ^ 2 * P.m₁ ^ ((a - 1) ^ 2)) := by
      refine card_le_mul_of_key S (fun op => coreB0 op (maxIndepSet op)) _ _ hBimg
        fun op₀ hop₀ => ?_
      set B₀ := coreB0 op₀ (maxIndepSet op₀); set A := B₀ᶜ
      have hp0 := hpart0 op₀ hop₀
      have hAc : A.card = a := (congr_arg Finset.card hp0.2.1).symm.trans hp0.2.2.1
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      set S₁ := S.filter fun op => coreB0 op (maxIndepSet op) = B₀
      have hz_ex : ∀ op ∈ S₁, ∃ zb : Fin N × Fin N, zb.1 ∈ A ∧ zb.2 ∈ B₀ ∧
          (∀ x ∈ A, ∀ b ∈ B₀, op x b = zb.1) ∧ (∀ b ∈ B₀, ∀ x ∈ A, op b x = zb.1) ∧
          (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, op b₁ b₂ = zb.2) ∧
          (∀ v ∈ A, op v zb.1 = zb.2 ∧ op zb.1 v = zb.2) := fun op hop => by
        rcases Finset.mem_filter.mp hop with ⟨hopS, hBe⟩
        obtain ⟨ha, _, hp, hnnil⟩ := hS op hopS
        have hpo := hpart0 op hopS
        have hAe : maxIndepSet op = A := hpo.2.1.trans (congr_arg Compl.compl hBe)
        have hBo : coreB0 op A = B₀ := hAe ▸ hBe
        have hd_op : dParam op A = 0 := by
          rw [← hAe]; exact (congr_arg SmallParams.d hp).trans hd0
        obtain ⟨z, hAB, hBA, hBB⟩ := dParam_zero_action ha hAne hd_op
        rw [hBo] at hAB hBA hBB
        rcases hAne with ⟨x₀, hx₀⟩
        have hAB_or : ∀ t : Fin N, t ∈ A ∨ t ∈ B₀ := fun t => by
          have ht := hpo.2.2.2 t; rwa [hAe, hBo] at ht
        have hzA : z ∈ A := by
          by_cases hzB : z ∈ B₀
          · exfalso; refine hnnil ⟨ha, z, fun u v w => ?_⟩
            have huv : op u v ∈ B₀ := by
              rcases hAB_or u with hu | hu <;> rcases hAB_or v with hv | hv
              · exact hBo ▸ Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
              · rw [hAB u hu v hv]; exact hzB
              · rw [hBA u hu v hv]; exact hzB
              · rw [hBB u hu v hv x₀ hx₀, hAB x₀ hx₀ z hzB]; exact hzB
            rcases hAB_or w with hw | hw
            · exact hBA _ huv w hw
            · rw [hBB _ huv w hw x₀ hx₀, hAB x₀ hx₀ z hzB]
          · exact (hAB_or z).resolve_right hzB
        set bs := op x₀ z
        have hbs : bs ∈ B₀ :=
          hBo ▸ Finset.mem_image.mpr ⟨(x₀, z), Finset.mem_product.mpr ⟨hx₀, hzA⟩, rfl⟩
        have hb₀ : op x₀ x₀ ∈ B₀ :=
          hBo ▸ Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩, rfl⟩
        have hvz : ∀ v ∈ A, op v z = bs := fun v hv => by
          have e1 := hBB (op x₀ x₀) hb₀ (op x₀ x₀) hb₀ v hv
          have e2 := hBB (op x₀ x₀) hb₀ (op x₀ x₀) hb₀ x₀ hx₀
          exact e1.symm.trans e2
        have hzv : ∀ v ∈ A, op z v = bs := fun v hv => by
          calc op z v = op (op x₀ (op x₀ x₀)) v := by rw [hAB x₀ hx₀ _ hb₀]
            _ = op x₀ (op (op x₀ x₀) v) := ha _ _ _
            _ = op x₀ z := by rw [hBA _ hb₀ v hv]
        exact ⟨(z, bs), hzA, hbs, hAB, hBA, fun b₁ h1 b₂ h2 => hBB b₁ h1 b₂ h2 x₀ hx₀,
          fun v hv => ⟨hvz v hv, hzv v hv⟩⟩
      let zbOf : (Fin N → Fin N → Fin N) → Fin N × Fin N := fun op =>
        if h : op ∈ S₁ then (hz_ex op h).choose else (⟨0, hN1⟩, ⟨0, hN1⟩)
      refine card_le_mul_of_key S₁ zbOf (N ^ 2) _
        ((Finset.card_le_card (t := Finset.univ) fun _ _ => Finset.mem_univ _).trans
          (by simp [sq])) fun op₁ hop₁ => ?_
      set zb := (hz_ex op₁ hop₁).choose
      have hzb1 := (hz_ex op₁ hop₁).choose_spec
      set S₂ := S₁.filter fun op => zbOf op = zbOf op₁
      let Dom := (A.erase zb.1) ×ˢ (A.erase zb.1)
      have hDom : Dom.card = (a - 1) ^ 2 := by
        rw [Finset.card_product, Finset.card_erase_of_mem hzb1.1, hAc, sq]
      refine (card_le_prod_of_palette S₂ Dom (fun op p => op p.1 p.2) (fun _ => B₀)
        (fun _ => P.m₁) (fun x hx y hy hag => ?_) (fun op hop p hp => ?_)
        (fun _ _ => hp0.1.le)).trans (by rw [Finset.prod_const, hDom])
      · rcases Finset.mem_filter.mp hx with ⟨hx1, hxe⟩
        rcases Finset.mem_filter.mp hy with ⟨hy1, hye⟩
        have hzx := (hz_ex x hx1).choose_spec; have hzy := (hz_ex y hy1).choose_spec
        have ex : (hz_ex x hx1).choose = zb := by simpa [zbOf, dif_pos hx1, dif_pos hop₁] using hxe
        have ey : (hz_ex y hy1).choose = zb := by simpa [zbOf, dif_pos hy1, dif_pos hop₁] using hye
        rw [ex] at hzx; rw [ey] at hzy
        funext u v
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · by_cases huz : u = zb.1
          · rw [huz, (hzx.2.2.2.2.2 v hvA).2, (hzy.2.2.2.2.2 v hvA).2]
          · by_cases hvz : v = zb.1
            · rw [hvz, (hzx.2.2.2.2.2 u huA).1, (hzy.2.2.2.2.2 u huA).1]
            · exact hag (u, v) (Finset.mem_product.mpr
                ⟨Finset.mem_erase.mpr ⟨huz, huA⟩, Finset.mem_erase.mpr ⟨hvz, hvA⟩⟩)
        · have hvB : v ∈ B₀ := by simpa [A] using hvA
          rw [hzx.2.2.1 u huA v hvB, hzy.2.2.1 u huA v hvB]
        · have huB : u ∈ B₀ := by simpa [A] using huA
          rw [hzx.2.2.2.1 u huB v hvA, hzy.2.2.2.1 u huB v hvA]
        · have huB : u ∈ B₀ := by simpa [A] using huA
          have hvB : v ∈ B₀ := by simpa [A] using hvA
          rw [hzx.2.2.2.2.1 u huB v hvB, hzy.2.2.2.2.1 u huB v hvB]
      · rcases Finset.mem_filter.mp hop with ⟨hop1, _⟩
        rcases Finset.mem_filter.mp hop1 with ⟨hopS, hBe⟩
        have hAe : maxIndepSet op = A := (hpart0 op hopS).2.1.trans (congr_arg Compl.compl hBe)
        rw [← hBe, hAe]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_product.mp hp).1,
           Finset.mem_of_mem_erase (Finset.mem_product.mp hp).2⟩, rfl⟩
    rw [← Real.log_le_log_iff hSpos (by positivity),
      Real.log_mul (Real.exp_pos _).ne' hF0p.ne', Real.log_exp]
    refine (Real.log_le_log hSpos (Nat.cast_le.mpr hnat)).trans ?_
    have hchp : (0 : ℝ) < (Nat.choose N P.m₁ : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hm1_N.le)
    push_cast
    rw [Real.log_mul hchp.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast
    have hsav : 17 / 10 * (N : ℝ) * L ≤ (2 * (a : ℝ) - 1) * Real.log (P.m₁ : ℝ) := by
      have h1 : 19 / 10 * (N : ℝ) ≤ 2 * (a : ℝ) - 1 := by linarith only [ha_ge, hN100k]
      have hm := mul_le_mul h1 hlogm_ge (by positivity) (by linarith only [h1, hNpos])
      linarith only [hm, mul_nonneg hNpos.le hLpos.le,
        show 19 / 10 * (N : ℝ) * (95 / 100 * L) = 361 / 200 * ((N : ℝ) * L) by ring]
    have hexp : ((a : ℝ) - 1) ^ 2 * Real.log (P.m₁ : ℝ) =
        (a : ℝ) ^ 2 * Real.log (P.m₁ : ℝ) - (2 * (a : ℝ) - 1) * Real.log (P.m₁ : ℝ) := by ring
    have hd : Real.log (N : ℝ) = L := rfl
    have hov : 1 / 1000 * (N : ℝ) + 2 * L ≤ 1 / 10 * (N : ℝ) * L := by
      nlinarith only [hL1, hN100k]
    linarith only [hch, hphi, hsav, hexp, hd, hov, mul_nonneg hNpos.le hLpos.le]
  · -- Case `q = 0, d ≥ 1`: Stage-2 cell restriction saves `≥ 1.7 d N log N` against `≤ 4 d N`!
    obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hd_lt : P.d < P.m₁ := by
      have hp := (hS op_w hop_w).2.2.1
      have hneA : (maxIndepSet op_w).Nonempty :=
        Finset.card_pos.mp (by rw [(hpart0 op_w hop_w).2.2.1]; omega)
      have hd0 := dParam_lt_coreB0 (op := op_w) hneA
      have e1 : dParam op_w (maxIndepSet op_w) = P.d := congr_arg SmallParams.d hp
      have e2 : (coreB0 op_w (maxIndepSet op_w)).card = P.m₁ := congr_arg SmallParams.m₁ hp
      omega
    set bd := 2 * P.d + 1
    set kept := (a - bd) ^ 2
    have hnat : S.card ≤ Nat.choose N P.m₁ * (4 * N ^ (8 * P.d + 6) *
        (N ^ (2 * P.m₁ * bd) * ((P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - kept)))) := by
      refine card_le_mul_of_key S (fun op => coreB0 op (maxIndepSet op)) _ _ hBimg
        fun op₀ hop₀ => ?_
      set B₀ := coreB0 op₀ (maxIndepSet op₀); set A := B₀ᶜ
      have hp0 := hpart0 op₀ hop₀
      have hAc : A.card = a := (congr_arg Finset.card hp0.2.1).symm.trans hp0.2.2.1
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      set S₁ := S.filter fun op => coreB0 op (maxIndepSet op) = B₀
      have hfr : ∀ op ∈ S₁, ∃ fr : ClassFrame N P.d, ValidFrame op A fr := fun op hop => by
        rcases Finset.mem_filter.mp hop with ⟨hopS, hBe⟩
        have hAe : maxIndepSet op = A := (hpart0 op hopS).2.1.trans (congr_arg Compl.compl hBe)
        have hd : dParam op A = P.d := hAe ▸ congr_arg SmallParams.d (hS op hopS).2.2.1
        obtain ⟨fr, hvf⟩ := exists_validFrame op A hAne
        exact hd ▸ (⟨fr, hvf⟩ : ∃ fr : ClassFrame N (dParam op A), ValidFrame op A fr)
      let z0 : Fin N := ⟨0, hN1⟩
      let dflt : ClassFrame N P.d :=
        (∅, ∅, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0)
      let frOf : (Fin N → Fin N → Fin N) → ClassFrame N P.d := fun op =>
        if h : op ∈ S₁ then (hfr op h).choose else dflt
      have hfr_img : (S₁.image frOf).card ≤ 4 * N ^ (8 * P.d + 6) := by
        have h1 : (S₁.image fun op => (frOf op).1).card ≤ 2 * N ^ P.d :=
          card_image_card_le_le hN1 S₁ _ P.d fun op hop => by
            dsimp only [frOf]; rw [dif_pos hop]; exact (hfr op hop).choose_spec.2.1
        have h2 : (S₁.image fun op => (frOf op).2.1).card ≤ 2 * N ^ P.d :=
          card_image_card_le_le hN1 S₁ _ P.d fun op hop => by
            dsimp only [frOf]; rw [dif_pos hop]; exact (hfr op hop).choose_spec.2.2.2.1
        have h3 : (S₁.image fun op => (frOf op).2.2).card ≤ N ^ (6 * (P.d + 1)) :=
          (Finset.card_le_card (t := Finset.univ) fun _ _ => Finset.mem_univ _).trans (by
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
            exact le_of_eq (by simp only [← pow_add]; congr 1; ring))
        have hsub : S₁.image frOf ⊆ (S₁.image fun op => (frOf op).1) ×ˢ
            ((S₁.image fun op => (frOf op).2.1) ×ˢ (S₁.image fun op => (frOf op).2.2)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨op, hop, rfl⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop,
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop, Finset.mem_image_of_mem _ hop⟩⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_product, Finset.card_product]
        refine (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans (le_of_eq ?_)
        rw [show 8 * P.d + 6 = P.d + P.d + 6 * (P.d + 1) by ring, pow_add, pow_add]; ring
      refine card_le_mul_of_key S₁ frOf _ _ hfr_img fun op₁ hop₁ => ?_
      set fr := (hfr op₁ hop₁).choose
      have hvf1 := (hfr op₁ hop₁).choose_spec
      set S₂ := S₁.filter fun op => frOf op = frOf op₁
      have hside_c : (frameSide B₀ fr).card ≤ 2 * P.m₁ * bd := by
        have hBo : coreB0 op₁ A = B₀ := by
          rcases Finset.mem_filter.mp hop₁ with ⟨hS', hBe⟩
          have hAe := (hpart0 op₁ hS').2.1.trans (congr_arg Compl.compl hBe)
          exact (congr_arg (coreB0 op₁) hAe.symm).trans hBe
        have hsc := card_frameSide_le hvf1; rwa [hBo, hp0.1] at hsc
      refine (card_le_pow_mul_of_restrict S₂ (frameSide B₀ fr) (fun op p => op p.1 p.2)
        (fun _ => Finset.univ) N _ (fun _ _ _ _ => Finset.mem_univ _)
        (fun _ _ => by simp) fun op₂ hop₂ => ?_).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN1 hside_c))
      rw [Finset.filter_congr_decidable (s := S₂)]
      set S₃ := S₂.filter fun op => ∀ p ∈ frameSide B₀ fr, op p.1 p.2 = op₂ p.1 p.2
      have hmem3 : ∀ op ∈ S₃, Assoc op ∧ coreB0 op A = B₀ ∧ ValidFrame op A fr := fun op hop => by
        rcases Finset.mem_filter.mp hop with ⟨h2, _⟩
        rcases Finset.mem_filter.mp h2 with ⟨h1, hfe⟩
        rcases Finset.mem_filter.mp h1 with ⟨hS', hBe⟩
        have hAe := (hpart0 op hS').2.1.trans (congr_arg Compl.compl hBe)
        have hfe' : (hfr op h1).choose = fr := by simpa [frOf, dif_pos h1, dif_pos hop₁] using hfe
        exact ⟨(hS op hS').1, (congr_arg (coreB0 op) hAe.symm).trans hBe,
          hfe' ▸ (hfr op h1).choose_spec⟩
      let Bdr := frameBdr A fr
      let IntK := (A \ frameBdrR fr) ×ˢ (A \ frameBdrC fr)
      have hkept_le : kept ≤ IntK.card := by
        rw [Finset.card_product]; dsimp only [kept]; rw [sq]
        have r1 : a - bd ≤ (A \ frameBdrR fr).card :=
          (Nat.sub_le_sub_left (card_frameBdrR_le hvf1) a).trans
            (hAc ▸ Finset.le_card_sdiff (frameBdrR fr) A)
        have c1 : a - bd ≤ (A \ frameBdrC fr).card :=
          (Nat.sub_le_sub_left (card_frameBdrC_le hvf1) a).trans
            (hAc ▸ Finset.le_card_sdiff (frameBdrC fr) A)
        exact Nat.mul_le_mul r1 c1
      have hBdr_sub : Bdr ⊆ A ×ˢ A := by
        have hR : frameBdrR fr ⊆ A := Finset.union_subset hvf1.1 fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hvf1.2.2.2.2.2.1 i).2.1
        have hC : frameBdrC fr ⊆ A := Finset.union_subset
          (fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hvf1.2.2.2.2.1 i).1)
          hvf1.2.2.1
        exact Finset.union_subset (Finset.product_subset_product_left hR)
          (Finset.product_subset_product_right hC)
      have hdisjBI : Disjoint Bdr IntK := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_product.mp h2 with ⟨hr, hc⟩
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_product.mp h).1
        · exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_product.mp h).2
      have hsumBI : Bdr.card + IntK.card = a ^ 2 := by
        rw [← Finset.card_union_of_disjoint hdisjBI]
        have heq : Bdr ∪ IntK = A ×ˢ A := by
          refine Finset.Subset.antisymm (Finset.union_subset hBdr_sub
            (Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset)) fun p hp => ?_
          rcases Finset.mem_product.mp hp with ⟨hr, hc⟩
          by_cases h1 : p.1 ∈ frameBdrR fr
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, hc⟩))
          · by_cases h2 : p.2 ∈ frameBdrC fr
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hr, h2⟩))
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hr, h1⟩, Finset.mem_sdiff.mpr ⟨hc, h2⟩⟩)
        rw [heq, Finset.card_product, hAc, sq]
      refine (card_le_pow_mul_of_restrict S₃ Bdr (fun op p => op p.1 p.2) (fun _ => B₀) P.m₁
        ((P.m₁ - P.d) ^ IntK.card)
        (fun op hop p hp => (hmem3 op hop).2.1 ▸ Finset.mem_image.mpr ⟨p, hBdr_sub hp, rfl⟩)
        (fun _ _ => hp0.1.le) fun op₃ hop₃ => ?_).trans ?_
      · rw [Finset.filter_congr_decidable (s := S₃)]
        set S₄ := S₃.filter fun op => ∀ p ∈ Bdr, op p.1 p.2 = op₃ p.1 p.2
        have hm3 := hmem3 op₃ hop₃
        have hcell3 := (ab0_eq_and_cell hm3.1 hm3.1 hm3.2.1 hm3.2.1 hm3.2.2 hm3.2.2
          (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2
        have hpA_of : ∀ p ∈ IntK, p.1 ∈ A ∧ p.2 ∈ A := fun p hp =>
          ⟨Finset.sdiff_subset (Finset.mem_product.mp hp).1,
           Finset.sdiff_subset (Finset.mem_product.mp hp).2⟩
        refine (card_le_prod_of_palette S₄ IntK (fun op p => op p.1 p.2)
          (fun p => B₀.filter fun b =>
            (∀ s ∈ fr.1, op₃ s b = op₃ (op₃ s p.1) p.2) ∧
            (∀ s ∈ fr.2.1, op₃ b s = op₃ p.1 (op₃ p.2 s)))
          (fun _ => P.m₁ - P.d) ?_ ?_
          (fun p hp => hp0.1 ▸ hcell3 p.1 (hpA_of p hp).1 p.2 (hpA_of p hp).2)).trans
          (by rw [Finset.prod_const])
        · intro x hx y hy hag
          rcases Finset.mem_filter.mp hx with ⟨hx3, hxb⟩
          rcases Finset.mem_filter.mp hy with ⟨hy3, hyb⟩
          have hmx := hmem3 x hx3; have hmy := hmem3 y hy3
          have hside : ∀ p ∈ frameSide B₀ fr, x p.1 p.2 = y p.1 p.2 := fun p hp =>
            ((Finset.mem_filter.mp hx3).2 p hp).trans ((Finset.mem_filter.mp hy3).2 p hp).symm
          have hbdr : ∀ p ∈ Bdr, x p.1 p.2 = y p.1 p.2 := fun p hp =>
            (hxb p hp).trans (hyb p hp).symm
          obtain ⟨hAB, hBA, _⟩ := ab0_eq_and_cell hmx.1 hmy.1 hmx.2.1 hmy.2.1 hmx.2.2 hmy.2.2
            hside hbdr
          have hAA : ∀ u ∈ A, ∀ v ∈ A, x u v = y u v := fun u hu v hv => by
            by_cases h1 : u ∈ frameBdrR fr
            · exact hbdr (u, v) (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, hv⟩))
            · by_cases h2 : v ∈ frameBdrC fr
              · exact hbdr (u, v) (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu, h2⟩))
              · exact hag (u, v) (Finset.mem_product.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hu, h1⟩, Finset.mem_sdiff.mpr ⟨hv, h2⟩⟩)
          have hAC : Aᶜ \ B₀ = ∅ := by simp [A]
          exact op_eq_of_smallM_blocks hmx.1 hmy.1 hmx.2.1 hmy.2.1
            (by simp [hAC]) (by simp [hAC]) (by simp [hAC]) (by simp [hAC]) (by simp [hAC])
            (fun _ hv => absurd hv (Finset.notMem_empty _))
            (fun _ hv => absurd hv (Finset.notMem_empty _)) hAB hBA hAA
        · intro op hop p hp
          rcases Finset.mem_filter.mp hop with ⟨hop3, hopb⟩
          have hmo := hmem3 op hop3
          exact (ab0_eq_and_cell hmo.1 hm3.1 hmo.2.1 hm3.2.1 hmo.2.2 hm3.2.2
            (fun q hq => ((Finset.mem_filter.mp hop3).2 q hq).trans
              ((Finset.mem_filter.mp hop₃).2 q hq).symm) hopb).2.2.1
            p.1 (hpA_of p hp).1 p.2 (hpA_of p hp).2
      · rw [mul_comm (P.m₁ ^ Bdr.card), show Bdr.card = a ^ 2 - IntK.card by omega]
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkept_le
        have hka : kept + t ≤ a ^ 2 := by omega
        rw [ht, pow_add, mul_assoc,
          show a ^ 2 - kept = t + (a ^ 2 - (kept + t)) by omega, pow_add]
        exact Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) t))
    -- Log arithmetic for `q = 0, d ≥ 1`: saves `≥ 1.7 * d * N * L` vs overhead `≤ 4 * d * N`!
    rw [← Real.log_le_log_iff hSpos (by positivity),
      Real.log_mul (Real.exp_pos _).ne' hF0p.ne', Real.log_exp]
    refine (Real.log_le_log hSpos (Nat.cast_le.mpr hnat)).trans ?_
    have hchp : (0 : ℝ) < (Nat.choose N P.m₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm1_N.le)
    have hsubp : (0 : ℝ) < ((P.m₁ - P.d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
    push_cast
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    have hka : kept ≤ a ^ 2 := Nat.pow_le_pow_left (Nat.sub_le a bd) 2
    rw [Nat.cast_sub hka]
    have hkept_ge : 96 / 100 * (N : ℝ) ^ 2 ≤ (kept : ℝ) := by
      have hbd_sm : (bd : ℝ) ≤ 1 / 200 * (N : ℝ) := by
        have hd_m : (P.d : ℝ) ≤ (P.m₁ : ℝ) := Nat.cast_le.mpr hd_lt.le
        have hbdr : (bd : ℝ) = 2 * (P.d : ℝ) + 1 := by dsimp [bd]; push_cast; ring
        linarith only [hd_m, hm1_D, hN100k, hbdr]
      have hab : 98 / 100 * (N : ℝ) ≤ ((a - bd : ℕ) : ℝ) := by
        have e : bd ≤ a := Nat.cast_le.mp (show (bd : ℝ) ≤ (a : ℝ) by
          linarith only [hbd_sm, ha_ge, hNpos])
        rw [Nat.cast_sub e]; linarith only [hbd_sm, ha_ge]
      dsimp only [kept]; push_cast
      have hm := mul_le_mul hab hab (by positivity) (by positivity)
      linarith only [hm, sq_nonneg (N : ℝ),
        show 98 / 100 * (N : ℝ) * (98 / 100 * (N : ℝ)) = 9604 / 10000 * (N : ℝ) ^ 2 by ring]
    have hlog_sub : Real.log (((P.m₁ - P.d : ℕ) : ℝ)) - Real.log (P.m₁ : ℝ) ≤
        -((P.d : ℝ) / (P.m₁ : ℝ)) := by
      rw [← Real.log_div hsubp.ne' hm1p.ne', Nat.cast_sub hd_lt.le,
        show ((P.m₁ : ℝ) - (P.d : ℝ)) / (P.m₁ : ℝ) = 1 - (P.d : ℝ) / (P.m₁ : ℝ) by field_simp]
      linarith [Real.log_le_sub_one_of_pos
        (show 0 < 1 - (P.d : ℝ) / (P.m₁ : ℝ) by
          rw [sub_pos, div_lt_one hm1p]; exact_mod_cast hd_lt)]
    have hsav : 17 / 10 * (P.d : ℝ) * (N : ℝ) * L ≤
        (kept : ℝ) * ((P.d : ℝ) / (P.m₁ : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hm1p]
      have t1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
      have m1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
      have m2 := mul_le_mul_of_nonneg_right hkept_ge (Nat.cast_nonneg (α := ℝ) P.d)
      nlinarith only [m1, m2]
    have hsav' := mul_le_mul_of_nonneg_left hlog_sub (Nat.cast_nonneg (α := ℝ) kept)
    have hd1r : (1 : ℝ) ≤ (P.d : ℝ) := Nat.one_le_cast.mpr hd1
    have hd : Real.log (N : ℝ) = L := rfl
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_lt_d9]
    have hov : 1 / 1000 * (N : ℝ) + 2 + (8 * (P.d : ℝ) + 6) * L +
        2 * (P.m₁ : ℝ) * (2 * (P.d : ℝ) + 1) * L ≤ 1 / 10 * (P.d : ℝ) * (N : ℝ) * L := by
      have t1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
      have m1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 2 * (2 * (P.d : ℝ) + 1) by positivity)
      have m2 := mul_le_mul_of_nonneg_left hd1r hNpos.le
      have m3 := mul_le_mul_of_nonneg_left hd1r hLpos.le
      have m4 := mul_le_mul_of_nonneg_left hL1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
      have hLN : 1000 * L ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
      have m5 := mul_le_mul_of_nonneg_left hLN (Nat.cast_nonneg (α := ℝ) P.d)
      linarith only [m1, m2, m3, m4, m5, hN100k, hL1,
        show 2 * (2 * (P.d : ℝ) + 1) * ((P.m₁ : ℝ) * L) =
          2 * (P.m₁ : ℝ) * (2 * (P.d : ℝ) + 1) * L by ring,
        show 2 * (2 * (P.d : ℝ) + 1) * (11 / 20 * (N : ℝ)) =
          11 / 5 * ((P.d : ℝ) * (N : ℝ)) + 11 / 10 * (N : ℝ) by ring,
        show (P.d : ℝ) * (N : ℝ) * 100000 = 100000 * ((P.d : ℝ) * (N : ℝ)) by ring,
        show (P.d : ℝ) * (1000 * L) = 1000 * ((P.d : ℝ) * L) by ring]
    have hbd_r : (bd : ℝ) = 2 * (P.d : ℝ) + 1 := by dsimp [bd]; push_cast; ring
    have hdNL : (N : ℝ) * L ≤ (P.d : ℝ) * (N : ℝ) * L := by
      nlinarith only [hd1r, mul_nonneg hNpos.le hLpos.le]
    push_cast at *; rw [hd, hbd_r]
    linarith only [hch, hlog4, hphi, hsav, hsav', hov, hdNL, mul_nonneg hNpos.le hLpos.le]

/-- Tight Stage-0 + Stage-2 multiplier for the peak small-`q` and peak-branch regimes: replaces
`2 ^ (10 * N)` by `N.choose P.m₁ * N ^ (P.q + P.wL + P.wR + P.w₂) * 2 ^ (3 * P.q)` and removes
`N ^ (2 * P.m₁)` at `P.d = 0` using `dParam_zero_action`. -/
def commonMulTight (N : ℕ) (P : SmallParams) : ℕ :=
  let a := N - P.m₁ - P.q
  Nat.choose N P.m₁ *
  N ^ (P.q + P.wL + P.wR + P.w₂ + 2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁)) *
  2 ^ (3 * P.q) *
  (if P.d = 0 then N ^ 2 else 4 * N ^ (8 * P.d + 6 + 2 * P.m₁ * (2 * P.d + 1))) *
  (P.m₁ + P.g + 2) ^ (P.q ^ 2) *
  (P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * a)

/-- Enriched common fiber recording fixed `R₁`/`C₁` witness sets `XR, XC ⊆ A` and (when `P.d = 0`)
the common constant-action element `zstar`. -/
structure IsTightFiber {N : ℕ} (P : SmallParams) (F : Finset (Fin N → Fin N → Fin N))
    (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d)
    (XR XC : Finset (Fin N)) (zstar : Fin N) : Prop where
  cf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr
  xr_sub : XR ⊆ A
  xr_card : XR.card ≤ P.r₁
  xr_wit : ∀ x ∈ F, ∀ y ∈ F, ∀ v ∈ R₁, ∃ u ∈ Aᶜ \ B₀, ∃ z ∈ XR, x u z = v ∧ y u z = v
  xc_sub : XC ⊆ A
  xc_card : XC.card ≤ P.c₁
  xc_wit : ∀ x ∈ F, ∀ y ∈ F, ∀ v ∈ C₁, ∃ u ∈ Aᶜ \ B₀, ∃ z ∈ XC, x z u = v ∧ y z u = v
  d0_act : P.d = 0 → ∀ op ∈ F,
    (∀ x ∈ A, ∀ b ∈ B₀, op x b = zstar) ∧
    (∀ b ∈ B₀, ∀ x ∈ A, op b x = zstar) ∧
    (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, ∀ u ∈ A, op b₁ b₂ = op u zstar)

/-- Weighted tight Stage-0 + Stage-2 reduction: for any weight `w : _ → ℕ`, bounds `∑ op ∈ S, w op`
by `commonMulTight N P * M` whenever `∑ op ∈ F, w op ≤ M` on every `IsTightFiber`. -/
private lemma sum_le_commonMulTight_mul {N : ℕ} (hN : 1 ≤ N) (P : SmallParams)
    (S : Finset (Fin N → Fin N → Fin N)) (w : (Fin N → Fin N → Fin N) → ℕ)
    (hS : ∀ op ∈ S, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
      (maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op) = P)
    (M : ℕ)
    (hfib : ∀ (F : Finset (Fin N → Fin N → Fin N))
      (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d)
      (XR XC : Finset (Fin N)) (zstar : Fin N),
      F ⊆ S → (∀ op ∈ F, maxIndepSet op = A) →
      IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar → ∑ op ∈ F, w op ≤ M) :
    ∑ op ∈ S, w op ≤ commonMulTight N P * M := by
  classical
  set a := N - P.m₁ - P.q
  let z0 : Fin N := ⟨0, hN⟩
  -- Step 1a: fix `(B₀, B₁, WL, WR, W₂)` (`≤ N.choose P.m₁ * N ^ (P.q + P.wL + P.wR + P.w₂)`).
  let keyA (op : Fin N → Fin N → Fin N) :=
    let A := maxIndepSet op
    (coreB0 op A, remB1 op A, setWL op A, setWR op A, setW2 op A)
  have hkeyA : (S.image keyA).card ≤ Nat.choose N P.m₁ * N ^ (P.q + P.wL + P.wR + P.w₂) := by
    have c0 : (S.image fun op => (keyA op).1).card ≤ Nat.choose N P.m₁ := by
      refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin N)).powersetCard P.m₁) ?_).trans
        (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
      intro T hT; rcases Finset.mem_image.mp hT with ⟨op, hop, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        congr_arg SmallParams.m₁ (hS op hop).2.2.2⟩
    have c1 : (S.image fun op => (keyA op).2.1).card ≤ N ^ P.q :=
      card_image_card_eq_le S _ P.q fun op hop => congr_arg SmallParams.q (hS op hop).2.2.2
    have c2 : (S.image fun op => (keyA op).2.2.1).card ≤ N ^ P.wL :=
      card_image_card_eq_le S _ P.wL fun op hop => congr_arg SmallParams.wL (hS op hop).2.2.2
    have c3 : (S.image fun op => (keyA op).2.2.2.1).card ≤ N ^ P.wR :=
      card_image_card_eq_le S _ P.wR fun op hop => congr_arg SmallParams.wR (hS op hop).2.2.2
    have c4 : (S.image fun op => (keyA op).2.2.2.2).card ≤ N ^ P.w₂ :=
      card_image_card_eq_le S _ P.w₂ fun op hop => congr_arg SmallParams.w₂ (hS op hop).2.2.2
    have hsub : S.image keyA ⊆ (S.image fun op => (keyA op).1) ×ˢ
        ((S.image fun op => (keyA op).2.1) ×ˢ ((S.image fun op => (keyA op).2.2.1) ×ˢ
        ((S.image fun op => (keyA op).2.2.2.1) ×ˢ (S.image fun op => (keyA op).2.2.2.2)))) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨op, hop, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop, Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hop, Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop, Finset.mem_image_of_mem _ hop⟩⟩⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    refine (Nat.mul_le_mul c0 (Nat.mul_le_mul c1 (Nat.mul_le_mul c2
      (Nat.mul_le_mul c3 c4)))).trans (le_of_eq ?_)
    simp only [pow_add]; ring
  -- Inner bound after `(A, B₀, R₁, C₁, R₂p, WL, WR, W₂, fr, zstar)` and `frameSide` are fixed.
  have hinner : ∀ (S₁ : Finset (Fin N → Fin N → Fin N))
      (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d) (zstar : Fin N),
      S₁ ⊆ S → (∀ op ∈ S₁, maxIndepSet op = A) →
      (B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
        R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧ A.card = a) →
      (R₁ ⊆ Aᶜ \ B₀ ∧ C₁ ⊆ Aᶜ \ B₀ ∧ R₂p ⊆ (Aᶜ \ B₀) \ (R₁ ∪ C₁) ∧
        WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL) →
      (∀ op ∈ S₁, Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧
        setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧
        setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr) →
      (∀ x ∈ S₁, ∀ y ∈ S₁, ∀ p ∈ frameSide B₀ fr, x p.1 p.2 = y p.1 p.2) →
      (P.d = 0 → ∀ op ∈ S₁, (∀ x ∈ A, ∀ b ∈ B₀, op x b = zstar) ∧
        (∀ b ∈ B₀, ∀ x ∈ A, op b x = zstar) ∧
        (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, ∀ u ∈ A, op b₁ b₂ = op u zstar)) →
      ∑ op ∈ S₁, w op ≤
        N ^ (2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁)) *
        ((P.m₁ + P.g + 2) ^ (P.q ^ 2) *
         ((P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * a) * M)) := by
    intro S₁ A B₀ R₁ C₁ R₂p WL WR W₂ fr zstar hS1S hAS1 hcards hsubs hmem hside hd0
    set B₁ := Aᶜ \ B₀; set B₁c := B₁ \ (R₁ ∪ C₁)
    let Iraw0 : Finset (Fin N × Fin N) :=
      (B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪ ((B₁ ×ˢ B₁) \ (B₁c ×ˢ B₁c))
    have hIraw0_c : Iraw0.card ≤ 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁) := by
      have u1 := Finset.card_union_le ((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁)) ((B₁ ×ˢ B₁) \ (B₁c ×ˢ B₁c))
      have u2 := Finset.card_union_le (B₁ ×ˢ B₀) (B₀ ×ˢ B₁)
      have hrc : (R₁ ∪ C₁).card ≤ P.r₁ + P.c₁ :=
        (Finset.card_union_le R₁ C₁).trans (by rw [hcards.2.2.1, hcards.2.2.2.1])
      have hdiff : ((B₁ ×ˢ B₁) \ (B₁c ×ˢ B₁c)).card ≤ 2 * P.q * (P.r₁ + P.c₁) := by
        have hsub : (B₁ ×ˢ B₁) \ (B₁c ×ˢ B₁c) ⊆ (B₁ ×ˢ (R₁ ∪ C₁)) ∪ ((R₁ ∪ C₁) ×ˢ B₁) := by
          intro p hp; rcases Finset.mem_sdiff.mp hp with ⟨h1, h2⟩
          rcases Finset.mem_product.mp h1 with ⟨ha1, ha2⟩
          by_cases hr : p.2 ∈ R₁ ∪ C₁
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha1, hr⟩)
          · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, ha2⟩)
            by_contra hl
            exact h2 (Finset.mem_product.mpr
              ⟨Finset.mem_sdiff.mpr ⟨ha1, hl⟩, Finset.mem_sdiff.mpr ⟨ha2, hr⟩⟩)
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        rw [Finset.card_product, Finset.card_product, hcards.2.1]
        have hm := Nat.mul_le_mul_left P.q hrc; linarith
      rw [Finset.card_product, Finset.card_product, hcards.1, hcards.2.1] at u2; linarith
    have hwR : ∀ op ∈ S₁, ∀ v : {v // v ∈ R₁},
        ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ op p.1 p.2 = v.1 := fun op hop v => by
      have hv : v.1 ∈ setR1 op A := (hmem op hop).2.2.2.1.symm ▸ v.2
      rcases (Finset.mem_filter.mp hv).2 with ⟨u, hu, x, hx, hux⟩
      exact ⟨(u, x), by rwa [remB1, (hmem op hop).2.2.1] at hu, hx, hux⟩
    have hwC : ∀ op ∈ S₁, ∀ v : {v // v ∈ C₁},
        ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ op p.2 p.1 = v.1 := fun op hop v => by
      have hv : v.1 ∈ setC1 op A := (hmem op hop).2.2.2.2.1.symm ▸ v.2
      rcases (Finset.mem_filter.mp hv).2 with ⟨u, hu, x, hx, hux⟩
      exact ⟨(u, x), by rwa [remB1_flipOp, remB1, (hmem op hop).2.2.1] at hu, hx, hux⟩
    let rawKey := fun op =>
      ((fun v : {v // v ∈ R₁} => if h : op ∈ S₁ then (hwR op h v).choose else (z0, z0)),
       (fun v : {v // v ∈ C₁} => if h : op ∈ S₁ then (hwC op h v).choose else (z0, z0)),
       (fun p : {p // p ∈ Iraw0} => op p.1.1 p.1.2))
    have hraw_img : (S₁.image rawKey).card ≤
        N ^ (2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁)) := by
      simpa only [Nat.add_assoc] using
        card_rawKey_le hN S₁ hcards.2.2.1 hcards.2.2.2.1 hIraw0_c rawKey
    refine sum_le_mul_of_key S₁ w rawKey _ _ hraw_img fun op₁ hop₁ => ?_
    set S₂ := S₁.filter fun op => rawKey op = rawKey op₁
    have h21 : ∀ op ∈ S₂, op ∈ S₁ := fun _ h => (Finset.mem_filter.mp h).1
    let XR : Finset (Fin N) := R₁.attach.image fun v => ((hwR op₁ hop₁ v).choose).2
    let XC : Finset (Fin N) := C₁.attach.image fun v => ((hwC op₁ hop₁ v).choose).2
    have hXR_s : XR ⊆ A := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩; exact (hwR op₁ hop₁ v).choose_spec.2.1
    have hXC_s : XC ⊆ A := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩; exact (hwC op₁ hop₁ v).choose_spec.2.1
    have hXR_c : XR.card ≤ P.r₁ :=
      Finset.card_image_le.trans (by rw [Finset.card_attach, hcards.2.2.1])
    have hXC_c : XC.card ≤ P.c₁ :=
      Finset.card_image_le.trans (by rw [Finset.card_attach, hcards.2.2.2.1])
    have hwR_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ v ∈ R₁,
        ∃ u ∈ B₁, ∃ z ∈ XR, x u z = v ∧ y u z = v := fun x hx y hy v hv => by
      have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
      simp only [rawKey, Prod.mk.injEq] at hx' hy'
      have ex := congr_fun hx'.1 ⟨v, hv⟩; have ey := congr_fun hy'.1 ⟨v, hv⟩
      simp only [dif_pos (h21 x hx), dif_pos (h21 y hy), dif_pos hop₁] at ex ey
      have hpx := (hwR x (h21 x hx) ⟨v, hv⟩).choose_spec
      have hpy := (hwC op₁ hop₁); have _ := hpy
      have hpy' := (hwR y (h21 y hy) ⟨v, hv⟩).choose_spec
      rw [ex] at hpx; rw [ey] at hpy'
      exact ⟨_, hpx.1, _, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩),
        hpx.2.2, hpy'.2.2⟩
    have hwC_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ v ∈ C₁,
        ∃ u ∈ B₁, ∃ z ∈ XC, x z u = v ∧ y z u = v := fun x hx y hy v hv => by
      have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
      simp only [rawKey, Prod.mk.injEq] at hx' hy'
      have ex := congr_fun hx'.2.1 ⟨v, hv⟩; have ey := congr_fun hy'.2.1 ⟨v, hv⟩
      simp only [dif_pos (h21 x hx), dif_pos (h21 y hy), dif_pos hop₁] at ex ey
      have hpx := (hwC x (h21 x hx) ⟨v, hv⟩).choose_spec
      have hpy' := (hwC y (h21 y hy) ⟨v, hv⟩).choose_spec
      rw [ex] at hpx; rw [ey] at hpy'
      exact ⟨_, hpx.1, _, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩),
        hpx.2.2, hpy'.2.2⟩
    let PalB : Finset (Fin N ⊕ Bool) :=
      {Sum.inr true, Sum.inr false} ∪ (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl
    have hPalB_c : PalB.card ≤ P.m₁ + P.g + 2 :=
      card_PalB_le P B₀ R₁ C₁ R₂p WL W₂
        ⟨hcards.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1,
         hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2.2.1⟩
    have hdomB : (B₁c ×ˢ B₁c).card ≤ P.q ^ 2 := by
      rw [Finset.card_product, sq]
      have hq : B₁c.card ≤ P.q := hcards.2.1 ▸ Finset.card_le_card Finset.sdiff_subset
      exact Nat.mul_le_mul hq hq
    refine (sum_le_pow_mul_of_restrict S₂ w (B₁c ×ˢ B₁c) encB PalB (P.m₁ + P.g + 2) _
      (fun op hop p hp => by
        have s := hmem op (h21 op hop)
        exact encB_mem_PalB s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1
          s.2.2.2.2.2.2.2.2.1 hp) hPalB_c fun op₂ _ => ?_).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdomB))
    rw [Finset.filter_congr_decidable]
    set S₃ := S₂.filter fun op => ∀ p ∈ B₁c ×ˢ B₁c, encB op p = encB op₂ p
    have h32 : ∀ op ∈ S₃, op ∈ S₂ := fun _ h => (Finset.mem_filter.mp h).1
    let PalR : Finset (Option (Fin N)) := insert none ((B₀ ∪ C₁ ∪ WR).image some)
    have hPalR_c : PalR.card ≤ P.m₁ + P.c₁ + P.wR + 1 :=
      card_PalR_le B₀ C₁ WR hcards.1 hcards.2.2.2.1 hcards.2.2.2.2.2.2.1
    have hdomR : (A ×ˢ (B₁ \ C₁)).card = (P.q - P.c₁) * a := by
      rw [Finset.card_product, Finset.card_sdiff_of_subset hsubs.2.1,
        hcards.2.1, hcards.2.2.2.1, hcards.2.2.2.2.2.2.2.2, mul_comm]
    refine (sum_le_pow_mul_of_restrict S₃ w (A ×ˢ (B₁ \ C₁)) encR PalR (P.m₁ + P.c₁ + P.wR + 1) M
      (fun op hop p hp => by
        have s := hmem op (h21 op (h32 op hop))
        exact encR_mem_PalR s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.2.2.1 hp) hPalR_c
      fun op₃ _ => ?_).trans (by rw [hdomR])
    rw [Finset.filter_congr_decidable]
    set F := S₃.filter fun op => ∀ p ∈ A ×ˢ (B₁ \ C₁), encR op p = encR op₃ p
    have hF3 : ∀ op ∈ F, op ∈ S₃ := fun _ h => (Finset.mem_filter.mp h).1
    have hF2 : ∀ op ∈ F, op ∈ S₂ := fun op h => h32 op (hF3 op h)
    have hF1 : ∀ op ∈ F, op ∈ S₁ := fun op h => h21 op (hF2 op h)
    refine hfib F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar
      (fun op h => hS1S (hF1 op h)) (fun op h => hAS1 op (hF1 op h))
      ⟨commonMul_build_fiber P S₂ F A B₀ R₁ C₁ R₂p WL WR W₂ fr hF2 hcards hsubs
        (fun op h => hmem op (h21 op h))
        (fun x hx y hy p hp => by
          rcases Finset.mem_union.mp hp with hp0 | hps
          · have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
            simp only [rawKey, Prod.mk.injEq] at he
            exact congr_fun he.2.2 ⟨p, hp0⟩
          · exact hside x (h21 x hx) y (h21 y hy) p hps)
        (fun x hx y hy v hv => by
          obtain ⟨u, hu, z, hz, e1, e2⟩ := hwR_eq x hx y hy v hv
          exact ⟨u, hu, z, hXR_s hz, e1, e2⟩)
        (fun x hx y hy v hv => by
          obtain ⟨u, hu, z, hz, e1, e2⟩ := hwC_eq x hx y hy v hv
          exact ⟨u, hu, z, hXC_s hz, e1, e2⟩)
        (fun x hx y hy p hp =>
          ((Finset.mem_filter.mp (hF3 x hx)).2 p hp).trans
            ((Finset.mem_filter.mp (hF3 y hy)).2 p hp).symm)
        (fun x hx y hy p hp =>
          ((Finset.mem_filter.mp hx).2 p hp).trans ((Finset.mem_filter.mp hy).2 p hp).symm),
       hXR_s, hXR_c, fun x hx y hy => hwR_eq x (hF2 x hx) y (hF2 y hy),
       hXC_s, hXC_c, fun x hx y hy => hwC_eq x (hF2 x hx) y (hF2 y hy),
       fun h op hop => hd0 h op (hF1 op hop)⟩
  -- Assemble Step 1a + Step 1b (`(R₁, C₁, R₂p) ⊆ B₁`, `≤ 2 ^ (3 * P.q)`) + Step 1c (`fr, side`).
  set Krest := N ^ (2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁)) *
    ((P.m₁ + P.g + 2) ^ (P.q ^ 2) * ((P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * a) * M))
  set Kd := if P.d = 0 then N ^ 2 else 4 * N ^ (8 * P.d + 6 + 2 * P.m₁ * (2 * P.d + 1))
  suffices hstepA : ∀ op₀ ∈ S, ∑ op ∈ S.filter (fun op => keyA op = keyA op₀), w op ≤
      2 ^ (3 * P.q) * (Kd * Krest) by
    refine (sum_le_mul_of_key S w keyA _ _ hkeyA hstepA).trans (le_of_eq ?_)
    dsimp only [commonMulTight, a, Kd, Krest]; simp only [pow_add]; ring
  intro op₀ hop₀
  set A := maxIndepSet op₀; set B₀ := coreB0 op₀ A; set B₁ := Aᶜ \ B₀
  set WL := setWL op₀ A; set WR := setWR op₀ A; set W₂ := setW2 op₀ A
  set SA := S.filter fun op => keyA op = keyA op₀
  have hA_eq : ∀ op ∈ SA, maxIndepSet op = A := fun op hop => by
    rcases Finset.mem_filter.mp hop with ⟨hopS, hk⟩
    simp only [keyA, Prod.mk.injEq] at hk
    have hdisj : ∀ {op' : Fin N → Fin N → Fin N}, IsMulIndep op' (maxIndepSet op') →
        maxIndepSet op' = (coreB0 op' (maxIndepSet op') ∪ remB1 op' (maxIndepSet op'))ᶜ := by
      intro op' hi; ext v
      simp only [Finset.mem_compl, Finset.mem_union, remB1, Finset.mem_sdiff, not_or, not_and,
        Decidable.not_not]
      refine ⟨fun hv => ⟨fun hB => ?_, fun hnv => absurd hv hnv⟩,
        fun ⟨hB, h2⟩ => by by_contra hnv; exact hB (h2 hnv)⟩
      rcases Finset.mem_image.mp hB with ⟨⟨x, y⟩, hxy, rfl⟩
      exact hi x (Finset.mem_product.mp hxy).1 y (Finset.mem_product.mp hxy).2 hv
    calc maxIndepSet op
        = (coreB0 op (maxIndepSet op) ∪ remB1 op (maxIndepSet op))ᶜ :=
          hdisj (hS op hopS).2.1
      _ = (B₀ ∪ B₁)ᶜ := congr_arg Compl.compl (congr_arg₂ Union.union hk.1 hk.2.1)
      _ = A := (hdisj (hS op₀ hop₀).2.1).symm
  have hB1_c : B₁.card = P.q := congr_arg SmallParams.q (hS op₀ hop₀).2.2.2
  let keyB := fun op => (setR1 op A, setC1 op A, setR2p op A)
  have hkeyB : (SA.image keyB).card ≤ 2 ^ (3 * P.q) := by
    have hsub : SA.image keyB ⊆ B₁.powerset ×ˢ (B₁.powerset ×ˢ B₁.powerset) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨op, hop, rfl⟩
      rcases Finset.mem_filter.mp hop with ⟨_, hk⟩
      have hAe := hA_eq op hop; simp only [keyA, Prod.mk.injEq] at hk
      rw [hAe] at hk
      have hBo : remB1 op A = B₁ := hk.2.1
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hBo ▸ Finset.filter_subset _ _),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.mem_powerset.mpr (hBo ▸ (Finset.filter_subset _ _).trans Finset.sdiff_subset)⟩⟩
      intro v hv; have := Finset.filter_subset _ _ hv; rwa [remB1_flipOp, hBo] at this
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product, Finset.card_powerset, hB1_c]
    exact le_of_eq (by rw [show 3 * P.q = P.q + P.q + P.q by ring, pow_add, pow_add]; ring)
  refine sum_le_mul_of_key SA w keyB _ _ hkeyB fun op₁ hop₁ => ?_
  set R₁ := setR1 op₁ A; set C₁ := setC1 op₁ A; set R₂p := setR2p op₁ A
  set SB := SA.filter fun op => keyB op = keyB op₁
  have hSB : ∀ op ∈ SB, op ∈ S ∧ maxIndepSet op = A ∧ Assoc op ∧ IsMulIndep op A ∧
      coreB0 op A = B₀ ∧ setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧
      setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ := fun op hop => by
    rcases Finset.mem_filter.mp hop with ⟨hSA, hkb⟩
    have hAe := hA_eq op hSA
    rcases Finset.mem_filter.mp hSA with ⟨hopS, hka⟩
    simp only [keyA, Prod.mk.injEq] at hka; rw [hAe] at hka
    simp only [keyB, Prod.mk.injEq] at hkb
    obtain ⟨ha, hi, _, _⟩ := hS op hopS; rw [hAe] at hi
    exact ⟨hopS, hAe, ha, hi, hka.1, hkb.1, hkb.2.1, hkb.2.2, hka.2.2.1, hka.2.2.2.1, hka.2.2.2.2⟩
  have hop1 := hSB op₁ (Finset.mem_filter.mpr ⟨hop₁, rfl⟩)
  have hcards : B₀.card = P.m₁ ∧ B₁.card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
      R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧ A.card = a := by
    have hp := (hS op₁ hop1.1).2.2.2; rw [hop1.2.1] at hp
    have hcp := card_partition_smallM hop1.2.2.2.1
    have hBo1 : remB1 op₁ A = B₁ := by unfold remB1 B₁; rw [hop1.2.2.2.2.1]
    have hm1e : B₀.card = P.m₁ := by
      rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.1.symm
    refine ⟨hm1e, hB1_c,
      by rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.2.1.symm,
      by rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.2.2.1.symm,
      by rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.2.2.2.1.symm,
      by rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.2.2.2.2.1.symm,
      by rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.2.2.2.2.2.1.symm,
      by rw [← hp]; exact congr_arg Finset.card hop1.2.2.2.2.2.2.2.2.2.2.symm,
      by rw [hop1.2.2.2.2.1, hBo1, hm1e, hB1_c] at hcp; omega⟩
  have hsubs : R₁ ⊆ B₁ ∧ C₁ ⊆ B₁ ∧ R₂p ⊆ B₁ \ (R₁ ∪ C₁) ∧ WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL := by
    have hBo : remB1 op₁ A = B₁ := by unfold remB1 B₁; rw [hop1.2.2.2.2.1]
    exact ⟨hBo ▸ hop1.2.2.2.2.2.1 ▸ Finset.filter_subset _ _,
      fun v hv => by
        have := Finset.filter_subset _ _ (hop1.2.2.2.2.2.2.1 ▸ hv)
        rwa [remB1_flipOp, hBo] at this,
      fun v hv => by
        have h1 : v ∈ setB1c op₁ A := Finset.filter_subset _ _ (hop1.2.2.2.2.2.2.2.1 ▸ hv)
        simpa only [setB1c, hBo, hop1.2.2.2.2.2.1, hop1.2.2.2.2.2.2.1] using h1,
      Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _⟩
  have hAne : A.Nonempty := (hS op₀ hop₀).2.2.1
  by_cases hd0 : P.d = 0
  · dsimp only [Kd]; rw [if_pos hd0]
    obtain ⟨x₀, hx₀⟩ := hAne
    have hz : ∀ op ∈ SB, ∃ z : Fin N,
        (∀ x ∈ A, ∀ b ∈ B₀, op x b = z) ∧ (∀ b ∈ B₀, ∀ x ∈ A, op b x = z) ∧
        (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, ∀ u ∈ A, op b₁ b₂ = op u z) := fun op hop => by
      have s := hSB op hop
      have hd : dParam op A = 0 := by
        have := congr_arg SmallParams.d (hS op s.1).2.2.2; rwa [s.2.1, hd0] at this
      simpa only [s.2.2.2.2.1] using dParam_zero_action s.2.2.1 ⟨x₀, hx₀⟩ hd
    let keyD0 : (Fin N → Fin N → Fin N) → Fin N × Fin N := fun op =>
      (op x₀ x₀, if h : op ∈ SB then (hz op h).choose else z0)
    refine sum_le_mul_of_key SB w keyD0 (N ^ 2) Krest
      ((Finset.card_le_card (t := Finset.univ) fun _ _ => Finset.mem_univ _).trans
        (by simp [sq])) fun op₂ hop₂ => ?_
    set S₁ := SB.filter fun op => keyD0 op = keyD0 op₂
    set zstar := (hz op₂ hop₂).choose
    let fr0 : ClassFrame N 0 :=
      (∅, ∅, fun _ => x₀, fun _ => x₀, fun _ => op₂ x₀ x₀,
       fun _ => x₀, fun _ => x₀, fun _ => op₂ x₀ x₀)
    have hact1 : ∀ op ∈ S₁, op x₀ x₀ = op₂ x₀ x₀ ∧
        (∀ x ∈ A, ∀ b ∈ B₀, op x b = zstar) ∧ (∀ b ∈ B₀, ∀ x ∈ A, op b x = zstar) ∧
        (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, ∀ u ∈ A, op b₁ b₂ = op u zstar) := fun op hop => by
      rcases Finset.mem_filter.mp hop with ⟨hB, hk⟩
      simp only [keyD0, dif_pos hB, dif_pos hop₂, Prod.mk.injEq] at hk
      obtain ⟨c1, c2, c3⟩ := (hz op hB).choose_spec
      rw [hk.2] at c1 c2 c3
      exact ⟨hk.1, c1, c2, c3⟩
    have hvf1 : ∀ op ∈ S₁, ValidFrame op A (hd0 ▸ fr0) ∧
        ∀ p ∈ frameSide B₀ (hd0 ▸ fr0), op p.1 p.2 = zstar := fun op hop => by
      obtain ⟨hx0e, h1, h2, _⟩ := hact1 op hop
      have hBo := (hSB op (Finset.mem_filter.mp hop).1).2.2.2.2.1
      have hv := validFrame_of_dParam_zero (op := op) hx₀ (hBo.symm ▸ h1) (hBo.symm ▸ h2)
      rw [hx0e, hBo] at hv
      have hgen : ∀ (d : ℕ) (hd : d = 0), ValidFrame op A (hd ▸ fr0) ∧
          ∀ p ∈ frameSide B₀ (hd ▸ fr0), op p.1 p.2 = zstar := by
        rintro _ rfl; exact hv
      exact hgen P.d hd0
    exact hinner S₁ A B₀ R₁ C₁ R₂p WL WR W₂ (hd0 ▸ fr0) zstar
      (fun op h => (hSB op (Finset.mem_filter.mp h).1).1)
      (fun op h => (hSB op (Finset.mem_filter.mp h).1).2.1) hcards hsubs
      (fun op h => by
        have s := hSB op (Finset.mem_filter.mp h).1
        exact ⟨s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2.2.2.2, (hvf1 op h).1⟩)
      (fun x hx y hy p hp => ((hvf1 x hx).2 p hp).trans ((hvf1 y hy).2 p hp).symm)
      (fun _ op h => (hact1 op h).2)
  · dsimp only [Kd]; rw [if_neg hd0, pow_add, mul_assoc]
    have hfr : ∀ op ∈ SB, ∃ fr : ClassFrame N P.d, ValidFrame op A fr := fun op hop => by
      have s := hSB op hop
      have hd : dParam op A = P.d := s.2.1 ▸ congr_arg SmallParams.d (hS op s.1).2.2.2
      obtain ⟨fr, hvf⟩ := exists_validFrame op A hAne
      exact hd ▸ (⟨fr, hvf⟩ : ∃ fr : ClassFrame N (dParam op A), ValidFrame op A fr)
    let dflt : ClassFrame N P.d :=
      (∅, ∅, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0)
    let frOf : (Fin N → Fin N → Fin N) → ClassFrame N P.d := fun op =>
      if h : op ∈ SB then (hfr op h).choose else dflt
    have hfr_img : (SB.image frOf).card ≤ 4 * N ^ (8 * P.d + 6) := by
      have c1 : (SB.image fun op => (frOf op).1).card ≤ 2 * N ^ P.d :=
        card_image_card_le_le hN SB _ P.d fun op hop => by
          dsimp only [frOf]; rw [dif_pos hop]; exact (hfr op hop).choose_spec.2.1
      have c2 : (SB.image fun op => (frOf op).2.1).card ≤ 2 * N ^ P.d :=
        card_image_card_le_le hN SB _ P.d fun op hop => by
          dsimp only [frOf]; rw [dif_pos hop]; exact (hfr op hop).choose_spec.2.2.2.1
      have c3 : (SB.image fun op => (frOf op).2.2).card ≤ N ^ (6 * (P.d + 1)) :=
        (Finset.card_le_card (t := Finset.univ) fun _ _ => Finset.mem_univ _).trans (by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
          exact le_of_eq (by simp only [← pow_add]; congr 1; ring))
      have hsub : SB.image frOf ⊆ (SB.image fun op => (frOf op).1) ×ˢ
          ((SB.image fun op => (frOf op).2.1) ×ˢ (SB.image fun op => (frOf op).2.2)) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨op, hop, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hop, Finset.mem_image_of_mem _ hop⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Finset.card_product]
      refine (Nat.mul_le_mul c1 (Nat.mul_le_mul c2 c3)).trans (le_of_eq ?_)
      rw [show 8 * P.d + 6 = P.d + P.d + 6 * (P.d + 1) by ring, pow_add, pow_add]; ring
    let Ktail := N ^ (2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁)) *
      ((P.m₁ + P.g + 2) ^ (P.q ^ 2) * ((P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * a) * M))
    refine (sum_le_mul_of_key SB w frOf (4 * N ^ (8 * P.d + 6))
      (N ^ (2 * P.m₁ * (2 * P.d + 1)) * Ktail) hfr_img fun op₂ hop₂ => ?_).trans
      (le_of_eq (by dsimp only [Ktail, Krest]; ring))
    set fr := (hfr op₂ hop₂).choose
    set SC := SB.filter fun op => frOf op = frOf op₂
    have hside_c : (frameSide B₀ fr).card ≤ 2 * P.m₁ * (2 * P.d + 1) := by
      have hBo := (hSB op₂ hop₂).2.2.2.2.1
      have hsc := card_frameSide_le (hfr op₂ hop₂).choose_spec
      rwa [hBo, hcards.1] at hsc
    refine (sum_le_pow_mul_of_restrict SC w (frameSide B₀ fr) (fun op p => op p.1 p.2)
      Finset.univ N Ktail (fun _ _ _ _ => Finset.mem_univ _) (by simp) fun op₃ _ => ?_).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN hside_c))
    rw [Finset.filter_congr_decidable]
    set S₁ := SC.filter fun op => ∀ p ∈ frameSide B₀ fr, op p.1 p.2 = op₃ p.1 p.2
    exact hinner S₁ A B₀ R₁ C₁ R₂p WL WR W₂ fr z0
      (fun op h => (hSB op (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1)
      (fun op h => (hSB op (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2.1) hcards hsubs
      (fun op h => by
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h).1 with ⟨hB, hfe⟩
        have s := hSB op hB
        have hfe' : (hfr op hB).choose = fr := by simpa [frOf, dif_pos hB, dif_pos hop₂] using hfe
        exact ⟨s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2.2.2.2, hfe' ▸ (hfr op hB).choose_spec⟩)
      (fun x hx y hy p hp =>
        ((Finset.mem_filter.mp hx).2 p hp).trans ((Finset.mem_filter.mp hy).2 p hp).symm)
      (fun h => absurd h hd0)

/-- Cardinality specialization (`w ≡ 1`) of `sum_le_commonMulTight_mul`. -/
private lemma card_le_commonMulTight_mul {N : ℕ} (hN : 1 ≤ N) (P : SmallParams)
    (S : Finset (Fin N → Fin N → Fin N))
    (hS : ∀ op ∈ S, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
      (maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op) = P)
    (M : ℕ)
    (hfib : ∀ (F : Finset (Fin N → Fin N → Fin N))
      (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d)
      (XR XC : Finset (Fin N)) (zstar : Fin N),
      F ⊆ S → (∀ op ∈ F, maxIndepSet op = A) →
      IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar → F.card ≤ M) :
    S.card ≤ commonMulTight N P * M := by
  have h := sum_le_commonMulTight_mul hN P S (fun _ => 1) hS M
    (fun F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar hFS hFA htf => by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        hfib F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar hFS hFA htf)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

/-- Peak branch predicate for `1 ≤ q ≤ N / Dε`: `P` lies in `m₁ ∈ [9/20 N/L, 11/20 N/L]` with
`1 ≤ q`, `84 g < q`, `Mth g ≤ m₁`, `56 d < q`, and one of the 6 left branches `(F1)–(F6)`. -/
def IsPeakBranch {N : ℕ} (op : Fin N → Fin N → Fin N) : Prop :=
  let A := maxIndepSet op
  let B₀ := coreB0 op A
  let P := paramsOf op A
  let L := Real.log (N : ℝ)
  9 / 20 * (N : ℝ) / L ≤ (P.m₁ : ℝ) ∧ (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / L ∧
  1 ≤ P.q ∧ 84 * P.g < P.q ∧ Mth * P.g ≤ P.m₁ ∧ 56 * P.d < P.q ∧
  (P.q ≤ 14 * (setIdL op A).card ∨
   P.q ≤ 14 * (setLowL op A).card ∨
   P.q ≤ 14 * (setR2s op A).card ∨
   (P.q ≤ 14 * (setEl op A).card ∧
     ∀ u ∈ setB1d op A, (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth) ∨
   (P.q ≤ 14 * (setSL op A).card ∧
     ∀ u ∈ setB1d op A, (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth) ∨
   (∃ u ∈ setB1d op A, P.m₁ / Mth < (B₀.filter fun b => op u b = b).card))

/-- Positivity of `commonMulTight N P` for `1 ≤ P.m₁ ≤ N`. -/
private lemma commonMulTight_pos {N : ℕ} {P : SmallParams} (hm1 : 1 ≤ P.m₁) (hm1_N : P.m₁ ≤ N) :
    0 < commonMulTight N P := by
  have hN : 0 < N := hm1.trans hm1_N
  have hch : 0 < Nat.choose N P.m₁ := Nat.choose_pos hm1_N
  have hd : 0 < (if P.d = 0 then N ^ 2 else 4 * N ^ (8 * P.d + 6 + 2 * P.m₁ * (2 * P.d + 1))) := by
    split_ifs <;> positivity
  dsimp only [commonMulTight]; positivity

/-- Unified log upper bound on `commonMulTight N P * pL ^ ((q - r₁) * a) * m₁ ^ (a ^ 2)` valid
across all peak tuples `m₁ ∈ [9/20 N/L, 11/20 N/L]` with `r₁, c₁ ≤ q ≤ N`. -/
private lemma log_tight_common_le {N : ℕ} (P : SmallParams)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hL1 : 100000 ≤ Real.log (N : ℝ))
    (hNL4 : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (hm1 : 1 ≤ P.m₁) (hm1_N : P.m₁ < N) (hr1_q : P.r₁ ≤ P.q) (hc1_q : P.c₁ ≤ P.q)
    (hm_lo : 9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ))
    (hm_hi : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ))
    (ha_eq : ((N - P.m₁ - P.q : ℕ) : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ))
    (ha_le : ((N - P.m₁ - P.q : ℕ) : ℝ) ≤ (N : ℝ))
    (hq_le_N : (P.q : ℝ) ≤ (N : ℝ)) :
    let L := Real.log (N : ℝ)
    let a := N - P.m₁ - P.q
    let pL := P.m₁ + P.r₁ + P.wL + 1
    Real.log ((commonMulTight N P : ℝ) * (pL : ℝ) ^ ((P.q - P.r₁) * a) * (P.m₁ : ℝ) ^ (a ^ 2)) ≤
      Real.log (F0 N : ℝ) + 1 / 1000 * (N : ℝ) + 11 / 10 * (P.q : ℝ) * (N : ℝ) +
      (20 * (P.q : ℝ) + 3 * (P.g : ℝ) + 10 * (P.q : ℝ) * (P.g : ℝ)) * L +
      (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) -
      ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) := by
  intro L a pL
  have hLpos : 0 < L := by linarith only [hL1]
  have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
  have h10kL2 : 10000 * L ^ 2 ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    linarith only [mul_le_mul_of_nonneg_right t1 (sq_nonneg L), hNL4,
      show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hch := log_choose_peak_le hL1 hrat hNpos hm1 hm_lo hm_hi
  set Dterm : ℕ := if P.d = 0 then N ^ 2 else 4 * N ^ (8 * P.d + 6 + 2 * P.m₁ * (2 * P.d + 1))
  have hdp : (0 : ℝ) < (Dterm : ℝ) := by
    have : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hm1_N.le)
    dsimp only [Dterm]; split_ifs <;> positivity
  have hlog_d : Real.log (Dterm : ℝ) ≤
      (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) := by
    dsimp only [Dterm]; split_ifs with hd0
    · push_cast; rw [Real.log_pow]; exact le_of_eq (by push_cast; rfl)
    · have hd1 : (1 : ℝ) ≤ (P.d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
      push_cast; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hl4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_two_lt_d9]
      have hmL : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
      have m1 := mul_le_mul_of_nonneg_left hmL (show 0 ≤ 2 * (2 * (P.d : ℝ) + 1) by positivity)
      have m2 := mul_le_mul_of_nonneg_left hd1 hNpos.le
      have hLN : 10000 * L ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
      have m3 := mul_le_mul_of_nonneg_left hLN (Nat.cast_nonneg (α := ℝ) P.d)
      have m4 := mul_le_mul_of_nonneg_left hd1 hLpos.le
      have hdef : Real.log (N : ℝ) = L := rfl
      rw [hdef]; push_cast
      linarith only [hl4, m1, m2, m3, m4, hL1,
        show 2 * (2 * (P.d : ℝ) + 1) * ((P.m₁ : ℝ) * L) =
          2 * (P.m₁ : ℝ) * (2 * (P.d : ℝ) + 1) * L by ring,
        show 2 * (2 * (P.d : ℝ) + 1) * (11 / 20 * (N : ℝ)) =
          220 / 100 * ((P.d : ℝ) * (N : ℝ)) + 110 / 100 * (N : ℝ) by ring,
        show (P.d : ℝ) * (10000 * L) = 10000 * ((P.d : ℝ) * L) by ring]
  have hinf : (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
      ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) *
        Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
      ((P.q - P.r₁ : ℕ) : ℝ) * (a : ℝ) *
        Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) ≤
      (15 * (P.q : ℝ) + 8 * (P.q : ℝ) * (P.g : ℝ)) * L := by
    have hll : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x / (P.m₁ : ℝ)) ≤ x / (P.m₁ : ℝ) := fun x hx => by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x / (P.m₁ : ℝ) by positivity)]
    have hc_g : (P.c₁ : ℝ) + (P.wR : ℝ) + 1 ≤ (P.g : ℝ) + 2 := by
      dsimp only [SmallParams.g]; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) P.r₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
        Nat.cast_nonneg (α := ℝ) P.wL, Nat.cast_nonneg (α := ℝ) P.w₂]
    have hr_g : (P.r₁ : ℝ) + (P.wL : ℝ) + 1 ≤ (P.g : ℝ) + 2 := by
      dsimp only [SmallParams.g]; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) P.c₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
        Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
    have h1 := mul_le_mul_of_nonneg_left (hll _ (by positivity)) (sq_nonneg (P.q : ℝ))
    have h2 := mul_le_mul_of_nonneg_left
      ((hll _ (by positivity)).trans (div_le_div_of_nonneg_right hc_g hm1p.le))
      (show 0 ≤ ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left
      ((hll _ (by positivity)).trans (div_le_div_of_nonneg_right hr_g hm1p.le))
      (show 0 ≤ ((P.q - P.r₁ : ℕ) : ℝ) * (a : ℝ) by positivity)
    have s1 : (P.q : ℝ) ^ 2 ≤ (P.q : ℝ) * (N : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hq_le_N (Nat.cast_nonneg (α := ℝ) P.q)
    have s2 : ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) ≤ (P.q : ℝ) * (N : ℝ) :=
      mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) ha_le (by positivity) (by positivity)
    have s3 : ((P.q - P.r₁ : ℕ) : ℝ) * (a : ℝ) ≤ (P.q : ℝ) * (N : ℝ) :=
      mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) ha_le (by positivity) (by positivity)
    have hstep := mul_le_mul_of_nonneg_right (add_le_add (add_le_add s1 s2) s3)
      (show 0 ≤ ((P.g : ℝ) + 2) / (P.m₁ : ℝ) by positivity)
    have hNm : (N : ℝ) / (P.m₁ : ℝ) ≤ 20 / 9 * L := by
      rw [div_le_iff₀ hm1p]
      have h0 := (div_le_iff₀ hLpos).mp hm_lo
      linarith only [h0, show 20 / 9 * L * (P.m₁ : ℝ) = 20 / 9 * ((P.m₁ : ℝ) * L) by ring]
    have hstep2 := mul_le_mul_of_nonneg_left hNm
      (show 0 ≤ 3 * (P.q : ℝ) * ((P.g : ℝ) + 2) by positivity)
    have h1' : (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) ≤
        (P.q : ℝ) ^ 2 * (((P.g : ℝ) + 2) / (P.m₁ : ℝ)) :=
      mul_le_mul_of_nonneg_left (hll ((P.g : ℝ) + 2) (by positivity)) (sq_nonneg _)
    clear h1
    have hsum1 : (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
        ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) *
          Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
        ((P.q - P.r₁ : ℕ) : ℝ) * (a : ℝ) *
          Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) ≤
        3 * (P.q : ℝ) * ((P.g : ℝ) + 2) * ((N : ℝ) / (P.m₁ : ℝ)) :=
      (add_le_add (add_le_add h1' h2) h3).trans
        ((le_of_eq (by ring)).trans (hstep.trans (le_of_eq (by ring))))
    have hsum2 : 3 * (P.q : ℝ) * ((P.g : ℝ) + 2) * ((N : ℝ) / (P.m₁ : ℝ)) ≤
        (15 * (P.q : ℝ) + 8 * (P.q : ℝ) * (P.g : ℝ)) * L :=
      hstep2.trans (by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) P.q) hLpos.le,
          show (0 : ℝ) ≤ (P.q : ℝ) * (P.g : ℝ) * L by positivity])
    exact hsum1.trans hsum2
  have hlog_sp : ∀ x : ℝ, 0 ≤ x →
      Real.log ((P.m₁ : ℝ) + x) = Real.log (P.m₁ : ℝ) + Real.log (1 + x / (P.m₁ : ℝ)) :=
    fun x _ => by rw [← Real.log_mul hm1p.ne' (by positivity)]; congr 1; field_simp
  have hphi : ((P.q : ℝ) ^ 2 + ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) +
      ((P.q - P.r₁ : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) ^ 2) * Real.log (P.m₁ : ℝ) ≤
      Real.log (F0 N : ℝ) - ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) := by
    have h0 := phi_le_log_F0 hm1 hm1_N
    dsimp only [phi] at h0
    rw [Nat.cast_sub hm1_N.le] at h0
    rw [Nat.cast_sub hc1_q, Nat.cast_sub hr1_q]
    linarith only [h0, show ((P.q : ℝ) ^ 2 + ((P.q : ℝ) - (P.c₁ : ℝ)) * (a : ℝ) +
      ((P.q : ℝ) - (P.r₁ : ℝ)) * (a : ℝ) + (a : ℝ) ^ 2) * Real.log (P.m₁ : ℝ) =
      ((N : ℝ) - (P.m₁ : ℝ)) ^ 2 * Real.log (P.m₁ : ℝ) -
      ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) by rw [ha_eq]; ring]
  have h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * L ≤ 11 / 10 * (P.q : ℝ) * (N : ℝ) := by
    have t1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
    have hm := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg (α := ℝ) P.q)
    linarith only [hm, show (P.q : ℝ) * ((P.m₁ : ℝ) * L) = (P.q : ℝ) * (P.m₁ : ℝ) * L by ring]
  have hg_sub : (P.wL : ℝ) + (P.wR : ℝ) + (P.w₂ : ℝ) + 2 * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) ≤
      2 * (P.g : ℝ) := by
    dsimp only [SmallParams.g]; push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) P.r₂p, Nat.cast_nonneg (α := ℝ) P.wL,
      Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
  have hrc_g : (P.r₁ : ℝ) + (P.c₁ : ℝ) ≤ (P.g : ℝ) := by
    dsimp only [SmallParams.g]; push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) P.r₂p, Nat.cast_nonneg (α := ℝ) P.wL,
      Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
  have hchp : (0 : ℝ) < (Nat.choose N P.m₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm1_N.le)
  have hcm_eq : (commonMulTight N P : ℝ) = (Nat.choose N P.m₁ : ℝ) *
      (N : ℝ) ^ (P.q + P.wL + P.wR + P.w₂ + 2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ +
        2 * P.q * (P.r₁ + P.c₁)) *
      (2 : ℝ) ^ (3 * P.q) * (Dterm : ℝ) * ((P.m₁ + P.g + 2 : ℕ) : ℝ) ^ (P.q ^ 2) *
      ((P.m₁ + P.c₁ + P.wR + 1 : ℕ) : ℝ) ^ ((P.q - P.c₁) * a) := by
    dsimp only [commonMulTight, Dterm, a]; push_cast; rfl
  change Real.log ((commonMulTight N P : ℝ) *
    ((P.m₁ + P.r₁ + P.wL + 1 : ℕ) : ℝ) ^ ((P.q - P.r₁) * a) * (P.m₁ : ℝ) ^ (a ^ 2)) ≤ _
  rw [hcm_eq]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have e1 : Real.log ((P.m₁ + P.g + 2 : ℕ) : ℝ) =
      Real.log (P.m₁ : ℝ) + Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) := by
    rw [show ((P.m₁ + P.g + 2 : ℕ) : ℝ) = (P.m₁ : ℝ) + ((P.g : ℝ) + 2) by push_cast; ring]
    exact hlog_sp _ (by positivity)
  have e2 : Real.log ((P.m₁ + P.c₁ + P.wR + 1 : ℕ) : ℝ) =
      Real.log (P.m₁ : ℝ) + Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) := by
    rw [show ((P.m₁ + P.c₁ + P.wR + 1 : ℕ) : ℝ) =
      (P.m₁ : ℝ) + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) by push_cast; ring]
    exact hlog_sp _ (by positivity)
  have e3 : Real.log ((P.m₁ + P.r₁ + P.wL + 1 : ℕ) : ℝ) =
      Real.log (P.m₁ : ℝ) + Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) := by
    rw [show ((P.m₁ + P.r₁ + P.wL + 1 : ℕ) : ℝ) =
      (P.m₁ : ℝ) + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) by push_cast; ring]
    exact hlog_sp _ (by positivity)
  have h3q2 : 3 * (P.q : ℝ) * Real.log 2 ≤ 3 * (P.q : ℝ) * L := by
    have hl2 : Real.log 2 ≤ L := by linarith [Real.log_two_lt_d9, hL1]
    exact mul_le_mul_of_nonneg_left hl2 (by positivity)
  have hdef : Real.log (N : ℝ) = L := rfl
  rw [e1, e2, e3, hdef]
  have m_gs := mul_le_mul_of_nonneg_right hg_sub hLpos.le
  have m_qrg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrc_g (Nat.cast_nonneg (α := ℝ) P.q)) hLpos.le
  have hql : 0 ≤ (P.q : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hLpos.le
  have hgl : 0 ≤ (P.g : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hLpos.le
  have hpowN : ((P.q + P.wL + P.wR + P.w₂ + 2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ +
        2 * P.q * (P.r₁ + P.c₁) : ℕ) : ℝ) * L ≤
      (P.q : ℝ) * L + 2 * (P.g : ℝ) * L + 11 / 10 * (P.q : ℝ) * (N : ℝ) +
      2 * (P.q : ℝ) * (P.g : ℝ) * L := by
    push_cast; nlinarith only [m_gs, h2qm, m_qrg]
  have h3q2' : ((3 * P.q : ℕ) : ℝ) * Real.log 2 ≤ 3 * (P.q : ℝ) * L := by
    push_cast; exact h3q2
  have hcomb : ((P.q ^ 2 : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) +
      (((P.q - P.c₁) * a : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) +
      (((P.q - P.r₁) * a : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) +
      ((a ^ 2 : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) ≤
      Real.log (F0 N : ℝ) - ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) := by
    refine le_trans (le_of_eq ?_) hphi; push_cast; ring
  have hinf' : ((P.q ^ 2 : ℕ) : ℝ) * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
      (((P.q - P.c₁) * a : ℕ) : ℝ) *
        Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
      (((P.q - P.r₁) * a : ℕ) : ℝ) *
        Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) ≤
      (15 * (P.q : ℝ) + 8 * (P.q : ℝ) * (P.g : ℝ)) * L := by
    refine le_trans (le_of_eq ?_) hinf; push_cast; ring
  nlinarith only [hch, hpowN, h3q2', hlog_d, hcomb, hinf', hql, hgl]

/-- Corollary for peak branch tuples (`1 ≤ q ≤ N / Dε`, `84 g < q`, `Mth g ≤ m₁`, `56 d < q`):
`log BaseT ≤ log (F0 N) + 117 / 100 * q * N` (uniformly all the way down to `q = 1`!). -/
private lemma log_tight_branch_base_le {N : ℕ} (P : SmallParams)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hL1 : 100000 ≤ Real.log (N : ℝ))
    (hNL4 : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (hm1 : 1 ≤ P.m₁) (hm1_N : P.m₁ < N) (hr1_q : P.r₁ ≤ P.q) (hc1_q : P.c₁ ≤ P.q)
    (hm_lo : 9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ))
    (hm_hi : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ))
    (hq1 : 1 ≤ P.q) (hg_lt : 84 * P.g < P.q) (hg_M : Mth * P.g ≤ P.m₁) (hd_lt : 56 * P.d < P.q)
    (ha_eq : ((N - P.m₁ - P.q : ℕ) : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ))
    (ha_le : ((N - P.m₁ - P.q : ℕ) : ℝ) ≤ (N : ℝ))
    (hq_le_N : (P.q : ℝ) ≤ (N : ℝ)) :
    let a := N - P.m₁ - P.q
    let pL := P.m₁ + P.r₁ + P.wL + 1
    Real.log ((commonMulTight N P : ℝ) * (pL : ℝ) ^ ((P.q - P.r₁) * a) * (P.m₁ : ℝ) ^ (a ^ 2)) ≤
      Real.log (F0 N : ℝ) + 117 / 100 * (P.q : ℝ) * (N : ℝ) := by
  intro a pL
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := by linarith only [hL1]
  have h0 := log_tight_common_le P hNpos hL1 hNL4 hrat hm1 hm1_N hr1_q hc1_q hm_lo hm_hi
    ha_eq ha_le hq_le_N
  dsimp only at h0
  have hq1r : (1 : ℝ) ≤ (P.q : ℝ) := Nat.one_le_cast.mpr hq1
  have h10kL : 10000 * L ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 3 := by nlinarith only [hL1, sq_nonneg L]
    linarith only [mul_le_mul_of_nonneg_right t1 hLpos.le, hNL4,
      show L ^ 3 * L = L ^ 4 by ring]
  have c1 : 1 / 1000 * (N : ℝ) ≤ 1 / 1000 * (P.q : ℝ) * (N : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hq1r hNpos.le]
  have c2 : (20 * (P.q : ℝ) + 3 * (P.g : ℝ)) * L ≤ 3 / 1000 * (P.q : ℝ) * (N : ℝ) := by
    have hgq : (P.g : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast (by omega : P.g ≤ P.q)
    have t : 20 * (P.q : ℝ) + 3 * (P.g : ℝ) ≤ 23 * (P.q : ℝ) := by linarith only [hgq]
    have m1 := mul_le_mul_of_nonneg_right t hLpos.le
    have m2 := mul_le_mul_of_nonneg_left h10kL (Nat.cast_nonneg (α := ℝ) P.q)
    nlinarith only [m1, m2]
  have c3 : 10 * (P.q : ℝ) * (P.g : ℝ) * L ≤ 2 / 1000 * (P.q : ℝ) * (N : ℝ) := by
    have hM10k : (10000 : ℝ) ≤ (Mth : ℝ) := by
      have : (60 : ℝ) ≤ Real.log (Mth : ℝ) := sixty_le_log_Mth
      have hMp : (0 : ℝ) < (Mth : ℝ) := Nat.cast_pos.mpr Mth_pos
      by_contra hlt; push Not at hlt
      have hl : Real.log (Mth : ℝ) ≤ Real.log 10000 := Real.log_le_log hMp hlt.le
      have h10 : Real.log (10000 : ℝ) ≤ 16 := by
        have : (10000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
        refine (Real.log_le_log (by norm_num) this).trans ?_
        rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith only [this, hl, h10]
    have hgM : (Mth : ℝ) * (P.g : ℝ) ≤ (P.m₁ : ℝ) := by exact_mod_cast hg_M
    have hgm : 10000 * (P.g : ℝ) ≤ (P.m₁ : ℝ) := le_trans
      (mul_le_mul_of_nonneg_right hM10k (Nat.cast_nonneg (α := ℝ) P.g)) hgM
    have hmL : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
    have hgL : 10000 * ((P.g : ℝ) * L) ≤ 11 / 20 * (N : ℝ) :=
      (by linarith only [mul_le_mul_of_nonneg_right hgm hLpos.le] :
        10000 * ((P.g : ℝ) * L) ≤ (P.m₁ : ℝ) * L).trans hmL
    have m := mul_le_mul_of_nonneg_left hgL (Nat.cast_nonneg (α := ℝ) P.q)
    linarith only [m, show (0 : ℝ) ≤ (P.q : ℝ) * (N : ℝ) by positivity,
      show (P.q : ℝ) * (10000 * ((P.g : ℝ) * L)) = 10000 * ((P.q : ℝ) * (P.g : ℝ) * L) by ring]
  have c4 : (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) ≤
      60 / 1000 * (P.q : ℝ) * (N : ℝ) := by
    split_ifs
    · have m := mul_le_mul_of_nonneg_right hq1r hNpos.le; linarith only [h10kL, m, hLpos]
    · have hdq : 56 * (P.d : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hd_lt.le
      have m := mul_le_mul_of_nonneg_right hdq hNpos.le
      linarith only [m, show (0 : ℝ) ≤ (P.q : ℝ) * (N : ℝ) by positivity,
        show 56 * (P.d : ℝ) * (N : ℝ) = 56 * ((P.d : ℝ) * (N : ℝ)) by ring]
  have hrc_nn : 0 ≤ ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hm1))
  linarith only [h0, c1, c2, c3, c4, hrc_nn, show (0 : ℝ) ≤ (P.q : ℝ) * (N : ℝ) by positivity]

/-- Arithmetic bound for branch `(F6)` (`u*` large fixed-point set on `B₀`). -/
private lemma branch_ustar_arith_le {N a : ℕ} {P : SmallParams} {BaseT F0l : ℝ}
    (hN100k : (100000 : ℝ) ≤ (N : ℝ)) (_hLpos : 0 < Real.log (N : ℝ))
    (h10kL : 10000 * Real.log (N : ℝ) ≤ (N : ℝ))
    (ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ)) (ha3_ge : 32 / 100 * (N : ℝ) ≤ ((a / 3 : ℕ) : ℝ))
    (hq1 : 1 ≤ P.q) (hq_D : (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hq6 : (P.q : ℝ) ≤ (N : ℝ) / 1000000) (hd_lt_q : 56 * P.d < P.q)
    (hm1 : 1 ≤ P.m₁) (hm1_M : 100 * (Mth : ℝ) ≤ (P.m₁ : ℝ))
    (hsub_pos : 0 < P.m₁ - P.m₁ / Mth)
    (hlogBase : Real.log BaseT ≤ F0l + 117 / 100 * (P.q : ℝ) * (N : ℝ)) :
    let tu := (a / 3 - (2 * P.d + 1)) * (a - (2 * P.d + 1))
    Real.log BaseT + Real.log (N : ℝ) +
      (tu : ℝ) * (Real.log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - Real.log (P.m₁ : ℝ)) ≤
      F0l - 108 / 100 * (P.q : ℝ) * (N : ℝ) := by
  intro tu
  set L := Real.log (N : ℝ)
  set bd := 2 * P.d + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN100k]
  have hMpos : (0 : ℝ) < (Mth : ℝ) := Nat.cast_pos.mpr Mth_pos
  have hDpos : (0 : ℝ) < (Dε : ℝ) := Nat.cast_pos.mpr Dε_pos'
  have hbd_sm : (bd : ℝ) ≤ 1 / 100 * (N : ℝ) := by
    have hdq : (P.d : ℝ) ≤ (P.q : ℝ) := Nat.cast_le.mpr (by omega)
    have hbdr : (bd : ℝ) = 2 * (P.d : ℝ) + 1 := by dsimp [bd]; push_cast; ring
    linarith only [hdq, hq6, hN100k, hbdr]
  have htu_ge : 3 / 10 * (N : ℝ) ^ 2 ≤ (tu : ℝ) := by
    have r1 : 31 / 100 * (N : ℝ) ≤ ((a / 3 - bd : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.cast_le.mp (show (bd : ℝ) ≤ ((a / 3 : ℕ) : ℝ) by
        linarith only [hbd_sm, ha3_ge, hNpos]))]
      linarith only [hbd_sm, ha3_ge]
    have r2 : 98 / 100 * (N : ℝ) ≤ ((a - bd : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.cast_le.mp (show (bd : ℝ) ≤ (a : ℝ) by
        linarith only [hbd_sm, ha_ge, hNpos]))]
      linarith only [hbd_sm, ha_ge]
    change 3 / 10 * (N : ℝ) ^ 2 ≤ (((a / 3 - bd) * (a - bd) : ℕ) : ℝ); push_cast
    linarith only [mul_le_mul r1 r2 (by positivity) (Nat.cast_nonneg _), sq_nonneg (N : ℝ)]
  have hlog_u : Real.log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - Real.log (P.m₁ : ℝ) ≤
      -(1 / (2 * (Mth : ℝ))) := by
    have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
    have hdm : (P.m₁ : ℝ) / (2 * (Mth : ℝ)) ≤ ((P.m₁ / Mth : ℕ) : ℝ) := by
      have h0 : (P.m₁ : ℝ) < (Mth : ℝ) * (((P.m₁ / Mth : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ P.m₁ Mth_pos
      rw [div_le_iff₀ (by positivity)]; nlinarith only [h0, hm1_M, hMpos]
    rw [← Real.log_div (Nat.cast_pos.mpr hsub_pos).ne' hm1p.ne',
      Nat.cast_sub (Nat.div_le_self _ _)]
    have h1 : ((P.m₁ : ℝ) - ((P.m₁ / Mth : ℕ) : ℝ)) / (P.m₁ : ℝ) ≤ 1 - 1 / (2 * (Mth : ℝ)) := by
      rw [sub_div, div_self hm1p.ne']
      linarith [div_le_div_of_nonneg_right hdm hm1p.le,
        show (P.m₁ : ℝ) / (2 * (Mth : ℝ)) / (P.m₁ : ℝ) = 1 / (2 * (Mth : ℝ)) by field_simp]
    have hpos : 0 < ((P.m₁ : ℝ) - ((P.m₁ / Mth : ℕ) : ℝ)) / (P.m₁ : ℝ) := by
      rw [← Nat.cast_sub (Nat.div_le_self _ _)]; exact div_pos (Nat.cast_pos.mpr hsub_pos) hm1p
    refine (Real.log_le_log hpos h1).trans ?_
    refine (Real.log_le_sub_one_of_pos (lt_of_lt_of_le hpos h1)).trans (le_of_eq (by ring))
  have hsav := mul_le_mul_of_nonneg_left hlog_u (Nat.cast_nonneg (α := ℝ) tu)
  have hsav2 := mul_le_mul_of_nonneg_right htu_ge (show 0 ≤ 1 / (2 * (Mth : ℝ)) by positivity)
  have hcost : 226 / 100 * (P.q : ℝ) * (N : ℝ) ≤ 3 / 20 * ((N : ℝ) ^ 2 / (Mth : ℝ)) := by
    have m1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hq_D hNpos.le) (by norm_num : (0 : ℝ) ≤ 226 / 100)
    have m2 : 226 / 100 * ((N : ℝ) ^ 2 / (Dε : ℝ)) ≤ 3 / 20 * ((N : ℝ) ^ 2 / (Mth : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hDpos hMpos]
      nlinarith only [eight_hundred_mul_Mth_le_Dε, sq_nonneg (N : ℝ)]
    linarith only [m1, m2,
      show 226 / 100 * ((P.q : ℝ) * (N : ℝ)) = 226 / 100 * (P.q : ℝ) * (N : ℝ) by ring,
      show 226 / 100 * ((N : ℝ) / (Dε : ℝ) * (N : ℝ)) =
        226 / 100 * ((N : ℝ) ^ 2 / (Dε : ℝ)) by ring]
  have hL_qN : L ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
    have m := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hq1 : (1 : ℝ) ≤ (P.q : ℝ)) hNpos.le
    linarith only [h10kL, m, _hLpos]
  linarith only [hlogBase, hsav, hsav2, hcost, hL_qN,
    show (tu : ℝ) * -(1 / (2 * (Mth : ℝ))) = -((tu : ℝ) * (1 / (2 * (Mth : ℝ)))) by ring,
    show 3 / 10 * (N : ℝ) ^ 2 * (1 / (2 * (Mth : ℝ))) =
      3 / 20 * ((N : ℝ) ^ 2 / (Mth : ℝ)) by ring]

/-- Sharp peak branch bound for ALL `1 ≤ P.q ≤ N / Dε` (with `Mth = 2 ^ 150, Dε = 10 ^ 50`):
every `IsPeakBranch` tuple `P` has `(S.card : ℝ) ≤ Real.exp (-(21 / 20) * P.q * N) * F0 N`! -/
private lemma card_peak_branch_tuple_le {N : ℕ}
    (hL : 100000 * (Mth : ℝ) ≤ Real.log (N : ℝ))
    (hNL4 : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (P : SmallParams) (hm_sm : Dε * (P.m₁ + P.q) ≤ N)
    (S : Finset (Fin N → Fin N → Fin N))
    (hS : ∀ op ∈ S, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
      paramsOf op (maxIndepSet op) = P ∧ IsPeakBranch op) :
    (S.card : ℝ) ≤ Real.exp (-(21 / 20) * (P.q : ℝ) * (N : ℝ)) * (F0 N : ℝ) := by
  classical
  by_cases hne : S.card = 0
  · rw [hne, Nat.cast_zero]; positivity
  obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨_, _, hp_w, hpb_w⟩ := hS op_w hop_w
  dsimp only [IsPeakBranch] at hpb_w; rw [hp_w] at hpb_w
  rcases hpb_w with ⟨hm_lo, hm_hi, hq1, hg_lt, hg_M, hd_lt_q, _⟩
  set L := Real.log (N : ℝ)
  have hMpos : (0 : ℝ) < (Mth : ℝ) := Nat.cast_pos.mpr Mth_pos
  have hM1 : (1 : ℝ) ≤ (Mth : ℝ) := Nat.one_le_cast.mpr Mth_pos
  have hL1 : 100000 ≤ L := by nlinarith only [hL, hM1]
  have hLpos : 0 < L := by linarith only [hL1]
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos hLpos 4) hNL4
  have h10kL : 10000 * L ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 3 := by nlinarith only [hL1, sq_nonneg L]
    linarith only [mul_le_mul_of_nonneg_right t1 hLpos.le, hNL4,
      show L ^ 3 * L = L ^ 4 by ring]
  have hN100k : (100000 : ℝ) ≤ (N : ℝ) := by linarith only [h10kL, hL1]
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hN2 : 2 ≤ N := Nat.cast_le.mp (show (2 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hDpos : (0 : ℝ) < (Dε : ℝ) := Nat.cast_pos.mpr Dε_pos'
  have hD6 : (1000000 : ℝ) ≤ (Dε : ℝ) := million_le_Dε
  have hmq_D : (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ) := by
    rw [le_div_iff₀ hDpos]; exact_mod_cast (by linarith only [hm_sm] : (P.m₁ + P.q) * Dε ≤ N)
  have hq_D : (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ) := by
    linarith only [hmq_D, Nat.cast_nonneg (α := ℝ) P.m₁]
  have hq6 : (P.q : ℝ) ≤ (N : ℝ) / 1000000 :=
    hq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
  have hm1_M : 100 * (Mth : ℝ) ≤ (P.m₁ : ℝ) := by
    refine le_trans ?_ hm_lo
    rw [le_div_iff₀ hLpos]
    have t1 : 1000 * (Mth : ℝ) ≤ L := by linarith only [hL, hMpos]
    have t2 := mul_le_mul t1 (show L ≤ L ^ 3 by nlinarith only [hL1, sq_nonneg L])
      hLpos.le (by positivity)
    linarith only [t2, hNL4, show 1000 * (Mth : ℝ) * L = 1000 * ((Mth : ℝ) * L) by ring,
      show L * L ^ 3 = L ^ 4 by ring]
  have hm1 : 1 ≤ P.m₁ := by
    exact_mod_cast (show (1 : ℝ) ≤ (P.m₁ : ℝ) by linarith only [hm1_M, hM1])
  have hm1_N : P.m₁ < N := by
    have : (P.m₁ : ℝ) ≤ (N : ℝ) / 1000000 :=
      (show (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ) by
        linarith only [hmq_D, Nat.cast_nonneg (α := ℝ) P.q]).trans
      (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
    exact_mod_cast (show (P.m₁ : ℝ) < (N : ℝ) by linarith only [this, hNpos])
  set a := N - P.m₁ - P.q
  have ha_eq : (a : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ) := by
    have hle : P.m₁ + P.q ≤ N := by
      have := hmq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
      exact_mod_cast (show (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) by linarith only [this, hNpos])
    rw [show a = N - (P.m₁ + P.q) by omega, Nat.cast_sub hle]; push_cast; ring
  have ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ) := by
    have := hmq_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
    linarith only [ha_eq, this, hNpos]
  have ha_le : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  have ha3 : 3 ≤ a := Nat.cast_le.mp (show (3 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN100k])
  have ha3_ge : 32 / 100 * (N : ℝ) ≤ ((a / 3 : ℕ) : ℝ) := by
    have h0 : (a : ℝ) < 3 * (((a / 3 : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ a (by norm_num : 0 < 3)
    linarith only [h0, ha_ge, hN100k]
  have hr1_q : P.r₁ ≤ P.q := by have : P.r₁ ≤ P.g := by dsimp [SmallParams.g]; omega
                                omega
  have hc1_q : P.c₁ ≤ P.q := by have : P.c₁ ≤ P.g := by dsimp [SmallParams.g]; omega
                                omega
  set pL := P.m₁ + P.r₁ + P.wL + 1
  have hpL_ge : P.m₁ ≤ pL := by omega
  have hlog_pL : L / 2 ≤ Real.log (pL : ℝ) := by
    refine le_trans ?_ (Real.log_le_log (Nat.cast_pos.mpr hm1) (Nat.cast_le.mpr hpL_ge))
    have hsq : (N : ℝ) ≤ (P.m₁ : ℝ) ^ 2 := by
      have h1 : (N : ℝ) / (3 * L) ≤ (P.m₁ : ℝ) := le_trans
        (by rw [div_le_div_iff₀ (by positivity) hLpos]; nlinarith only [hNpos, hLpos]) hm_lo
      have h0 := (div_le_iff₀ (show (0 : ℝ) < 3 * L by positivity)).mp h1
      have hm := mul_le_mul h0 h0 (by positivity) (by positivity)
      have h9L2 : 9 * L ^ 2 ≤ (N : ℝ) := by
        have t1 : (9 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
        linarith only [mul_le_mul_of_nonneg_right t1 (sq_nonneg L), hNL4,
          show L ^ 2 * L ^ 2 = L ^ 4 by ring]
      have hm2 := mul_le_mul_of_nonneg_right h9L2 (sq_nonneg (P.m₁ : ℝ))
      nlinarith only [hm, hm2, hNpos]
    have := Real.log_le_log hNpos hsq; rw [Real.log_pow] at this; push_cast at this
    have hd : Real.log (N : ℝ) = L := rfl; linarith only [this, hd]
  have h1000N : 1000 * (N : ℝ) ≤ ((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ) := by
    have hm := mul_le_mul ha3_ge hlog_pL (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hL1 hNpos.le
    linarith only [hm, hm2,
      show 32 / 100 * (N : ℝ) * (L / 2) = 4 / 25 * ((N : ℝ) * L) by ring,
      show (N : ℝ) * 100000 = 100000 * (N : ℝ) by ring]
  have hcm_pos : (0 : ℝ) < (commonMulTight N P : ℝ) :=
    Nat.cast_pos.mpr (commonMulTight_pos hm1 hm1_N.le)
  set BaseT : ℝ := (commonMulTight N P : ℝ) * (pL : ℝ) ^ ((P.q - P.r₁) * a) * (P.m₁ : ℝ) ^ (a ^ 2)
  have hlogBase : Real.log BaseT ≤ Real.log (F0 N : ℝ) + 117 / 100 * (P.q : ℝ) * (N : ℝ) :=
    log_tight_branch_base_le P hNpos hL1 hNL4 hrat hm1 hm1_N hr1_q hc1_q hm_lo hm_hi
      hq1 hg_lt hg_M hd_lt_q ha_eq ha_le (by linarith only [hq6, hNpos])
  set k := (P.q + 13) / 14
  have hk_ge : (P.q : ℝ) / 14 ≤ (k : ℝ) := by
    have : (P.q : ℝ) ≤ 14 * (k : ℝ) := by exact_mod_cast (show P.q ≤ 14 * k by omega)
    linarith only [this]
  have hk_le_q : k ≤ P.q := by omega
  have hk_le_qr : k ≤ P.q - P.r₁ := by
    have : P.r₁ ≤ P.g := by dsimp [SmallParams.g]; omega
    omega
  have hqL_sm : (P.q : ℝ) * Real.log 2 + 2 * (k : ℝ) * L ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
    have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hkq : (k : ℝ) ≤ (P.q : ℝ) := Nat.cast_le.mpr hk_le_q
    have m1 := mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg (α := ℝ) P.q)
    have m2 := mul_le_mul_of_nonneg_right hkq hLpos.le
    have m3 := mul_le_mul_of_nonneg_left h10kL (Nat.cast_nonneg (α := ℝ) P.q)
    have m4 := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg (α := ℝ) P.q)
    linarith only [m1, m2, m3, m4,
      show (P.q : ℝ) * (10000 * L) = 10000 * ((P.q : ℝ) * L) by ring]
  have hcom : ∀ T : Finset (Fin N → Fin N → Fin N), T ⊆ S →
      ∀ op ∈ T, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
        (maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op) = P := fun T hTS op hop => by
    obtain ⟨ha, hi, hp, _⟩ := hS op (hTS hop)
    have hcp := card_partition_smallM hi
    have e1 : (coreB0 op (maxIndepSet op)).card = P.m₁ := congr_arg SmallParams.m₁ hp
    have e2 : (remB1 op (maxIndepSet op)).card = P.q := congr_arg SmallParams.q hp
    exact ⟨ha, hi, Finset.card_pos.mp (by omega), hp⟩
  set Tgt : ℝ := Real.exp (Real.log (F0 N : ℝ) - 108 / 100 * (P.q : ℝ) * (N : ℝ))
  have hgoal : ∀ (T : Finset (Fin N → Fin N → Fin N)) (M : ℕ),
      T.card ≤ commonMulTight N P * M → 0 < M →
      Real.log ((commonMulTight N P : ℝ) * (M : ℝ)) ≤
        Real.log (F0 N : ℝ) - 108 / 100 * (P.q : ℝ) * (N : ℝ) → (T.card : ℝ) ≤ Tgt :=
    fun T M hle hMp hlog =>
      (Nat.cast_le.mpr hle).trans (by
        rw [Nat.cast_mul]; exact (Real.log_le_iff_le_exp (by positivity)).mp hlog)
  let S1 := S.filter fun op => P.q ≤ 14 * (setIdL op (maxIndepSet op)).card
  let S2 := S.filter fun op => P.q ≤ 14 * (setLowL op (maxIndepSet op)).card
  let S3 := S.filter fun op => P.q ≤ 14 * (setR2s op (maxIndepSet op)).card
  let S4 := S.filter fun op => P.q ≤ 14 * (setEl op (maxIndepSet op)).card ∧
    ∀ u ∈ setB1d op (maxIndepSet op),
      ((coreB0 op (maxIndepSet op)).filter fun b => op u b = b).card ≤ P.m₁ / Mth
  let S5 := S.filter fun op => P.q ≤ 14 * (setSL op (maxIndepSet op)).card ∧
    ∀ u ∈ setB1d op (maxIndepSet op),
      ((coreB0 op (maxIndepSet op)).filter fun b => op u b = b).card ≤ P.m₁ / Mth
  let S6 := S.filter fun op => ∃ u ∈ setB1d op (maxIndepSet op),
    P.m₁ / Mth < ((coreB0 op (maxIndepSet op)).filter fun b => op u b = b).card
  have hcov : S ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := fun op hop => by
    have h6 := (hS op hop).2.2.2.2.2.2.2.2.2
    rw [(hS op hop).2.2.1] at h6
    simp only [S1, S2, S3, S4, S5, S6, Finset.mem_union, Finset.mem_filter]
    rcases h6 with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hop, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hop, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hop, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hop, h⟩))
    · exact Or.inl (Or.inr ⟨hop, h⟩)
    · exact Or.inr ⟨hop, h⟩
  have hqN_nn : 0 ≤ (P.q : ℝ) * (N : ℝ) := by positivity
  have hkL_nn : 0 ≤ (k : ℝ) * L := by positivity
  have hq2_nn : 0 ≤ (P.q : ℝ) * Real.log 2 := by positivity
  have hl2_7 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hm1_ne : (P.m₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
  have hpL_ne : (pL : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hpL_ge)).ne'
  have h2p_ne : ∀ e : ℕ, ((2 : ℝ) ^ e) ≠ 0 := fun e => pow_ne_zero e (by norm_num)
  have hNp_ne : ∀ e : ℕ, ((N : ℝ) ^ e) ≠ 0 := fun e => pow_ne_zero e hNpos.ne'
  have hlogBT : Real.log BaseT = Real.log (commonMulTight N P : ℝ) +
      (((P.q - P.r₁) * a : ℕ) : ℝ) * Real.log (pL : ℝ) +
      ((a ^ 2 : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) := by
    dsimp only [BaseT]
    rw [Real.log_mul (mul_ne_zero hcm_pos.ne' (pow_ne_zero _ hpL_ne)) (pow_ne_zero _ hm1_ne),
      Real.log_mul hcm_pos.ne' (pow_ne_zero _ hpL_ne), Real.log_pow, Real.log_pow]
  have hlog5 : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 → ∀ e₁ e₂ : ℕ,
      Real.log ((commonMulTight N P : ℝ) * (x * y * z * (pL : ℝ) ^ e₁ * (P.m₁ : ℝ) ^ e₂)) =
      Real.log (commonMulTight N P : ℝ) + Real.log x + Real.log y + Real.log z +
      (e₁ : ℝ) * Real.log (pL : ℝ) + (e₂ : ℝ) * Real.log (P.m₁ : ℝ) :=
    fun x y z hx hy hz e₁ e₂ => by
      have p1 := pow_ne_zero e₁ hpL_ne; have p2 := pow_ne_zero e₂ hm1_ne
      have xy := mul_ne_zero hx hy; have xyz := mul_ne_zero xy hz
      rw [Real.log_mul hcm_pos.ne' (mul_ne_zero (mul_ne_zero xyz p1) p2),
        Real.log_mul (mul_ne_zero xyz p1) p2, Real.log_mul xyz p1, Real.log_mul xy hz,
        Real.log_mul hx hy, Real.log_pow, Real.log_pow]
      ring
  -- (F1) `IdL`
  have hb1 : (S1.card : ℝ) ≤ Tgt := by
    refine hgoal S1 _ (card_le_commonMulTight_mul hN1 P S1 (hcom S1 (Finset.filter_subset _ _)) _
      fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
        fiber_idL_le htf.cf fun op h => hFA op h ▸ (Finset.mem_filter.mp (hFS h)).2)
      (by positivity) ?_
    have hsub : k * (a / 3) ≤ (P.q - P.r₁) * a :=
      Nat.mul_le_mul hk_le_qr (Nat.div_le_self a 3)
    have heq : Real.log ((commonMulTight N P : ℝ) *
        ((2 ^ P.q * 2 ^ (k * a) *
          pL ^ ((P.q - P.r₁) * a - k * (a / 3)) * P.m₁ ^ (a ^ 2) : ℕ) : ℝ)) =
        Real.log BaseT + (P.q : ℝ) * Real.log 2 + (k : ℝ) * (a : ℝ) * Real.log 2 -
        (k : ℝ) * ((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ) := by
      have h0 := hlog5 ((2 : ℝ) ^ P.q) ((2 : ℝ) ^ (k * a)) 1 (h2p_ne _) (h2p_ne _) one_ne_zero
        ((P.q - P.r₁) * a - k * (a / 3)) (a ^ 2)
      rw [mul_one, Real.log_one, Real.log_pow, Real.log_pow, Nat.cast_sub hsub] at h0
      push_cast at h0 hlogBT ⊢; linarith only [h0, hlogBT]
    rw [heq]
    have h1 : (k : ℝ) * (a : ℝ) * Real.log 2 ≤ (k : ℝ) * (N : ℝ) := by
      have m1 := mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg (α := ℝ) k)
      have m2 := mul_le_mul_of_nonneg_left hl2_7.le (show 0 ≤ (k : ℝ) * (a : ℝ) by positivity)
      linarith only [m1, m2, show 0 ≤ (k : ℝ) * (a : ℝ) by positivity]
    have h2 := mul_le_mul_of_nonneg_left h1000N (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_le_mul_of_nonneg_right hk_ge hNpos.le
    linarith only [hlogBase, hqL_sm, hkL_nn, h1, h2, h3, hqN_nn,
      show (k : ℝ) * (1000 * (N : ℝ)) = 1000 * ((k : ℝ) * (N : ℝ)) by ring,
      show (k : ℝ) * (((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ)) =
        (k : ℝ) * ((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ) by ring,
      show (P.q : ℝ) / 14 * (N : ℝ) = 1 / 14 * ((P.q : ℝ) * (N : ℝ)) by ring]
  -- (F2) `LowL` (uses `Mth = 2 ^ 150` => `log (2 / Mth) ≤ -102`, saving `2.28 * q * N`!)
  have hb2 : (S2.card : ℝ) ≤ Tgt := by
    refine hgoal S2 _ (card_le_commonMulTight_mul hN1 P S2 (hcom S2 (Finset.filter_subset _ _)) _
      fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
        fiber_lowL_le htf.cf fun op h => hFA op h ▸ (Finset.mem_filter.mp (hFS h)).2)
      (by positivity) ?_
    have hsub : k * (a / 3) ≤ (P.q - P.r₁) * a :=
      Nat.mul_le_mul hk_le_qr (Nat.div_le_self a 3)
    have heq : Real.log ((commonMulTight N P : ℝ) *
        ((2 ^ P.q * 2 ^ (k * a) * (P.r₁ + P.wL + 1) ^ (k * (a / 3)) *
          pL ^ ((P.q - P.r₁) * a - k * (a / 3)) * P.m₁ ^ (a ^ 2) : ℕ) : ℝ)) =
        Real.log BaseT + (P.q : ℝ) * Real.log 2 + (k : ℝ) * (a : ℝ) * Real.log 2 +
        (k : ℝ) * ((a / 3 : ℕ) : ℝ) *
          (Real.log ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) - Real.log (pL : ℝ)) := by
      have h0 := hlog5 ((2 : ℝ) ^ P.q) ((2 : ℝ) ^ (k * a))
        (((P.r₁ + P.wL + 1 : ℕ) : ℝ) ^ (k * (a / 3))) (h2p_ne _) (h2p_ne _)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
        ((P.q - P.r₁) * a - k * (a / 3)) (a ^ 2)
      rw [Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hsub] at h0
      push_cast at h0 hlogBT ⊢; linarith only [h0, hlogBT]
    rw [heq]
    have hrat102 : Real.log ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) - Real.log (pL : ℝ) ≤ -102 := by
      set u := (P.r₁ : ℝ) + (P.wL : ℝ) + 1
      have hu : 0 < u := by positivity
      have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
      have hle : u ≤ 2 * (P.m₁ : ℝ) / (Mth : ℝ) := by
        rw [le_div_iff₀ hMpos]
        have hgM : (Mth : ℝ) * (P.g : ℝ) ≤ (P.m₁ : ℝ) := by exact_mod_cast hg_M
        have hrg : (P.r₁ : ℝ) + (P.wL : ℝ) ≤ (P.g : ℝ) := by
          dsimp only [SmallParams.g]; push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) P.c₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
            Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
        dsimp only [u]
        linarith only [hgM, mul_le_mul_of_nonneg_left hrg hMpos.le, hm1_M, hMpos]
      rw [← Real.log_div hu.ne' (by positivity)]
      have h1 : u / (pL : ℝ) ≤ 2 / (Mth : ℝ) :=
        (div_le_div_of_nonneg_left hu.le hm1p (Nat.cast_le.mpr hpL_ge)).trans
          ((div_le_div_of_nonneg_right hle hm1p.le).trans (le_of_eq (by field_simp)))
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_div (by norm_num) hMpos.ne']
      linarith only [hundred_three_le_log_Mth, hl2_7]
    have h1 := mul_le_mul_of_nonneg_left hrat102
      (show 0 ≤ (k : ℝ) * ((a / 3 : ℕ) : ℝ) by positivity)
    have h2 : (k : ℝ) * (a : ℝ) * Real.log 2 ≤ 7 / 10 * ((k : ℝ) * (N : ℝ)) := by
      have m1 := mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg (α := ℝ) k)
      have m2 := mul_le_mul_of_nonneg_left hl2_7.le (show 0 ≤ (k : ℝ) * (a : ℝ) by positivity)
      linarith only [m1, m2,
        show (k : ℝ) * (a : ℝ) * (7 / 10) = 7 / 10 * ((k : ℝ) * (a : ℝ)) by ring]
    have h3 := mul_le_mul_of_nonneg_left ha3_ge (Nat.cast_nonneg (α := ℝ) k)
    have h4 := mul_le_mul_of_nonneg_right hk_ge hNpos.le
    linarith only [hlogBase, hqL_sm, hkL_nn, h1, h2, h3, h4, hqN_nn,
      show (k : ℝ) * (32 / 100 * (N : ℝ)) = 32 / 100 * ((k : ℝ) * (N : ℝ)) by ring,
      show (P.q : ℝ) / 14 * (N : ℝ) = 1 / 14 * ((P.q : ℝ) * (N : ℝ)) by ring]
  -- (F3) `R2s`
  have hb3 : (S3.card : ℝ) ≤ Tgt := by
    refine hgoal S3 _ (card_le_commonMulTight_mul hN1 P S3 (hcom S3 (Finset.filter_subset _ _)) _
      fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
        fiber_r2s_le hN1 ha3 htf.cf fun op h => hFA op h ▸ (Finset.mem_filter.mp (hFS h)).2)
      (by positivity) ?_
    set z₀ := (k + 2) / 3
    have hz_ge : (P.q : ℝ) / 42 ≤ (z₀ : ℝ) := by
      have : (k : ℝ) ≤ 3 * (z₀ : ℝ) := by exact_mod_cast (show k ≤ 3 * z₀ by omega)
      linarith only [this, hk_ge]
    have hz_k : z₀ ≤ k := by omega
    have hsub : z₀ * (a / 3) ≤ (P.q - P.r₁) * a :=
      Nat.mul_le_mul (hz_k.trans hk_le_qr) (Nat.div_le_self a 3)
    have heq : Real.log ((commonMulTight N P : ℝ) *
        ((2 ^ P.q * N ^ z₀ * pL ^ ((P.q - P.r₁) * a - z₀ * (a / 3)) * P.m₁ ^ (a ^ 2) : ℕ) : ℝ)) =
        Real.log BaseT + (P.q : ℝ) * Real.log 2 + (z₀ : ℝ) * L -
        (z₀ : ℝ) * ((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ) := by
      have h0 := hlog5 ((2 : ℝ) ^ P.q) ((N : ℝ) ^ z₀) 1 (h2p_ne _) (hNp_ne _) one_ne_zero
        ((P.q - P.r₁) * a - z₀ * (a / 3)) (a ^ 2)
      rw [mul_one, Real.log_one, Real.log_pow, Real.log_pow, Nat.cast_sub hsub] at h0
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd] at h0; push_cast at h0 hlogBT ⊢; linarith only [h0, hlogBT]
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz_k) hLpos.le
    have h2 := mul_le_mul_of_nonneg_left h1000N (Nat.cast_nonneg (α := ℝ) z₀)
    have h3 := mul_le_mul_of_nonneg_right hz_ge hNpos.le
    linarith only [hlogBase, hqL_sm, hkL_nn, h1, h2, h3, hqN_nn,
      show (z₀ : ℝ) * (1000 * (N : ℝ)) = 1000 * ((z₀ : ℝ) * (N : ℝ)) by ring,
      show (z₀ : ℝ) * (((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ)) =
        (z₀ : ℝ) * ((a / 3 : ℕ) : ℝ) * Real.log (pL : ℝ) by ring,
      show (P.q : ℝ) / 42 * (N : ℝ) = 1 / 42 * ((P.q : ℝ) * (N : ℝ)) by ring]
  -- (F4) `El`
  have hb4 : (S4.card : ℝ) ≤ Tgt := by
    refine hgoal S4 _ (card_le_commonMulTight_mul hN1 P S4 (hcom S4 (Finset.filter_subset _ _)) _
      fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
        fiber_el_le hN1 htf.cf fun op h => by
          have hf := (Finset.mem_filter.mp (hFS h)).2
          rwa [hFA op h, (htf.cf.mem op h).2.2.1] at hf)
      (by positivity) ?_
    set qE := P.m₁ / Mth + P.r₁ + P.wL + 1
    have heq : Real.log ((commonMulTight N P : ℝ) *
        ((2 ^ P.q * N ^ k * qE ^ (k * a) * pL ^ ((P.q - P.r₁ - k) * a) * P.m₁ ^ (a ^ 2) : ℕ) : ℝ)) =
        Real.log BaseT + (P.q : ℝ) * Real.log 2 + (k : ℝ) * L +
        (k : ℝ) * (a : ℝ) * (Real.log (qE : ℝ) - Real.log (pL : ℝ)) := by
      have h0 := hlog5 ((2 : ℝ) ^ P.q) ((N : ℝ) ^ k) ((qE : ℝ) ^ (k * a))
        (h2p_ne _) (hNp_ne _) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
        ((P.q - P.r₁ - k) * a) (a ^ 2)
      rw [Real.log_pow, Real.log_pow, Real.log_pow,
        Nat.cast_mul (P.q - P.r₁ - k) a, Nat.cast_sub hk_le_qr] at h0
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd] at h0; push_cast at h0 hlogBT ⊢; linarith only [h0, hlogBT]
    rw [heq]
    have hratE : Real.log (qE : ℝ) - Real.log (pL : ℝ) ≤ -50 := by
      have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
      have hqE_le : (qE : ℝ) ≤ 3 * (P.m₁ : ℝ) / (Mth : ℝ) := by
        rw [le_div_iff₀ hMpos]
        have hdiv : ((P.m₁ / Mth : ℕ) : ℝ) * (Mth : ℝ) ≤ (P.m₁ : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self P.m₁ Mth
        have hgM : (Mth : ℝ) * (P.g : ℝ) ≤ (P.m₁ : ℝ) := by exact_mod_cast hg_M
        have hrg : (P.r₁ : ℝ) + (P.wL : ℝ) ≤ (P.g : ℝ) := by
          dsimp only [SmallParams.g]; push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) P.c₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
            Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
        dsimp only [qE]; push_cast
        linarith only [hdiv, hgM, mul_le_mul_of_nonneg_left hrg hMpos.le, hm1_M, hMpos]
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 : (qE : ℝ) / (pL : ℝ) ≤ 3 / (Mth : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) hm1p (Nat.cast_le.mpr hpL_ge)).trans
          ((div_le_div_of_nonneg_right hqE_le hm1p.le).trans (le_of_eq (by field_simp)))
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_div (by norm_num) hMpos.ne']
      have hl3 : Real.log (3 : ℝ) ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [sixty_le_log_Mth, hl3]
    have h1 := mul_le_mul_of_nonneg_left hratE (show 0 ≤ (k : ℝ) * (a : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left ha_ge (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_le_mul_of_nonneg_right hk_ge hNpos.le
    linarith only [hlogBase, hqL_sm, hkL_nn, h1, h2, h3, hqN_nn,
      show (k : ℝ) * (99 / 100 * (N : ℝ)) = 99 / 100 * ((k : ℝ) * (N : ℝ)) by ring,
      show (P.q : ℝ) / 14 * (N : ℝ) = 1 / 14 * ((P.q : ℝ) * (N : ℝ)) by ring]
  -- (F5) `SL`
  have hb5 : (S5.card : ℝ) ≤ Tgt := by
    refine hgoal S5 _ (card_le_commonMulTight_mul hN1 P S5 (hcom S5 (Finset.filter_subset _ _)) _
      fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
        fiber_sL_le hN1 hm1 htf.cf fun op h => by
          have hf := (Finset.mem_filter.mp (hFS h)).2
          rwa [hFA op h, (htf.cf.mem op h).2.2.1] at hf)
      (by positivity) ?_
    set qS := max 1 (P.m₁ / Mth)
    have hka_le : k * a ≤ a ^ 2 := by
      rw [sq]; refine Nat.mul_le_mul_right a (hk_le_q.trans ?_)
      exact Nat.cast_le.mp (show (P.q : ℝ) ≤ (a : ℝ) by linarith only [hq6, ha_ge, hNpos])
    have heq : Real.log ((commonMulTight N P : ℝ) *
        ((N ^ k * N ^ k * pL ^ ((P.q - P.r₁) * a) *
          qS ^ (k * a) * P.m₁ ^ (a ^ 2 - k * a) : ℕ) : ℝ)) =
        Real.log BaseT + 2 * (k : ℝ) * L +
        (k : ℝ) * (a : ℝ) * (Real.log (qS : ℝ) - Real.log (P.m₁ : ℝ)) := by
      have hqS_ne : (qS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h0 := hlog5 ((N : ℝ) ^ k) ((N : ℝ) ^ k) ((qS : ℝ) ^ (k * a))
        (hNp_ne _) (hNp_ne _) (pow_ne_zero _ hqS_ne) ((P.q - P.r₁) * a) (a ^ 2 - k * a)
      rw [show (N : ℝ) ^ k * (N : ℝ) ^ k * (qS : ℝ) ^ (k * a) * (pL : ℝ) ^ ((P.q - P.r₁) * a) =
        (N : ℝ) ^ k * (N : ℝ) ^ k * (pL : ℝ) ^ ((P.q - P.r₁) * a) * (qS : ℝ) ^ (k * a) by ring,
        Real.log_pow, Real.log_pow, Nat.cast_sub hka_le] at h0
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd] at h0; push_cast at h0 hlogBT ⊢; linarith only [h0, hlogBT]
    rw [heq]
    have hratS : Real.log (qS : ℝ) - Real.log (P.m₁ : ℝ) ≤ -50 := by
      have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
      have hqS_eq : qS = P.m₁ / Mth := max_eq_right ((Nat.le_div_iff_mul_le Mth_pos).mpr
        (by rw [one_mul]; exact_mod_cast (show (Mth : ℝ) ≤ (P.m₁ : ℝ) by
          linarith only [hm1_M, hMpos])))
      have hle : (qS : ℝ) / (P.m₁ : ℝ) ≤ 1 / (Mth : ℝ) := by
        rw [hqS_eq, div_le_div_iff₀ hm1p hMpos, one_mul]
        exact_mod_cast Nat.div_mul_le_self P.m₁ Mth
      rw [← Real.log_div (by positivity) hm1p.ne']
      refine (Real.log_le_log (by positivity) hle).trans ?_
      rw [one_div, Real.log_inv]; linarith only [sixty_le_log_Mth]
    have h1 := mul_le_mul_of_nonneg_left hratS (show 0 ≤ (k : ℝ) * (a : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left ha_ge (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_le_mul_of_nonneg_right hk_ge hNpos.le
    linarith only [hlogBase, hqL_sm, hq2_nn, h1, h2, h3, hqN_nn,
      show (k : ℝ) * (99 / 100 * (N : ℝ)) = 99 / 100 * ((k : ℝ) * (N : ℝ)) by ring,
      show (P.q : ℝ) / 14 * (N : ℝ) = 1 / 14 * ((P.q : ℝ) * (N : ℝ)) by ring]
  -- (F6) `u*` large fixed-point set on `B₀`
  have hb6 : (S6.card : ℝ) ≤ Tgt := by
    set bd := 2 * P.d + 1
    set tu := (a / 3 - bd) * (a - bd)
    have hsub_pos : 0 < P.m₁ - P.m₁ / Mth :=
      Nat.sub_pos_of_lt (Nat.div_lt_self (by omega) (by unfold Mth; norm_num))
    refine hgoal S6 _ (card_le_commonMulTight_mul hN1 P S6 (hcom S6 (Finset.filter_subset _ _)) _
      fun F A _ _ _ _ _ _ _ _ _ _ _ hFS hFA htf =>
        fiber_ustar_le hN1 hm1 ha3 htf.cf fun op h => by
          have hf := (Finset.mem_filter.mp (hFS h)).2
          rwa [hFA op h, (htf.cf.mem op h).2.2.1] at hf)
      (by positivity) ?_
    have htu_le : tu ≤ a ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (Nat.div_le_self a 3)) (Nat.sub_le _ _)
    have heq : Real.log ((commonMulTight N P : ℝ) *
        ((N * pL ^ ((P.q - P.r₁) * a) * (P.m₁ - P.m₁ / Mth) ^ tu * P.m₁ ^ (a ^ 2 - tu) : ℕ) : ℝ)) =
        Real.log BaseT + L +
        (tu : ℝ) * (Real.log (((P.m₁ - P.m₁ / Mth : ℕ) : ℝ)) - Real.log (P.m₁ : ℝ)) := by
      set sm := P.m₁ - P.m₁ / Mth
      have h0 := hlog5 (N : ℝ) 1 ((sm : ℝ) ^ tu) hNpos.ne' one_ne_zero
        (pow_ne_zero _ (Nat.cast_pos.mpr hsub_pos).ne') ((P.q - P.r₁) * a) (a ^ 2 - tu)
      rw [show (N : ℝ) * 1 * (sm : ℝ) ^ tu * (pL : ℝ) ^ ((P.q - P.r₁) * a) =
        (N : ℝ) * (pL : ℝ) ^ ((P.q - P.r₁) * a) * (sm : ℝ) ^ tu by ring,
        Real.log_one, Real.log_pow, Nat.cast_sub htu_le] at h0
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd] at h0; dsimp only [sm] at h0; push_cast at h0 hlogBT ⊢; linarith only [h0, hlogBT]
    rw [heq]
    exact branch_ustar_arith_le hN100k hLpos h10kL ha_ge ha3_ge hq1 hq_D hq6 hd_lt_q
      hm1 hm1_M hsub_pos hlogBase
  -- Sum the 6 branches: `6 * exp(-1.08 * q * N) ≤ exp(-1.05 * q * N)` since `3/100 * N ≥ 10`!
  have hsum : (S.card : ℝ) ≤ 6 * Tgt := by
    have hnat : S.card ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by
      have c := Finset.card_le_card hcov
      have u1 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
      have u2 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
      have u3 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
      have u4 := Finset.card_union_le (S1 ∪ S2) S3
      have u5 := Finset.card_union_le S1 S2
      omega
    refine (Nat.cast_le.mpr hnat).trans ?_; push_cast
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5)
      hb6).trans (le_of_eq (by ring))
  have h6 : (6 : ℝ) ≤ Real.exp (3 / 100 * (P.q : ℝ) * (N : ℝ)) := by
    have h10 : (10 : ℝ) ≤ 3 / 100 * (P.q : ℝ) * (N : ℝ) := by
      have m := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hq1 : (1 : ℝ) ≤ (P.q : ℝ)) hNpos.le
      linarith only [m, hN100k]
    refine le_trans ?_ (Real.exp_le_exp.mpr h10)
    have : (6 : ℝ) ≤ (Real.exp 1) ^ (10 : ℕ) := le_trans (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ 10)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10)
    rwa [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at this
  have hF0p : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos hN2)
  calc (S.card : ℝ) ≤ Real.exp (3 / 100 * (P.q : ℝ) * (N : ℝ)) * Tgt :=
        hsum.trans (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le)
    _ = Real.exp (-(21 / 20) * (P.q : ℝ) * (N : ℝ)) * Real.exp (Real.log (F0 N : ℝ)) := by
        dsimp only [Tgt]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = Real.exp (-(21 / 20) * (P.q : ℝ) * (N : ℝ)) * (F0 N : ℝ) := by rw [Real.exp_log hF0p]

/-- Tight base-fiber inequality: replaces `2 ^ (3 * N)` by `N ^ (kp + fL + fR)` (total witness
factor `N ^ (3 * (kp + fL + fR))`) and sets `bd = 0` when `P.d = 0` (since `A × B₀` and `B₀ × A`
are already fixed to `zstar` on `IsTightFiber`, removing border loss at `d = 0, g = 1`). -/
private lemma fiber_base_tight_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (hm1 : 1 ≤ P.m₁)
    {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    {XR XC : Finset (Fin N)} {zstar : Fin N}
    (htf : IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar) :
    let a := N - P.m₁ - P.q
    let kp := (P.r₂p + 4) / 5
    let fL := max ((P.wL + 2) / 3) P.w₂
    let fR := (P.wR + 2) / 3
    let bd := if P.d = 0 then 0 else 2 * P.d + 1
    let kept := (a - bd - fL) * (a - bd - fR)
    let omitA := (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
    F.card ≤ N ^ (3 * (kp + fL + fR)) *
      (P.m₁ + P.r₁ + P.wL + 1) ^ ((P.q - P.r₁ - kp) * a) *
      (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept) := by
  classical
  intro a kp fL fR bd kept omitA
  have hcf := htf.cf
  set pL := P.m₁ + P.r₁ + P.wL + 1
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀; set B₁c := B₁ \ (R₁ ∪ C₁)
  let z0 : Fin N := ⟨0, hN⟩
  have hZp : ∀ op ∈ F, ∃ Z ⊆ R₂p, Z.card = kp ∧
      ∀ v ∈ Z, ∃ p : Fin N × Fin N,
        p.1 ∈ B₁c \ Z ∧ p.2 ∈ B₁c \ Z ∧ op p.1 p.2 = v := fun op hop => by
    have hs := hcf.mem op hop
    have hbc : setB1c op A = B₁c := by
      simp [setB1c, remB1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, B₁c, B₁]
    have hmem : ∀ v ∈ R₂p, ∃ p : Fin N × Fin N,
        p.1 ∈ B₁c ∧ p.2 ∈ B₁c ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ op p.1 p.2 = v := fun v hv => by
      have := (Finset.mem_filter.mp (hs.2.2.2.2.2.1.symm ▸ hv)).2; rw [hbc] at this
      rcases this with ⟨u₁, h1, u₂, h2, n1, n2, e⟩; exact ⟨(u₁, u₂), h1, h2, n1, n2, e⟩
    let wp : Fin N → Fin N × Fin N := fun v => if h : v ∈ R₂p then (hmem v h).choose else (z0, z0)
    obtain ⟨Z, hZR, hZc, hZi⟩ := exists_indep_two_ceil (fun v => (wp v).1) (fun v => (wp v).2)
      R₂p fun v hv => by
        simp only [wp, dif_pos hv]
        exact ⟨(hmem v hv).choose_spec.2.2.1, (hmem v hv).choose_spec.2.2.2.1⟩
    rw [hcf.cards.2.2.2.2.1] at hZc
    refine ⟨Z, hZR, hZc, fun v hv => ?_⟩
    have hsp := (hmem v (hZR hv)).choose_spec
    have hi := hZi v hv; simp only [wp, dif_pos (hZR hv)] at hi
    exact ⟨_, Finset.mem_sdiff.mpr ⟨hsp.1, hi.1⟩, Finset.mem_sdiff.mpr ⟨hsp.2.1, hi.2⟩,
      hsp.2.2.2.2⟩
  have hRow : ∀ op ∈ F, ∃ Z ⊆ A, Z.card = fL ∧ ∀ y ∈ Z, ∃ p : Fin N × Fin N,
      ((p.1 ∈ B₁c ∧ p.2 ∈ B₁c) ∨ (p.1 ∈ B₁ ∧ p.2 ∈ A \ Z)) ∧ op p.1 p.2 = y := fun op hop => by
    have hs := hcf.mem op hop
    have hbc : setB1c op A = B₁c := by
      simp [setB1c, remB1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, B₁c, B₁]
    rcases le_total P.w₂ ((P.wL + 2) / 3) with hle | hle
    · have hfL : fL = (P.wL + 2) / 3 := max_eq_left hle
      have hmem : ∀ y ∈ WL, ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ p.2 ≠ y ∧ op p.1 p.2 = y :=
        fun y hy => by
          rcases (Finset.mem_filter.mp (hs.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u, hu, x, hx, ne, e⟩
          exact ⟨(u, x), by simpa [remB1, hs.2.2.1, B₁] using hu, hx, ne, e⟩
      let wp : Fin N → Fin N × Fin N := fun y => if h : y ∈ WL then (hmem y h).choose else (z0, z0)
      obtain ⟨Z, hZW, hZc, hZi⟩ := exists_indep_one_ceil (fun y => (wp y).2) WL fun y hy => by
        simp only [wp, dif_pos hy]; exact (hmem y hy).choose_spec.2.2.1
      rw [hcf.cards.2.2.2.2.2.1, ← hfL] at hZc
      refine ⟨Z, hZW.trans hcf.subs.2.2.2.1, hZc, fun y hy => ?_⟩
      have hsp := (hmem y (hZW hy)).choose_spec
      have hi := hZi y hy; simp only [wp, dif_pos (hZW hy)] at hi
      exact ⟨_, Or.inr ⟨hsp.1, Finset.mem_sdiff.mpr ⟨hsp.2.1, hi⟩⟩, hsp.2.2.2⟩
    · have hfL : fL = P.w₂ := max_eq_right hle
      refine ⟨W₂, hcf.subs.2.2.2.2.2.trans Finset.sdiff_subset,
        hcf.cards.2.2.2.2.2.2.2.1.trans hfL.symm, fun y hy => ?_⟩
      rcases (Finset.mem_filter.mp (hs.2.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u₁, h1, u₂, h2, e⟩
      rw [hbc] at h1 h2; exact ⟨(u₁, u₂), Or.inl ⟨h1, h2⟩, e⟩
  have hCol : ∀ op ∈ F, ∃ Z ⊆ A, Z.card = fR ∧ ∀ y ∈ Z, ∃ p : Fin N × Fin N,
      p.1 ∈ B₁ ∧ p.2 ∈ A \ Z ∧ op p.2 p.1 = y := fun op hop => by
    have hs := hcf.mem op hop
    have hmem : ∀ y ∈ WR, ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ p.2 ≠ y ∧ op p.2 p.1 = y :=
      fun y hy => by
        rcases (Finset.mem_filter.mp (hs.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u, hu, x, hx, ne, e⟩
        exact ⟨(u, x), by simpa [remB1_flipOp, coreB0_flipOp, remB1, hs.2.2.1, B₁] using hu,
          hx, ne, e⟩
    let wp : Fin N → Fin N × Fin N := fun y => if h : y ∈ WR then (hmem y h).choose else (z0, z0)
    obtain ⟨Z, hZW, hZc, hZi⟩ := exists_indep_one_ceil (fun y => (wp y).2) WR fun y hy => by
      simp only [wp, dif_pos hy]; exact (hmem y hy).choose_spec.2.2.1
    rw [hcf.cards.2.2.2.2.2.2.1] at hZc
    refine ⟨Z, hZW.trans hcf.subs.2.2.2.2.1, hZc, fun y hy => ?_⟩
    have hsp := (hmem y (hZW hy)).choose_spec
    have hi := hZi y hy; simp only [wp, dif_pos (hZW hy)] at hi
    exact ⟨_, hsp.1, Finset.mem_sdiff.mpr ⟨hsp.2.1, hi⟩, hsp.2.2.2⟩
  let sub3 := fun op =>
    if h : op ∈ F then ((hZp op h).choose, (hRow op h).choose, (hCol op h).choose) else (∅, ∅, ∅)
  have hsub3 : (F.image sub3).card ≤ N ^ (kp + fL + fR) := by
    have c1 : (F.image fun op => (sub3 op).1).card ≤ N ^ kp :=
      card_image_card_eq_le F _ kp fun op h => by
        dsimp only [sub3]; rw [dif_pos h]; exact (hZp op h).choose_spec.2.1
    have c2 : (F.image fun op => (sub3 op).2.1).card ≤ N ^ fL :=
      card_image_card_eq_le F _ fL fun op h => by
        dsimp only [sub3]; rw [dif_pos h]; exact (hRow op h).choose_spec.2.1
    have c3 : (F.image fun op => (sub3 op).2.2).card ≤ N ^ fR :=
      card_image_card_eq_le F _ fR fun op h => by
        dsimp only [sub3]; rw [dif_pos h]; exact (hCol op h).choose_spec.2.1
    have hsub : F.image sub3 ⊆ (F.image fun op => (sub3 op).1) ×ˢ
        ((F.image fun op => (sub3 op).2.1) ×ˢ (F.image fun op => (sub3 op).2.2)) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨op, h, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_product]
    exact (Nat.mul_le_mul c1 (Nat.mul_le_mul c2 c3)).trans (by simp only [pow_add]; ring_nf; rfl)
  rw [show 3 * (kp + fL + fR) = (kp + fL + fR) + 2 * (kp + fL + fR) by ring, pow_add,
    mul_assoc (N ^ (kp + fL + fR)), mul_assoc (N ^ (kp + fL + fR)),
    mul_assoc (N ^ (kp + fL + fR))]
  refine card_le_mul_of_key F sub3 _ _ hsub3 fun op₀ hop₀ => ?_
  set Zp := (hZp op₀ hop₀).choose; set ZR := (hRow op₀ hop₀).choose
  set ZC := (hCol op₀ hop₀).choose
  have hZp0 := (hZp op₀ hop₀).choose_spec
  have hZR0 := (hRow op₀ hop₀).choose_spec
  have hZC0 := (hCol op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => sub3 op = sub3 op₀
  have hw1 : ∀ op ∈ F₁, ∀ v : {v // v ∈ Zp},
      ∃ p : Fin N × Fin N, p.1 ∈ B₁c \ Zp ∧ p.2 ∈ B₁c \ Zp ∧ op p.1 p.2 = v.1 := fun op h v => by
    rcases Finset.mem_filter.mp h with ⟨hF, hk⟩
    simp only [sub3, dif_pos hF, dif_pos hop₀, Prod.mk.injEq] at hk
    have hsp := (hZp op hF).choose_spec; rw [hk.1] at hsp; exact hsp.2.2 v.1 v.2
  have hw2 : ∀ op ∈ F₁, ∀ y : {y // y ∈ ZR}, ∃ p : Fin N × Fin N,
      ((p.1 ∈ B₁c ∧ p.2 ∈ B₁c) ∨ (p.1 ∈ B₁ ∧ p.2 ∈ A \ ZR)) ∧ op p.1 p.2 = y.1 := fun op h y => by
    rcases Finset.mem_filter.mp h with ⟨hF, hk⟩
    simp only [sub3, dif_pos hF, dif_pos hop₀, Prod.mk.injEq] at hk
    have hsp := (hRow op hF).choose_spec; rw [hk.2.1] at hsp; exact hsp.2.2 y.1 y.2
  have hw3 : ∀ op ∈ F₁, ∀ y : {y // y ∈ ZC},
      ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A \ ZC ∧ op p.2 p.1 = y.1 := fun op h y => by
    rcases Finset.mem_filter.mp h with ⟨hF, hk⟩
    simp only [sub3, dif_pos hF, dif_pos hop₀, Prod.mk.injEq] at hk
    have hsp := (hCol op hF).choose_spec; rw [hk.2.2] at hsp; exact hsp.2.2 y.1 y.2
  let wit3 := fun op =>
    ((fun v : {v // v ∈ Zp} => if h : op ∈ F₁ then (hw1 op h v).choose else (z0, z0)),
     (fun y : {y // y ∈ ZR} => if h : op ∈ F₁ then (hw2 op h y).choose else (z0, z0)),
     (fun y : {y // y ∈ ZC} => if h : op ∈ F₁ then (hw3 op h y).choose else (z0, z0)))
  have hwit3 : (F₁.image wit3).card ≤ N ^ (2 * (kp + fL + fR)) := by
    refine (Finset.card_le_card (t := Finset.univ) fun _ _ => Finset.mem_univ _).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hZp0.2.1, hZR0.2.1, hZC0.2.1]
    exact le_of_eq (by simp only [mul_add, pow_add, pow_mul, sq]; ring)
  rw [mul_assoc (N ^ (2 * (kp + fL + fR))), mul_assoc (N ^ (2 * (kp + fL + fR)))]
  refine card_le_mul_of_key F₁ wit3 _ _ hwit3 fun op₁ _ => ?_
  set F₂ := F₁.filter fun op => wit3 op = wit3 op₁
  have hZp_sub : Zp ⊆ B₁ \ R₁ := hZp0.1.trans (hcf.subs.2.2.1.trans fun u hu =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
      fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)⟩)
  rw [mul_assoc]
  refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ Zp) ×ˢ A) encL (fun _ => PalL) pL _
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1
      p.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1))
      p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun op₂ _ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hZp_sub,
        Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1, hZp0.2.1,
        hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable (s := F₂)]
  set F₃ := F₂.filter fun op => ∀ p ∈ ((B₁ \ R₁) \ Zp) ×ˢ A, encL op p = encL op₂ p
  have hF3F : ∀ op ∈ F₃, op ∈ F := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
  have hB1A_eq : ∀ x ∈ F₃, ∀ y ∈ F₃, ∀ u ∈ B₁ \ R₁, ∀ z ∈ A, x u z = y u z := by
    intro x hx y hy u hu z hz
    have hbase : ∀ w ∈ (B₁ \ R₁) \ Zp, ∀ t ∈ A, x w t = y w t := fun w hw t ht =>
      eq_of_encL (((Finset.mem_filter.mp hx).2 (w, t) (Finset.mem_product.mpr ⟨hw, ht⟩)).trans
        ((Finset.mem_filter.mp hy).2 (w, t) (Finset.mem_product.mpr ⟨hw, ht⟩)).symm)
    by_cases huZ : u ∈ Zp
    · have hx1 : x ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hy1 : y ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have hwx := (hw1 x hx1 ⟨u, huZ⟩).choose_spec; have hwy := (hw1 y hy1 ⟨u, huZ⟩).choose_spec
      have hpeq : (hw1 y hy1 ⟨u, huZ⟩).choose = (hw1 x hx1 ⟨u, huZ⟩).choose := by
        have hwxy := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.symm
        simp only [wit3, Prod.mk.injEq] at hwxy
        have := congr_fun hwxy.1 ⟨u, huZ⟩; simp only [dif_pos hx1, dif_pos hy1] at this
        exact this.symm
      rw [hpeq] at hwy
      set wp := (hw1 x hx1 ⟨u, huZ⟩).choose
      have hsub' : B₁c \ Zp ⊆ (B₁ \ R₁) \ Zp := fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1,
          fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 (Finset.mem_union_left _ h)⟩,
          (Finset.mem_sdiff.mp hw).2⟩
      obtain ⟨hB1B0, _, hB1B1, _, _⟩ := hcf.agree x (hF3F x hx) y (hF3F y hy)
      have hu1B : wp.1 ∈ B₁ := Finset.sdiff_subset (Finset.sdiff_subset hwx.1)
      have hstep : x wp.1 (y wp.2 z) = y wp.1 (y wp.2 z) := by
        by_cases htA : y wp.2 z ∈ A; · exact hbase wp.1 (hsub' hwx.1) _ htA
        · by_cases htB : y wp.2 z ∈ B₀; · exact hB1B0 wp.1 hu1B _ htB
          · exact hB1B1 wp.1 hu1B _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htA, htB⟩)
      calc x u z = x (x wp.1 wp.2) z := by rw [hwx.2.2]
        _ = x wp.1 (x wp.2 z) := (hcf.mem x (hF3F x hx)).1 _ _ _
        _ = x wp.1 (y wp.2 z) := by rw [hbase wp.2 (hsub' hwx.2.1) z hz]
        _ = y wp.1 (y wp.2 z) := hstep
        _ = y (y wp.1 wp.2) z := ((hcf.mem y (hF3F y hy)).1 _ _ _).symm
        _ = y u z := by rw [hwy.2.2]
    · exact hbase u (Finset.mem_sdiff.mpr ⟨hu, huZ⟩) z hz
  -- Common `ZR`/`ZC` recovery once `A × B₀`, `B₀ × A`, and non-omitted `A × A` agree!
  have hAA_rec : ∀ x ∈ F₃, ∀ y ∈ F₃,
      (∀ u ∈ A, ∀ b ∈ B₀, x u b = y u b) → (∀ b ∈ B₀, ∀ u ∈ A, x b u = y b u) →
      (∀ u ∈ A, ∀ v ∈ A \ ZC, u ∉ ZR → x u v = y u v) →
      (∀ u ∈ A, ∀ v ∈ A, x u v = y u v) := by
    intro x hx y hy hAB0 hBA0 hkeptAA
    have hxF := hF3F x hx; have hyF := hF3F y hy
    have hx1 : x ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hy1 : y ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    have hax := (hcf.mem x hxF).1; have hay := (hcf.mem y hyF).1
    have hBx := (hcf.mem x hxF).2.2.1; have hBy := (hcf.mem y hyF).2.2.1
    obtain ⟨hB1B0, hB0B1, hB1B1, hAB1_nc, _⟩ := hcf.agree x hxF y hyF
    have hwxy := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.symm
    simp only [wit3, Prod.mk.injEq] at hwxy
    -- Step 1: recover `ZR ×ˢ (A \ ZC)` using `hw2` (`p.2 ∈ A \ ZR, v ∈ A \ ZC`).
    have hnotZC : ∀ u ∈ A, ∀ v ∈ A \ ZC, x u v = y u v := fun u hu v hv => by
      by_cases huR : u ∈ ZR
      · have hwx := (hw2 x hx1 ⟨u, huR⟩).choose_spec; have hwy := (hw2 y hy1 ⟨u, huR⟩).choose_spec
        have hpe : (hw2 y hy1 ⟨u, huR⟩).choose = (hw2 x hx1 ⟨u, huR⟩).choose := by
          have := congr_fun hwxy.2.1 ⟨u, huR⟩; simp only [dif_pos hx1, dif_pos hy1] at this
          exact this.symm
        rw [hpe] at hwy
        set wp := (hw2 x hx1 ⟨u, huR⟩).choose
        rcases hwx.1 with ⟨hb1, hb2⟩ | ⟨hb1, ha2⟩
        · have h2B : wp.2 ∈ B₁ \ R₁ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb2).1,
            fun h => (Finset.mem_sdiff.mp hb2).2 (Finset.mem_union_left _ h)⟩
          have h1B : wp.1 ∈ B₁ \ R₁ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb1).1,
            fun h => (Finset.mem_sdiff.mp hb1).2 (Finset.mem_union_left _ h)⟩
          have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
          have e2 : x wp.2 v = y wp.2 v := hB1A_eq x hx y hy wp.2 h2B v hvA
          have e1 : x wp.1 (y wp.2 v) = y wp.1 (y wp.2 v) := by
            by_cases tA : y wp.2 v ∈ A; · exact hB1A_eq x hx y hy wp.1 h1B _ tA
            · by_cases tB : y wp.2 v ∈ B₀; · exact hB1B0 wp.1 (Finset.mem_sdiff.mp h1B).1 _ tB
              · exact hB1B1 wp.1 (Finset.mem_sdiff.mp h1B).1 _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr tA, tB⟩)
          calc x u v = x (x wp.1 wp.2) v := by rw [hwx.2]
            _ = x wp.1 (x wp.2 v) := hax _ _ _
            _ = y wp.1 (y wp.2 v) := by rw [e2, e1]
            _ = y (y wp.1 wp.2) v := (hay _ _ _).symm
            _ = y u v := by rw [hwy.2]
        · rcases Finset.mem_sdiff.mp ha2 with ⟨h2A, h2nR⟩
          have e2 : x wp.2 v = y wp.2 v := hkeptAA wp.2 h2A v hv h2nR
          have h2vB : y wp.2 v ∈ B₀ := hBy ▸ Finset.mem_image.mpr
            ⟨(wp.2, v), Finset.mem_product.mpr ⟨h2A, (Finset.mem_sdiff.mp hv).1⟩, rfl⟩
          calc x u v = x (x wp.1 wp.2) v := by rw [hwx.2]
            _ = x wp.1 (x wp.2 v) := hax _ _ _
            _ = y wp.1 (y wp.2 v) := by rw [e2, hB1B0 wp.1 hb1 _ h2vB]
            _ = y (y wp.1 wp.2) v := (hay _ _ _).symm
            _ = y u v := by rw [hwy.2]
      · exact hkeptAA u hu v hv huR
    -- Step 2: recover `A ×ˢ ZC` using `hw3` (`p.2 ∈ A \ ZC` => `(u, p.2)` known by `hnotZC`!)
    intro u hu v hv
    by_cases hvC : v ∈ ZC
    · have hwx := (hw3 x hx1 ⟨v, hvC⟩).choose_spec; have hwy := (hw3 y hy1 ⟨v, hvC⟩).choose_spec
      have hpe : (hw3 y hy1 ⟨v, hvC⟩).choose = (hw3 x hx1 ⟨v, hvC⟩).choose := by
        have := congr_fun hwxy.2.2 ⟨v, hvC⟩; simp only [dif_pos hx1, dif_pos hy1] at this
        exact this.symm
      rw [hpe] at hwy
      set wp := (hw3 x hx1 ⟨v, hvC⟩).choose
      have e2 : x u wp.2 = y u wp.2 := hnotZC u hu wp.2 hwx.2.1
      have hu2B : y u wp.2 ∈ B₀ := hBy ▸ Finset.mem_image.mpr
        ⟨(u, wp.2), Finset.mem_product.mpr ⟨hu, (Finset.mem_sdiff.mp hwx.2.1).1⟩, rfl⟩
      calc x u v = x u (x wp.2 wp.1) := by rw [hwx.2.2]
        _ = x (x u wp.2) wp.1 := (hax _ _ _).symm
        _ = y (y u wp.2) wp.1 := by rw [e2, hB0B1 _ hu2B wp.1 hwx.1]
        _ = y u (y wp.2 wp.1) := hay _ _ _
        _ = y u v := by rw [hwy.2.2]
    · exact hnotZC u hu v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
  by_cases hd0 : P.d = 0
  · -- `P.d = 0`: `bd = 0`, ZERO `frameBdr` needed! Directly record `(A \ ZR) ×ˢ (A \ ZC)`!
    have hbd0 : bd = 0 := if_pos hd0
    let IntK := (A \ ZR) ×ˢ (A \ ZC)
    have hAc : A.card = a := hcf.cards.2.2.2.2.2.2.2.2
    have hZR_le : fL ≤ a := by rw [← hZR0.2.1, ← hAc]; exact Finset.card_le_card hZR0.1
    have hZC_le : fR ≤ a := by rw [← hZC0.2.1, ← hAc]; exact Finset.card_le_card hZC0.1
    have hIntK_c : IntK.card = a ^ 2 - omitA := by
      rw [Finset.card_product, Finset.card_sdiff_of_subset hZR0.1,
        Finset.card_sdiff_of_subset hZC0.1, hAc, hZR0.2.1, hZC0.2.1]
      simp only [omitA, hbd0, Nat.sub_zero]
      have h1 : (a - fL) * (a - fR) + (fL * (a - fR) + a * fR) = a ^ 2 := by
        zify [hZR_le, hZC_le]; ring
      omega
    have hkept_eq : kept = a ^ 2 - omitA := by
      rw [← hIntK_c, Finset.card_product, Finset.card_sdiff_of_subset hZR0.1,
        Finset.card_sdiff_of_subset hZC0.1, hAc, hZR0.2.1, hZC0.2.1]
      simp only [kept, hbd0, Nat.sub_zero]
    rw [hd0, Nat.sub_zero, hkept_eq, Nat.sub_self, pow_zero, mul_one]
    refine (card_le_prod_of_palette F₃ IntK (fun op p => op p.1 p.2) (fun _ => B₀) (fun _ => P.m₁)
      (fun x hx y hy hag => ?_)
      (fun op hop p hp => (hcf.mem op (hF3F op hop)).2.2.1 ▸ Finset.mem_image.mpr
        ⟨p, Finset.mem_product.mpr ⟨Finset.sdiff_subset (Finset.mem_product.mp hp).1,
          Finset.sdiff_subset (Finset.mem_product.mp hp).2⟩, rfl⟩)
      (fun _ _ => hcf.cards.1.le)).trans (by rw [Finset.prod_const, hIntK_c])
    have hxF := hF3F x hx; have hyF := hF3F y hy
    have hdx := htf.d0_act hd0 x hxF; have hdy := htf.d0_act hd0 y hyF
    have hAB0 : ∀ u ∈ A, ∀ b ∈ B₀, x u b = y u b := fun u hu b hb =>
      (hdx.1 u hu b hb).trans (hdy.1 u hu b hb).symm
    have hBA0 : ∀ b ∈ B₀, ∀ u ∈ A, x b u = y b u := fun b hb u hu =>
      (hdx.2.1 b hb u hu).trans (hdy.2.1 b hb u hu).symm
    have hAA := hAA_rec x hx y hy hAB0 hBA0 fun u hu v hv huR =>
      hag (u, v) (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huR⟩, hv⟩)
    have hfr0 := (hcf.mem x hxF).2.2.2.2.2.2.2.2.2
    have hBdrA : frameBdr A fr ⊆ A ×ˢ A := Finset.union_subset
      (Finset.product_subset_product_left (Finset.union_subset hfr0.1 fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr0.2.2.2.2.2.1 i).2.1))
      (Finset.product_subset_product_right (Finset.union_subset
        (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr0.2.2.2.2.1 i).1)
        hfr0.2.2.1))
    exact hcf.uniq x hxF y hyF (hB1A_eq x hx y hy)
      (fun p hp => hAA p.1 (Finset.mem_product.mp (hBdrA hp)).1
        p.2 (Finset.mem_product.mp (hBdrA hp)).2) hAA
  · -- `P.d ≥ 1`: `bd = 2 * P.d + 1`, exact Stage-2 border + `(m₁ - d)` cell restriction!
    have hbd1 : bd = 2 * P.d + 1 := if_neg hd0
    let Bdr := frameBdr A fr
    let IntK := ((A \ frameBdrR fr) \ ZR) ×ˢ ((A \ frameBdrC fr) \ ZC)
    let OmitS := ((ZR \ frameBdrR fr) ×ˢ ((A \ frameBdrC fr) \ ZC)) ∪
      ((A \ frameBdrR fr) ×ˢ (ZC \ frameBdrC fr))
    have hfr0 := (hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
    have hbR : (frameBdrR fr).card ≤ bd := hbd1 ▸ card_frameBdrR_le hfr0
    have hbC : (frameBdrC fr).card ≤ bd := hbd1 ▸ card_frameBdrC_le hfr0
    have hAc : A.card = a := hcf.cards.2.2.2.2.2.2.2.2
    have hZRc : ZR.card = fL := hZR0.2.1
    have hZCc : ZC.card = fR := hZC0.2.1
    have hkept_ge : kept ≤ IntK.card := by
      rw [Finset.card_product]
      have r1 : a - bd - fL ≤ ((A \ frameBdrR fr) \ ZR).card := by
        have := Finset.le_card_sdiff ZR (A \ frameBdrR fr)
        have := Finset.le_card_sdiff (frameBdrR fr) A; omega
      have r2 : a - bd - fR ≤ ((A \ frameBdrC fr) \ ZC).card := by
        have := Finset.le_card_sdiff ZC (A \ frameBdrC fr)
        have := Finset.le_card_sdiff (frameBdrC fr) A; omega
      exact Nat.mul_le_mul r1 r2
    have homit_ge : omitA ≤ OmitS.card := by
      have hdisj : Disjoint ((ZR \ frameBdrR fr) ×ˢ ((A \ frameBdrC fr) \ ZC))
          ((A \ frameBdrR fr) ×ˢ (ZC \ frameBdrC fr)) :=
        Finset.disjoint_left.mpr fun p h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp h1).2).2
            (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).1
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
      have s1 := Finset.le_card_sdiff (frameBdrR fr) ZR
      have s2 := Finset.le_card_sdiff ZC (A \ frameBdrC fr)
      have s3 := Finset.le_card_sdiff (frameBdrC fr) A
      have s4 := Finset.le_card_sdiff (frameBdrR fr) A
      have s5 := Finset.le_card_sdiff (frameBdrC fr) ZC
      exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
        (Nat.mul_le_mul (by omega) (by omega))
    have hBdr_sub : Bdr ⊆ A ×ˢ A := by
      have hR : frameBdrR fr ⊆ A := Finset.union_subset hfr0.1 fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr0.2.2.2.2.2.1 i).2.1
      have hC : frameBdrC fr ⊆ A := Finset.union_subset
        (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr0.2.2.2.2.1 i).1)
        hfr0.2.2.1
      exact Finset.union_subset (Finset.product_subset_product_left hR)
        (Finset.product_subset_product_right hC)
    have hsum3 : Bdr.card + IntK.card + OmitS.card = a ^ 2 := by
      have hd1 : Disjoint Bdr IntK := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).1).1).2
            (Finset.mem_product.mp h).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).1).2
            (Finset.mem_product.mp h).2
      have hd2 : Disjoint (Bdr ∪ IntK) OmitS := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_union.mp h1 with hb | hi
        · rcases Finset.mem_union.mp hb with hb | hb <;>
            rcases Finset.mem_union.mp h2 with ho | ho
          · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).1).2 (Finset.mem_product.mp hb).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).1).2 (Finset.mem_product.mp hb).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).2).1).2
              (Finset.mem_product.mp hb).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).2).2 (Finset.mem_product.mp hb).2
        · rcases Finset.mem_union.mp h2 with ho | ho
          · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hi).1).2
              (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).1).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hi).2).2
              (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).2).1
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      have heq : Bdr ∪ IntK ∪ OmitS = A ×ˢ A := by
        refine Finset.Subset.antisymm (Finset.union_subset (Finset.union_subset hBdr_sub
          (fun p hp => Finset.mem_product.mpr
            ⟨Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1),
             Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).2)⟩))
          (fun p hp => by
            rcases Finset.mem_union.mp hp with h | h
            · exact Finset.mem_product.mpr
                ⟨hZR0.1 (Finset.sdiff_subset (Finset.mem_product.mp h).1),
                Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp h).2)⟩
            · exact Finset.mem_product.mpr ⟨Finset.sdiff_subset (Finset.mem_product.mp h).1,
                hZC0.1 (Finset.sdiff_subset (Finset.mem_product.mp h).2)⟩)) fun p hp => ?_
        rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
        by_cases hr : p.1 ∈ frameBdrR fr
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hr, hv⟩)))
        by_cases hc : p.2 ∈ frameBdrC fr
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu, hc⟩)))
        by_cases hC : p.2 ∈ ZC
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hu, hr⟩, Finset.mem_sdiff.mpr ⟨hC, hc⟩⟩))
        by_cases hR : p.1 ∈ ZR
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hR, hr⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hc⟩, hC⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, hr⟩, hR⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hc⟩, hC⟩⟩))
      rw [heq, Finset.card_product, hAc, sq]
    refine (card_le_pow_mul_of_restrict F₃ Bdr (fun op p => op p.1 p.2) (fun _ => B₀) P.m₁
      ((P.m₁ - P.d) ^ IntK.card)
      (fun op hop p hp =>
        (hcf.mem op (hF3F op hop)).2.2.1 ▸ Finset.mem_image.mpr ⟨p, hBdr_sub hp, rfl⟩)
      (fun _ _ => hcf.cards.1.le) fun op₃ hop₃ => ?_).trans ?_
    · rw [Finset.filter_congr_decidable (s := F₃)]
      set F₄ := F₃.filter fun op => ∀ p ∈ Bdr, op p.1 p.2 = op₃ p.1 p.2
      have hs3 := hcf.mem op₃ (hF3F op₃ hop₃)
      have hinj4 : ∀ x ∈ F₄, ∀ y ∈ F₄, (∀ p ∈ IntK, x p.1 p.2 = y p.1 p.2) → x = y := by
        intro x hx y hy hag
        rcases Finset.mem_filter.mp hx with ⟨hx3, hxb⟩
        rcases Finset.mem_filter.mp hy with ⟨hy3, hyb⟩
        have hbdr : ∀ p ∈ Bdr, x p.1 p.2 = y p.1 p.2 := fun p hp =>
          (hxb p hp).trans (hyb p hp).symm
        have hsx := hcf.mem x (hF3F x hx3); have hsy := hcf.mem y (hF3F y hy3)
        obtain ⟨hAB0, hBA0, _⟩ := ab0_eq_and_cell hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
          hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2
          (hcf.agree x (hF3F x hx3) y (hF3F y hy3)).2.2.2.2 hbdr
        exact hcf.uniq x (hF3F x hx3) y (hF3F y hy3) (hB1A_eq x hx3 y hy3) hbdr
          (hAA_rec x hx3 y hy3 hAB0 hBA0 fun u hu v hv huR => by
            have hvA := (Finset.mem_sdiff.mp hv).1; have hvnC := (Finset.mem_sdiff.mp hv).2
            by_cases hr : u ∈ frameBdrR fr
            · exact hbdr (u, v) (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hr, hvA⟩))
            by_cases hc : v ∈ frameBdrC fr
            · exact hbdr (u, v) (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu, hc⟩))
            exact hag (u, v) (Finset.mem_product.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, hr⟩, huR⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA, hc⟩, hvnC⟩⟩))
      have hcell_c := (ab0_eq_and_cell hs3.1 hs3.1 hs3.2.2.1 hs3.2.2.1 hs3.2.2.2.2.2.2.2.2.2
        hs3.2.2.2.2.2.2.2.2.2 (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2
      have hpA_of : ∀ p ∈ IntK, p.1 ∈ A ∧ p.2 ∈ A := fun p hp =>
        ⟨Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1),
         Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).2)⟩
      refine (card_le_prod_of_palette F₄ IntK (fun op p => op p.1 p.2)
        (fun p => B₀.filter fun b =>
          (∀ s ∈ fr.1, op₃ s b = op₃ (op₃ s p.1) p.2) ∧
          (∀ s ∈ fr.2.1, op₃ b s = op₃ p.1 (op₃ p.2 s)))
        (fun _ => P.m₁ - P.d) hinj4 (fun op hop p hp => ?_)
        (fun p hp => hcf.cards.1 ▸ hcell_c p.1 (hpA_of p hp).1 p.2 (hpA_of p hp).2)).trans
        (by rw [Finset.prod_const])
      rcases Finset.mem_filter.mp hop with ⟨hop3, hopb⟩
      have hso := hcf.mem op (hF3F op hop3)
      exact (ab0_eq_and_cell hso.1 hs3.1 hso.2.2.1 hs3.2.2.1
        hso.2.2.2.2.2.2.2.2.2 hs3.2.2.2.2.2.2.2.2.2
        (hcf.agree op (hF3F op hop3) op₃ (hF3F op₃ hop₃)).2.2.2.2 hopb).2.2.1
        p.1 (hpA_of p hp).1 p.2 (hpA_of p hp).2
    · rw [mul_comm (P.m₁ ^ Bdr.card)]
      have hBdr_le : Bdr.card ≤ a ^ 2 - omitA - IntK.card := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkept_ge
      calc (P.m₁ - P.d) ^ IntK.card * P.m₁ ^ Bdr.card
          ≤ (P.m₁ - P.d) ^ (kept + t) * P.m₁ ^ (a ^ 2 - omitA - (kept + t)) := by
            rw [← ht]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 hBdr_le)
        _ ≤ (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept) := by
            rw [pow_add, mul_assoc,
              show a ^ 2 - omitA - kept = t + (a ^ 2 - omitA - (kept + t)) by omega, pow_add]
            exact Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) t))

/-- Arithmetic helper for the large-`(fL, fR)` subcase of `card_peak_smallq_gd_le`. -/
private lemma smallq_gd_large_f_le {N a bd fL fR : ℕ} {P : SmallParams} {SavG : ℝ}
    (hN100k : (100000 : ℝ) ≤ (N : ℝ)) (hL1 : 100000 ≤ Real.log (N : ℝ))
    (ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ)) (ha_le : (a : ℝ) ≤ (N : ℝ))
    (hmq_6 : (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / 1000000) (hd_lt : P.d < P.m₁)
    (hg_le : P.g ≤ 2 * P.q + 2 * a)
    (hbd_sm : (bd : ℝ) ≤ (N : ℝ) / 1000)
    (hlogm_ge : 95 / 100 * Real.log (N : ℝ) ≤ Real.log (P.m₁ : ℝ))
    (hfg : ¬ ((fL : ℝ) ≤ (N : ℝ) / 20 ∧ (fR : ℝ) ≤ (N : ℝ) / 20))
    (hSav_lb : (((fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd) : ℕ) : ℝ) *
      Real.log (P.m₁ : ℝ) ≤ SavG) :
    let L := Real.log (N : ℝ)
    let kept := (a - bd - fL) * (a - bd - fR)
    1 / 1000 * (P.g : ℝ) * (N : ℝ) * L +
      (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) -
      SavG - (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) ≤
      -((1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * (N : ℝ) * L) + 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
  intro L kept
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN100k]
  have hLpos : 0 < L := by linarith only [hL1]
  have hNL_nn : 0 ≤ (N : ℝ) * L := mul_nonneg hNpos.le hLpos.le
  have ho : 35 / 1000 * (N : ℝ) ^ 2 ≤
      (((fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd) : ℕ) : ℝ) := by
    by_cases hfR_sm : (fR : ℝ) ≤ (N : ℝ) / 20
    · have hfL_lg : (N : ℝ) / 20 < (fL : ℝ) := by
        by_contra h; push Not at h; exact hfg ⟨h, hfR_sm⟩
      have r1 : 4 / 100 * (N : ℝ) ≤ ((fL - bd : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by
          exact_mod_cast (show (bd : ℝ) ≤ (fL : ℝ) by linarith only [hbd_sm, hfL_lg, hNpos]))]
        linarith only [hbd_sm, hfL_lg]
      have r2 : 9 / 10 * (N : ℝ) ≤ ((a - bd - fR : ℕ) : ℝ) := by
        have e1 : bd ≤ a := by
          exact_mod_cast (show (bd : ℝ) ≤ (a : ℝ) by linarith only [hbd_sm, ha_ge, hNpos])
        have e2 : fR ≤ a - bd := by
          exact_mod_cast (show (fR : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
            rw [Nat.cast_sub e1]; linarith only [hfR_sm, hbd_sm, ha_ge, hNpos])
        rw [Nat.cast_sub e2, Nat.cast_sub e1]; linarith only [hfR_sm, hbd_sm, ha_ge]
      push_cast
      linarith only [mul_le_mul r1 r2 (by positivity) (Nat.cast_nonneg _), sq_nonneg (N : ℝ),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (a - bd)) (Nat.cast_nonneg (α := ℝ) (fR - bd))]
    · push Not at hfR_sm
      have r1 : 9 / 10 * (N : ℝ) ≤ ((a - bd : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by
          exact_mod_cast (show (bd : ℝ) ≤ (a : ℝ) by linarith only [hbd_sm, ha_ge, hNpos]))]
        linarith only [hbd_sm, ha_ge]
      have r2 : 4 / 100 * (N : ℝ) ≤ ((fR - bd : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by
          exact_mod_cast (show (bd : ℝ) ≤ (fR : ℝ) by linarith only [hbd_sm, hfR_sm, hNpos]))]
        linarith only [hbd_sm, hfR_sm]
      push_cast
      linarith only [mul_le_mul r1 r2 (by positivity) (Nat.cast_nonneg _), sq_nonneg (N : ℝ),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (fL - bd))
          (Nat.cast_nonneg (α := ℝ) (a - bd - fR))]
  have hSav2 : 33 / 1000 * ((N : ℝ) ^ 2 * L) ≤ SavG := by
    have m := mul_le_mul ho hlogm_ge (by linarith only [hLpos]) (Nat.cast_nonneg _)
    linarith only [m, hSav_lb, mul_nonneg (sq_nonneg (N : ℝ)) hLpos.le,
      show 35 / 1000 * (N : ℝ) ^ 2 * (95 / 100 * L) = 133 / 4000 * ((N : ℝ) ^ 2 * L) by ring]
  have hg_2N : (P.g : ℝ) ≤ 21 / 10 * (N : ℝ) := by
    have hr : (P.g : ℝ) ≤ 2 * (P.q : ℝ) + 2 * (a : ℝ) := by exact_mod_cast hg_le
    linarith only [hr, ha_le, hmq_6, Nat.cast_nonneg (α := ℝ) P.m₁, hNpos]
  have hd_6 : (P.d : ℝ) ≤ (N : ℝ) / 1000000 := (Nat.cast_le.mpr hd_lt.le).trans
    (by linarith only [hmq_6, Nat.cast_nonneg (α := ℝ) P.q])
  have hd_cost : (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) ≤
      1 / 1000 * ((N : ℝ) ^ 2 * L) := by
    split_ifs
    · linarith only [mul_le_mul_of_nonneg_right
        (show (2000 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith only [hN100k]) hLpos.le]
    · have m1 := mul_le_mul_of_nonneg_right hd_6 hNpos.le
      have m2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith only [hL1])
        (sq_nonneg (N : ℝ))
      linarith only [m1, m2, sq_nonneg (N : ℝ),
        show (N : ℝ) / 1000000 * (N : ℝ) = 1 / 1000000 * (N : ℝ) ^ 2 by ring]
  have mg := mul_le_mul_of_nonneg_right hg_2N hNL_nn
  have md := mul_le_mul_of_nonneg_right hd_6 hNL_nn
  have hqnn : 0 ≤ (P.q : ℝ) * (N : ℝ) := mul_nonneg (Nat.cast_nonneg _) hNpos.le
  have hkd_nn : 0 ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hn2l : 0 ≤ (N : ℝ) ^ 2 * L := mul_nonneg (sq_nonneg _) hLpos.le
  linarith only [hSav2, hd_cost, mg, md, hqnn, hkd_nn, hn2l,
    show (P.g : ℝ) * ((N : ℝ) * L) = (P.g : ℝ) * (N : ℝ) * L by ring,
    show (P.d : ℝ) * ((N : ℝ) * L) = (P.d : ℝ) * (N : ℝ) * L by ring,
    show 21 / 10 * (N : ℝ) * ((N : ℝ) * L) = 21 / 10 * ((N : ℝ) ^ 2 * L) by ring,
    show (N : ℝ) / 1000000 * ((N : ℝ) * L) = 1 / 1000000 * ((N : ℝ) ^ 2 * L) by ring]

/-- Unified tight `(g, d)` bound for peak tuples `m₁ ∈ [9/20 N/L, 11/20 N/L]` with
`1 ≤ P.q ≤ 120 * L`: bounds `log S.card ≤ log (F0 N) + 1.12 q N - (g / 80 + d) N L`,
simultaneously yielding:
* `S.card ≤ exp(-(1/100) * N * L) * F0 N` on all peak small-`q` base tuples (`1 ≤ q ≤ 120 * L`);
* `S.card ≤ exp(-2 * N * L) * F0 N` on all peak base tuples with `2 * L < q ≤ 120 * L`;
* `S.card ≤ exp(-5 * N * L) * F0 N` on ALL peak tuples with `1 ≤ q ≤ 2 * L ∧ (600 ≤ g ∨ 10 ≤ d)`! -/
private lemma card_peak_smallq_gd_le {N : ℕ}
    (hL : 100000 * (Mth : ℝ) ≤ Real.log (N : ℝ))
    (hNL4 : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (P : SmallParams) (hm_sm : Dε * (P.m₁ + P.q) ≤ N)
    (hm_lo : 9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ))
    (hm_hi : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ))
    (hq1 : 1 ≤ P.q) (hq_120 : (P.q : ℝ) ≤ 120 * Real.log (N : ℝ))
    (hg1_or_d1 : 1 ≤ P.g ∨ 1 ≤ P.d)
    (S : Finset (Fin N → Fin N → Fin N))
    (hS : ∀ op ∈ S, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
      paramsOf op (maxIndepSet op) = P) :
    let L := Real.log (N : ℝ)
    (S.card : ℝ) ≤ Real.exp (112 / 100 * (P.q : ℝ) * (N : ℝ) -
      (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * (N : ℝ) * L) * (F0 N : ℝ) := by
  classical
  intro L
  by_cases hne : S.card = 0
  · rw [hne, Nat.cast_zero]; positivity
  obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨_, hi_w, hp_w⟩ := hS op_w hop_w
  have hM1 : (1 : ℝ) ≤ (Mth : ℝ) := Nat.one_le_cast.mpr Mth_pos
  have hL1 : 100000 ≤ L := by nlinarith only [hL, hM1]
  have hLpos : 0 < L := by linarith only [hL1]
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos hLpos 4) hNL4
  have h10kL2 : 10000 * L ^ 2 ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    linarith only [mul_le_mul_of_nonneg_right t1 (sq_nonneg L), hNL4,
      show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hN100k : (100000 : ℝ) ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hN2 : 2 ≤ N := Nat.cast_le.mp (show (2 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hDpos : (0 : ℝ) < (Dε : ℝ) := Nat.cast_pos.mpr Dε_pos'
  have hD6 : (1000000 : ℝ) ≤ (Dε : ℝ) := million_le_Dε
  have hmq_6 : (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / 1000000 :=
    (show (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ) by
      rw [le_div_iff₀ hDpos]
      exact_mod_cast (by linarith only [hm_sm] : (P.m₁ + P.q) * Dε ≤ N)).trans
    (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
  have hm1 : 1 ≤ P.m₁ := by
    exact_mod_cast (show (1 : ℝ) ≤ (P.m₁ : ℝ) from
      le_trans (by rw [le_div_iff₀ hLpos]; nlinarith only [h10kL2, hL1]) hm_lo)
  have hm1_N : P.m₁ < N := by
    exact_mod_cast (show (P.m₁ : ℝ) < (N : ℝ) by
      linarith only [hmq_6, Nat.cast_nonneg (α := ℝ) P.q, hNpos])
  set a := N - P.m₁ - P.q
  have ha_eq : (a : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ) := by
    have hle : P.m₁ + P.q ≤ N := by
            exact_mod_cast (show (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) by
              linarith only [hmq_6, hNpos])
    rw [show a = N - (P.m₁ + P.q) by omega, Nat.cast_sub hle]; push_cast; ring
  have ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ) := by linarith only [ha_eq, hmq_6, hNpos]
  have ha_le : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  have hvalid : P.r₁ ≤ P.q ∧ P.c₁ ≤ P.q ∧ P.r₂p ≤ P.q - P.r₁ ∧
      P.wL + P.w₂ ≤ a ∧ P.wR ≤ a ∧ P.d < P.m₁ := by
    set Aw := maxIndepSet op_w
    have hAw : Aw.card = a := by
      have := card_partition_smallM hi_w
      have e1 := congr_arg SmallParams.m₁ hp_w; have e2 := congr_arg SmallParams.q hp_w
      dsimp [paramsOf] at e1 e2; omega
    have hr1 : P.r₁ ≤ P.q := by
      rw [← hp_w]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hc1 : P.c₁ ≤ P.q := by
      rw [← hp_w]; dsimp [paramsOf, setC1, setR1]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [remB1_flipOp])
    have hr2 : P.r₂p ≤ P.q - P.r₁ := by
      rw [← hp_w]; dsimp [paramsOf, setR2p, setB1c]
      refine (Finset.card_le_card ((Finset.filter_subset _ _).trans fun u hu =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
          fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)⟩)).trans ?_
      exact le_of_eq (Finset.card_sdiff_of_subset (Finset.filter_subset _ _))
    have hwl : P.wL + P.w₂ ≤ a := by
      rw [← hAw, ← hp_w]; dsimp [paramsOf]
      have hd : Disjoint (setWL op_w Aw) (setW2 op_w Aw) := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.filter_subset _ _ h2)).2 h1
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
    have hwr : P.wR ≤ a := by
      rw [← hAw, ← hp_w]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hd_lt : P.d < P.m₁ := by
      have hneA : Aw.Nonempty := Finset.card_pos.mp (by
        rw [hAw]; exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN100k]))
      have hd0 := dParam_lt_coreB0 (op := op_w) hneA
      have e1 : dParam op_w Aw = P.d := congr_arg SmallParams.d hp_w
      have e2 : (coreB0 op_w Aw).card = P.m₁ := congr_arg SmallParams.m₁ hp_w
      omega
    exact ⟨hr1, hc1, hr2, hwl, hwr, hd_lt⟩
  rcases hvalid with ⟨hr1_q, hc1_q, hr2_qr, hwl_a, hwr_a, hd_lt⟩
  have hlogm_ge : 95 / 100 * L ≤ Real.log (P.m₁ : ℝ) := by
    have h1 : (N : ℝ) / (3 * L) ≤ (P.m₁ : ℝ) := le_trans
      (by rw [div_le_div_iff₀ (by positivity) hLpos]; nlinarith only [hNpos, hLpos]) hm_lo
    refine le_trans ?_ (Real.log_le_log (by positivity) h1)
    rw [Real.log_div hNpos.ne' (by positivity),
      show 3 * L = (3 / 2) * (2 * L) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h2 : Real.log (2 * L) < 1 / 40000 * L := (div_lt_iff₀ hLpos).mp hrat
    have h3 : Real.log (3 / 2 : ℝ) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hdef : Real.log (N : ℝ) = L := rfl
    linarith only [hdef, h2, h3, hL1]
  set kp := (P.r₂p + 4) / 5
  set fL := max ((P.wL + 2) / 3) P.w₂
  set fR := (P.wR + 2) / 3
  set bd := if P.d = 0 then 0 else 2 * P.d + 1
  set kept := (a - bd - fL) * (a - bd - fR)
  set omitA := (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
  set pL := P.m₁ + P.r₁ + P.wL + 1
  have hnat : S.card ≤ commonMulTight N P * (N ^ (3 * (kp + fL + fR)) *
      pL ^ ((P.q - P.r₁ - kp) * a) * (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept)) :=
    card_le_commonMulTight_mul hN1 P S (fun op hop => by
      obtain ⟨ha, hi, hp⟩ := hS op hop
      have := card_partition_smallM hi
      have e1 : (coreB0 op (maxIndepSet op)).card = P.m₁ := congr_arg SmallParams.m₁ hp
      have e2 : (remB1 op (maxIndepSet op)).card = P.q := congr_arg SmallParams.q hp
      have ha1 : 1 ≤ a := by
        exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN100k])
      exact ⟨ha, hi, Finset.card_pos.mp (by omega), hp⟩) _
    fun F _ _ _ _ _ _ _ _ _ _ _ _ _ _ htf => fiber_base_tight_le hN1 hm1 htf
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hF0p : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos hN2)
  rw [← Real.log_le_log_iff hSpos (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hF0p.ne', Real.log_exp]
  refine (Real.log_le_log hSpos (Nat.cast_le.mpr hnat)).trans ?_
  have hcm_p : (0 : ℝ) < (commonMulTight N P : ℝ) :=
    Nat.cast_pos.mpr (commonMulTight_pos hm1 hm1_N.le)
  have hsub_p : (0 : ℝ) < ((P.m₁ - P.d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
  have hkp_qr : kp ≤ P.q - P.r₁ := by omega
  have hok_a2 : omitA + kept ≤ a ^ 2 := by
    have hfL_a : fL ≤ a := by omega
    have hfR_a : fR ≤ a := by omega
    by_cases hbd_a : bd ≤ a
    · have s1 : (fL - bd + (a - bd - fL)) * (a - bd - fR) ≤ (a - bd) * (a - bd - fR) :=
        Nat.mul_le_mul_right _ (by omega)
      have s2 : (a - bd) * (a - bd - fR) + (a - bd) * (fR - bd) ≤ (a - bd) * (a - bd) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have s3 : (a - bd) * (a - bd) ≤ a ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      dsimp only [omitA, kept]; linarith only [s1, s2, s3]
    · have : a - bd = 0 := by omega
      simp [omitA, kept, this]
  -- Relate `log (RHS)` to `log BaseT + 3(kp+fL+fR) L - Sav_tight`!
  have hlog_step : Real.log (((commonMulTight N P * (N ^ (3 * (kp + fL + fR)) *
      pL ^ ((P.q - P.r₁ - kp) * a) * (P.m₁ - P.d) ^ kept *
      P.m₁ ^ (a ^ 2 - omitA - kept)) : ℕ) : ℝ)) ≤
      Real.log ((commonMulTight N P : ℝ) * (pL : ℝ) ^ ((P.q - P.r₁) * a) * (P.m₁ : ℝ) ^ (a ^ 2)) +
      3 * (P.g : ℝ) * L -
      ((kp : ℝ) * (a : ℝ) + (omitA : ℝ)) * Real.log (P.m₁ : ℝ) -
      (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
    push_cast
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_mul]
    rw [Nat.cast_sub hkp_qr, Nat.sub_sub, Nat.cast_sub hok_a2]; push_cast
    have hkfg : (kp : ℝ) + (fL : ℝ) + (fR : ℝ) ≤ (P.g : ℝ) := by
      exact_mod_cast (show kp + fL + fR ≤ P.g by dsimp [SmallParams.g, kp, fL, fR]; omega)
    have h1 := mul_le_mul_of_nonneg_right hkfg hLpos.le
    have h2 : (kp : ℝ) * (a : ℝ) * Real.log (P.m₁ : ℝ) ≤ (kp : ℝ) * (a : ℝ) * Real.log (pL : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hm1p (Nat.cast_le.mpr (by omega))) (by positivity)
    have h3 : (kept : ℝ) * (Real.log (((P.m₁ - P.d : ℕ) : ℝ)) - Real.log (P.m₁ : ℝ)) ≤
        -((kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)) := by
      have hl : Real.log (((P.m₁ - P.d : ℕ) : ℝ)) - Real.log (P.m₁ : ℝ) ≤
          -((P.d : ℝ) / (P.m₁ : ℝ)) := by
        rw [← Real.log_div hsub_p.ne' hm1p.ne', Nat.cast_sub hd_lt.le,
          show ((P.m₁ : ℝ) - (P.d : ℝ)) / (P.m₁ : ℝ) = 1 - (P.d : ℝ) / (P.m₁ : ℝ) by field_simp]
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - (P.d : ℝ) / (P.m₁ : ℝ) by
          rw [sub_pos, div_lt_one hm1p]; exact_mod_cast hd_lt)]
      have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) kept)
      linarith only [hm, show (kept : ℝ) * -((P.d : ℝ) / (P.m₁ : ℝ)) =
        -((kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)) by ring]
    have hd : Real.log (N : ℝ) = L := rfl
    rw [hd]; linarith only [h1, h2, h3]
  have hbase_log := log_tight_common_le P hNpos hL1 hNL4 hrat hm1 hm1_N hr1_q hc1_q hm_lo hm_hi
    ha_eq ha_le (by linarith only [hmq_6, Nat.cast_nonneg (α := ℝ) P.m₁, hNpos])
  dsimp only at hbase_log
  -- Bound `1/1000 N + (20 q + 6 g + 10 q g) L` using `1 ≤ q ≤ 120 * L` and `L ^ 4 ≤ N`:
  have hov_q : 1 / 1000 * (N : ℝ) + 20 * (P.q : ℝ) * L ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
    have m1 := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hq1 : (1 : ℝ) ≤ (P.q : ℝ)) hNpos.le
    have hLN : 10000 * L ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
    have m2 := mul_le_mul_of_nonneg_left hLN (Nat.cast_nonneg (α := ℝ) P.q)
    nlinarith only [m1, m2]
  have hov_g : (6 * (P.g : ℝ) + 10 * (P.q : ℝ) * (P.g : ℝ)) * L ≤
      1 / 1000 * (P.g : ℝ) * (N : ℝ) * L := by
    have t1 : 6 + 10 * (P.q : ℝ) ≤ 1 / 1000 * (N : ℝ) := by
      nlinarith only [hq_120, h10kL2, hL1]
    have m := mul_le_mul_of_nonneg_left t1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.g) hLpos.le)
    linarith only [m,
      show (P.g : ℝ) * L * (6 + 10 * (P.q : ℝ)) =
        (6 * (P.g : ℝ) + 10 * (P.q : ℝ) * (P.g : ℝ)) * L by ring,
      show (P.g : ℝ) * L * (1 / 1000 * (N : ℝ)) = 1 / 1000 * (P.g : ℝ) * (N : ℝ) * L by ring]
  -- Lower bound on `SavG := ((r₁ + c₁ + kp) * a + omitA) * log m₁`:
  set SavG := ((P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) +
    (omitA : ℝ) * Real.log (P.m₁ : ℝ)
  have hSavG_nn : 0 ≤ SavG := by
    have : 0 ≤ Real.log (P.m₁ : ℝ) := by linarith only [hlogm_ge, hLpos]
    dsimp only [SavG]; positivity
  have hkp_5 : (P.r₂p : ℝ) / 5 ≤ (kp : ℝ) := by
    have : (P.r₂p : ℝ) ≤ 5 * (kp : ℝ) := by exact_mod_cast (show P.r₂p ≤ 5 * kp by omega)
    linarith only [this]
  have hfL_sum : (P.wL : ℝ) / 4 + (P.w₂ : ℝ) / 4 ≤ (fL : ℝ) := by
    have h1 : (P.wL : ℝ) ≤ 3 * (fL : ℝ) := by exact_mod_cast (show P.wL ≤ 3 * fL by omega)
    have h2 : (P.w₂ : ℝ) ≤ (fL : ℝ) := by exact_mod_cast (show P.w₂ ≤ fL by omega)
    linarith only [h1, h2]
  have hfR_3 : (P.wR : ℝ) / 3 ≤ (fR : ℝ) := by
    have : (P.wR : ℝ) ≤ 3 * (fR : ℝ) := by exact_mod_cast (show P.wR ≤ 3 * fR by omega)
    linarith only [this]
  have hsum_g : 1 / 5 * (P.g : ℝ) ≤ (P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ) + (fL : ℝ) + (fR : ℝ) := by
    dsimp only [SmallParams.g]; push_cast
    linarith only [hkp_5, hfL_sum, hfR_3, Nat.cast_nonneg (α := ℝ) P.r₁,
      Nat.cast_nonneg (α := ℝ) P.c₁, Nat.cast_nonneg (α := ℝ) P.wL,
      Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
  have hlogm_nn : 0 ≤ Real.log (P.m₁ : ℝ) := by linarith only [hlogm_ge, hLpos]
  have hNL_nn : 0 ≤ (N : ℝ) * L := mul_nonneg hNpos.le hLpos.le
  have hbd_sm : (bd : ℝ) ≤ (N : ℝ) / 1000 := by
    dsimp only [bd]; split_ifs
    · push_cast; positivity
    · have : (P.d : ℝ) ≤ (P.m₁ : ℝ) := Nat.cast_le.mpr hd_lt.le
      push_cast; linarith only [this, hmq_6, Nat.cast_nonneg (α := ℝ) P.q, hN100k]
  have hgd_goal : 1 / 1000 * (P.g : ℝ) * (N : ℝ) * L +
      (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) -
      SavG - (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) ≤
      -((1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * (N : ℝ) * L) + 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
    have hqN1 : (N : ℝ) ≤ (P.q : ℝ) * (N : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right
        (Nat.one_le_cast.mpr hq1 : (1 : ℝ) ≤ (P.q : ℝ)) hNpos.le
    by_cases hfg : (fL : ℝ) ≤ (N : ℝ) / 20 ∧ (fR : ℝ) ≤ (N : ℝ) / 20
    · -- Both `fL, fR ≤ N/20`: `kept ≥ 4/5 * N^2` AND `SavG ≥ (1/6 * g - 2 * bd) * N * L`!
      have habfL : 9 / 10 * (N : ℝ) ≤ ((a - bd - fL : ℕ) : ℝ) := by
        have e1 : bd ≤ a := by
            exact_mod_cast (show (bd : ℝ) ≤ (a : ℝ) by linarith only [hbd_sm, ha_ge, hNpos])
        have e2 : fL ≤ a - bd := by
          exact_mod_cast (show (fL : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
            rw [Nat.cast_sub e1]; linarith only [hfg.1, hbd_sm, ha_ge, hNpos])
        rw [Nat.cast_sub e2, Nat.cast_sub e1]; linarith only [hfg.1, hbd_sm, ha_ge]
      have habfR : 9 / 10 * (N : ℝ) ≤ ((a - bd - fR : ℕ) : ℝ) := by
        have e1 : bd ≤ a := by
            exact_mod_cast (show (bd : ℝ) ≤ (a : ℝ) by linarith only [hbd_sm, ha_ge, hNpos])
        have e2 : fR ≤ a - bd := by
          exact_mod_cast (show (fR : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
            rw [Nat.cast_sub e1]; linarith only [hfg.2, hbd_sm, ha_ge, hNpos])
        rw [Nat.cast_sub e2, Nat.cast_sub e1]; linarith only [hfg.2, hbd_sm, ha_ge]
      have hkd : 147 / 100 * (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
        rw [le_div_iff₀ hm1p]
        have hk : 81 / 100 * (N : ℝ) ^ 2 ≤ (kept : ℝ) := by
          dsimp only [kept]; push_cast
          linarith only [mul_le_mul habfL habfR (by positivity) (by positivity), sq_nonneg (N : ℝ)]
        have t1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
        have m1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
        have m2 := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) P.d)
        nlinarith only [m1, m2]
      have hSav1 : (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) * (N : ℝ) * L ≤ SavG := by
        rcases le_or_gt (1 / 5 * (P.g : ℝ) - 2 * (bd : ℝ)) 0 with hneg | hpos
        · have m := mul_le_mul_of_nonneg_right
            (show 1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ) ≤ 0 by
              linarith only [hneg, Nat.cast_nonneg (α := ℝ) P.g]) hNL_nn
          linarith only [hSavG_nn, m,
            show (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) * ((N : ℝ) * L) =
              (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) * (N : ℝ) * L by ring]
        · have hab : 9 / 10 * (N : ℝ) ≤ ((a - bd : ℕ) : ℝ) :=
            habfR.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
          have r1 : (fL : ℝ) - (bd : ℝ) ≤ ((fL - bd : ℕ) : ℝ) := by
            rcases le_or_gt bd fL with h | h; · rw [Nat.cast_sub h]
            · linarith only [show (fL : ℝ) ≤ (bd : ℝ) from Nat.cast_le.mpr h.le,
                Nat.cast_nonneg (α := ℝ) (fL - bd)]
          have r2 : (fR : ℝ) - (bd : ℝ) ≤ ((fR - bd : ℕ) : ℝ) := by
            rcases le_or_gt bd fR with h | h; · rw [Nat.cast_sub h]
            · linarith only [show (fR : ℝ) ≤ (bd : ℝ) from Nat.cast_le.mpr h.le,
                Nat.cast_nonneg (α := ℝ) (fR - bd)]
          have ho : ((fL : ℝ) + (fR : ℝ) - 2 * (bd : ℝ)) * (9 / 10 * (N : ℝ)) ≤ (omitA : ℝ) := by
            dsimp only [omitA]; push_cast
            linarith only [mul_le_mul_of_nonneg_left habfR (Nat.cast_nonneg (α := ℝ) (fL - bd)),
              mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) (fR - bd)),
              mul_le_mul_of_nonneg_right (add_le_add r1 r2)
                (show 0 ≤ 9 / 10 * (N : ℝ) by positivity)]
          have htot : (1 / 5 * (P.g : ℝ) - 2 * (bd : ℝ)) * (9 / 10 * (N : ℝ)) ≤
              ((P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ)) * (a : ℝ) + (omitA : ℝ) := by
            linarith only [ho, mul_le_mul_of_nonneg_right hsum_g
              (show 0 ≤ 9 / 10 * (N : ℝ) by positivity),
              mul_le_mul_of_nonneg_left (show 9 / 10 * (N : ℝ) ≤ (a : ℝ) by
                linarith only [ha_ge, hNpos])
                (show 0 ≤ (P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ) by positivity)]
          have m3 := mul_le_mul htot hlogm_ge (by positivity)
            (by linarith only [htot, mul_pos hpos (show 0 < 9 / 10 * (N : ℝ) by positivity)])
          have m4 := mul_le_mul_of_nonneg_right
            (show 1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ) ≤
              171 / 200 * (1 / 5 * (P.g : ℝ) - 2 * (bd : ℝ)) by
              linarith only [Nat.cast_nonneg (α := ℝ) P.g, Nat.cast_nonneg (α := ℝ) bd]) hNL_nn
          dsimp only [SavG]
          linarith only [m3, m4,
            show (((P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ)) * (a : ℝ) + (omitA : ℝ)) *
              Real.log (P.m₁ : ℝ) = ((P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ)) * (a : ℝ) *
              Real.log (P.m₁ : ℝ) + (omitA : ℝ) * Real.log (P.m₁ : ℝ) by ring,
            show (1 / 5 * (P.g : ℝ) - 2 * (bd : ℝ)) * (9 / 10 * (N : ℝ)) * (95 / 100 * L) =
              171 / 200 * (1 / 5 * (P.g : ℝ) - 2 * (bd : ℝ)) * ((N : ℝ) * L) by ring,
            show (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) * ((N : ℝ) * L) =
              (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) * (N : ℝ) * L by ring]
      split_ifs with hd0
      · have hbd0 : (bd : ℝ) = 0 := by simp [bd, hd0]
        rw [hd0, Nat.cast_zero] at hkd ⊢; rw [hbd0] at hSav1
        have h2L : 2 * L ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
          have : 1000 * L ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
          linarith only [this, hqN1, hLpos]
        linarith only [hSav1, h2L, show (0 : ℝ) ≤ (kept : ℝ) * 0 / (P.m₁ : ℝ) by positivity,
          show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity]
      · have hd1 : (1 : ℝ) ≤ (P.d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
        have hbd1 : (bd : ℝ) = 2 * (P.d : ℝ) + 1 := by dsimp [bd]; rw [if_neg hd0]; push_cast; ring
        have hdn : 332 / 100 * (P.d : ℝ) * (N : ℝ) ≤ 1 / 100 * (P.d : ℝ) * (N : ℝ) * L := by
          have m := mul_le_mul_of_nonneg_left hL1
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
          nlinarith only [m, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
        have hqnn : 0 ≤ (P.q : ℝ) * (N : ℝ) := mul_nonneg (Nat.cast_nonneg _) hNpos.le
        rcases le_or_gt (P.g : ℝ) (34 * (P.d : ℝ)) with hgd | hgd
        · have mg := mul_le_mul_of_nonneg_right hgd hNL_nn
          have hdnl : 0 ≤ (P.d : ℝ) * (N : ℝ) * L :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hNpos.le) hLpos.le
          linarith only [hSavG_nn, hkd, hdn, mg, hqnn, hdnl,
            show 34 * (P.d : ℝ) * ((N : ℝ) * L) = 34 * ((P.d : ℝ) * (N : ℝ) * L) by ring,
            show (P.g : ℝ) * ((N : ℝ) * L) = (P.g : ℝ) * (N : ℝ) * L by ring]
        · have hg35 : (35 : ℝ) ≤ (P.g : ℝ) := by
            have hlt : 34 < P.g := by
              exact_mod_cast (show (34 : ℝ) < (P.g : ℝ) by linarith only [hgd, hd1])
            exact_mod_cast Nat.succ_le_of_lt hlt
          have hlin : (1 / 1000 + 1 / 80) * (P.g : ℝ) - 46 / 100 * (P.d : ℝ) -
              (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) ≤ 0 := by
            rw [hbd1]; linarith only [hgd, hg35, hd1]
          have m := mul_le_mul_of_nonneg_right hlin hNL_nn
          linarith only [hSav1, hkd, hdn, m, hqnn,
            show ((1 / 1000 + 1 / 80) * (P.g : ℝ) - 46 / 100 * (P.d : ℝ) -
              (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ))) * ((N : ℝ) * L) =
              (1 / 1000 + 1 / 80) * (P.g : ℝ) * (N : ℝ) * L -
              46 / 100 * (P.d : ℝ) * (N : ℝ) * L -
              (1 / 6 * (P.g : ℝ) - 9 / 5 * (bd : ℝ)) * (N : ℝ) * L by ring]
    · have _ := hg1_or_d1
      refine smallq_gd_large_f_le hN100k hL1 ha_ge ha_le hmq_6 hd_lt
        (by dsimp only [SmallParams.g]; omega) hbd_sm hlogm_ge hfg ?_
      have h0 : 0 ≤ ((P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hlogm_nn
      dsimp only [SavG, omitA]; linarith only [h0]
  have hSav_eq : ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) +
      ((kp : ℝ) * (a : ℝ) + (omitA : ℝ)) * Real.log (P.m₁ : ℝ) = SavG := by dsimp [SavG]; ring
  linarith only [hlog_step, hbase_log, hov_q, hov_g, hgd_goal, hSav_eq]

/-- Finset of all labelled non-`3`-nilpotent semigroups on `Fin N`. -/
noncomputable def nonNil3Semigroups (N : ℕ) : Finset (Fin N → Fin N → Fin N) := by
  classical exact (allSemigroups N).filter fun op => ¬ Nil3 op

/-- Critical peak small-`q` predicate: `(Dε - 1) * N ≤ Dε * maxIndepCard op`, `m₁ ∈ [9/20 N/L,
11/20 N/L]`, and `1 ≤ q ≤ 2 * L`. Outside this window every non-`Nil3` regime is sub-factorial! -/
noncomputable def IsCritWindow (N : ℕ) (op : Fin N → Fin N → Fin N) : Prop :=
  let P := paramsOf op (maxIndepSet op)
  let L := Real.log (N : ℝ)
  (Dε - 1) * N ≤ Dε * maxIndepCard op ∧
  9 / 20 * (N : ℝ) / L ≤ (P.m₁ : ℝ) ∧ (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / L ∧
  1 ≤ P.q ∧ (P.q : ℝ) ≤ 2 * L

/-- Any `op : Fin N → Fin N → Fin N` with `¬ IsBaseTuple N (paramsOf op (maxIndepSet op))` satisfies
`IsPeakBranch op` or `IsPeakBranch (flipOp op)`. -/
private lemma isPeakBranch_or_flip {N : ℕ} (op : Fin N → Fin N → Fin N)
    (hnb : ¬ IsBaseTuple N (paramsOf op (maxIndepSet op))) :
    IsPeakBranch op ∨ IsPeakBranch (flipOp op) := by
  by_cases hpb : IsPeakBranch op; · exact Or.inl hpb
  right
  set A := maxIndepSet op; set P := paramsOf op A
  dsimp only [IsBaseTuple] at hnb; push Not at hnb
  rcases hnb with ⟨hm_lo, hm_hi, hq_ne, hg_lt, hg_M, hd_lt⟩
  have hAf : maxIndepSet (flipOp op) = A := maxIndepSet_flipOp op
  have hm1e : (paramsOf (flipOp op) A).m₁ = P.m₁ := by simp [paramsOf, coreB0_flipOp, P]
  have hqe : (paramsOf (flipOp op) A).q = P.q := by simp [paramsOf, remB1_flipOp, P]
  have hde : (paramsOf (flipOp op) A).d = P.d := by simp [paramsOf, dParam_flipOp, P]
  have hgle : (paramsOf (flipOp op) A).g ≤ 2 * P.g := gParam_flipOp_le op A
  dsimp only [IsPeakBranch]; rw [hAf, hm1e, hqe, hde, coreB0_flipOp]
  refine ⟨hm_lo, hm_hi, Nat.pos_of_ne_zero hq_ne, by omega,
    le_trans (by have := Nat.mul_le_mul_left Mth hgle; linarith) hg_M, hd_lt, ?_⟩
  obtain ⟨hi, hmax⟩ := maxIndepSet_spec op
  have h14 := card_remB1_le_sum14 hi hmax
  have hPq : (remB1 op A).card = P.q := rfl
  have hnot : ¬ (P.q ≤ 14 * (setIdL op A).card ∨ P.q ≤ 14 * (setLowL op A).card ∨
      P.q ≤ 14 * (setR2s op A).card ∨
      (P.q ≤ 14 * (setEl op A).card ∧
        ∀ u ∈ setB1d op A, ((coreB0 op A).filter fun b => op u b = b).card ≤ P.m₁ / Mth) ∨
      (P.q ≤ 14 * (setSL op A).card ∧
        ∀ u ∈ setB1d op A, ((coreB0 op A).filter fun b => op u b = b).card ≤ P.m₁ / Mth) ∨
      (∃ u ∈ setB1d op A, P.m₁ / Mth < ((coreB0 op A).filter fun b => op u b = b).card)) :=
    fun h => hpb ⟨hm_lo, hm_hi, Nat.pos_of_ne_zero hq_ne,
      by linarith only [hg_lt], by linarith only [hg_M], hd_lt, h⟩
  have hall_le : ∀ u ∈ setB1d op A,
      ((coreB0 op A).filter fun b => op u b = b).card ≤ P.m₁ / Mth := fun u hu => by
    by_contra h; push Not at h
    exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩)))))
  have h1 : 14 * (setIdL op A).card < P.q := by
    by_contra h; push Not at h; exact hnot (Or.inl h)
  have h2 : 14 * (setLowL op A).card < P.q := by
    by_contra h; push Not at h; exact hnot (Or.inr (Or.inl h))
  have h3 : 14 * (setR2s op A).card < P.q := by
    by_contra h; push Not at h; exact hnot (Or.inr (Or.inr (Or.inl h)))
  have h4 : 14 * (setEl op A).card < P.q := by
    by_contra h; push Not at h; exact hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hall_le⟩))))
  have h5 : 14 * (setSL op A).card < P.q := by
    by_contra h; push Not at h
    exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hall_le⟩)))))
  have hgdef : P.g = (setR1 op A).card + (setC1 op A).card + (setR2p op A).card +
      (setWL op A).card + (setWR op A).card + (setW2 op A).card := rfl
  have hor : P.q ≤ 14 * (setIdR op A).card ∨ P.q ≤ 14 * (setLowR op A).card ∨
      P.q ≤ 14 * (setSR op A).card := by
    rw [hPq] at h14
    have h14g : P.q ≤ P.g + (setIdL op A).card + (setLowL op A).card + (setR2s op A).card +
        (setEl op A).card + (setSL op A).card +
        ((setIdR op A).card + (setLowR op A).card + (setSR op A).card) := by
      rw [hgdef]; linarith only [h14]
    by_contra hnr; push Not at hnr
    linarith only [h14g, hg_lt, h1, h2, h3, h4, h5, hnr.1, hnr.2.1, hnr.2.2]
  rcases hor with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases hex : ∃ u ∈ setB1d (flipOp op) A,
        P.m₁ / Mth < ((coreB0 op A).filter fun b => flipOp op u b = b).card
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hex))))
    · push Not at hex
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hex⟩))))

/-- Basic parameter bounds for any `op ∈ nonNil3Semigroups N` in the small-`M` regime. -/
private lemma sm_props_of_mem {N : ℕ} (hN1 : 1 ≤ N) {op : Fin N → Fin N → Fin N}
    (hnn : op ∈ nonNil3Semigroups N) (hm : (Dε - 1) * N ≤ Dε * maxIndepCard op) :
    let A := maxIndepSet op; let P := paramsOf op A
    Assoc op ∧ IsMulIndep op A ∧ ¬ Nil3 op ∧ Dε * (P.m₁ + P.q) ≤ N ∧
    1 ≤ P.m₁ ∧ P.d < P.m₁ ∧ P.r₁ ≤ P.q ∧ P.c₁ ≤ P.q ∧
    (P.r₂p ≤ P.q - P.r₁ ∧ P.wL + P.w₂ ≤ N - P.m₁ - P.q ∧ P.wR ≤ N - P.m₁ - P.q) ∧
    (P.m₁ ≤ N ∧ P.q ≤ N ∧ P.r₁ ≤ N ∧ P.c₁ ≤ N ∧ P.r₂p ≤ N ∧
      P.wL ≤ N ∧ P.wR ≤ N ∧ P.w₂ ≤ N ∧ P.d ≤ N) := by
  classical
  intro A P
  rcases Finset.mem_filter.mp hnn with ⟨hall, hnnil⟩
  have ha : Assoc op := (Finset.mem_filter.mp hall).2
  have hi : IsMulIndep op A := (maxIndepSet_spec op).1
  have hcp : A.card + P.m₁ + P.q = N := card_partition_smallM hi
  have hAc : maxIndepCard op = A.card := (maxIndepSet_spec op).2.symm
  have hdm : Dε * (P.m₁ + P.q) ≤ N := by
    have h1 : Dε * A.card + Dε * (P.m₁ + P.q) = Dε * N := by
      rw [← mul_add, show A.card + (P.m₁ + P.q) = N by omega]
    have h2 : (Dε - 1) * N + N = Dε * N := by
      have := Dε_pos'; cases h : Dε with | zero => omega | succ k => simp [Nat.succ_mul]
    rw [hAc] at hm; omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by
    have hD2 : 2 ≤ Dε := by
      exact_mod_cast (show (2 : ℝ) ≤ (Dε : ℝ) by linarith [thousand_le_Dε])
    have : P.m₁ + P.q < N := by nlinarith only [hdm, hD2, hN1]
    omega)
  have hm1 : 1 ≤ P.m₁ := by
    rcases hAne with ⟨x₀, hx₀⟩
    exact Finset.card_pos.mpr ⟨op x₀ x₀,
      Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩, rfl⟩⟩
  have hd_lt : P.d < P.m₁ := dParam_lt_coreB0 hAne
  have hr1 : P.r₁ ≤ P.q := Finset.card_le_card (Finset.filter_subset _ _)
  have hc1 : P.c₁ ≤ P.q := (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (le_of_eq (congr_arg Finset.card (remB1_flipOp op A)))
  have hr2 : P.r₂p ≤ P.q - P.r₁ :=
    (Finset.card_le_card ((Finset.filter_subset _ _).trans fun u hu =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
        fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)⟩)).trans
    (le_of_eq (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)))
  have hwl : P.wL + P.w₂ ≤ N - P.m₁ - P.q := by
    have : A.card = N - P.m₁ - P.q := by omega
    rw [← this]; dsimp only [P, paramsOf]
    have hd : Disjoint (setWL op A) (setW2 op A) := Finset.disjoint_left.mpr fun u h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.filter_subset _ _ h2)).2 h1
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
  have hwr : P.wR ≤ N - P.m₁ - P.q := by
    have : A.card = N - P.m₁ - P.q := by omega
    rw [← this]; exact Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨ha, hi, hnnil, hdm, hm1, hd_lt, hr1, hc1, ⟨hr2, hwl, hwr⟩,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

open scoped Classical in
/-- Sharp two-tier labelled decomposition of `nonNil3Semigroups N`:
1. Outside `IsCritWindow N`, the count is sub-factorial `≤ exp(-(5/4) * N * log N) * F0 N`;
2. Inside `IsCritWindow N`, the count is exponentially small `≤ exp(-N) * F0 N`. -/
theorem eventually_card_nonNil3_split : ∀ᶠ N : ℕ in atTop,
    (((nonNil3Semigroups N).filter fun op => ¬ IsCritWindow N op).card : ℝ) ≤
      Real.exp (-(5 / 4) * (N : ℝ) * Real.log (N : ℝ)) * (F0 N : ℝ) ∧
    (((nonNil3Semigroups N).filter fun op => IsCritWindow N op).card : ℝ) ≤
      Real.exp (-(N : ℝ)) * (F0 N : ℝ) := by
  filter_upwards [eventually_card_largeM_le_F0, eventually_log_F0_ge, eventually_phi_gaps,
    tendsto_log_nat.eventually_gt_atTop (100000 * (Mth : ℝ)),
    tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40000)),
    (tendsto_pow_log_div_nat 4).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hlarge hF0_ge hgaps hL hrat hL4
  classical
  dsimp only at hlarge hF0_ge hgaps hL hrat hL4 ⊢
  set L := Real.log (N : ℝ)
  have hM1 : (1 : ℝ) ≤ (Mth : ℝ) := Nat.one_le_cast.mpr Mth_pos
  have hL1 : 100000 ≤ L := by nlinarith only [hL, hM1]
  have hLpos : 0 < L := by linarith only [hL1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [L] at hL1; linarith
    · exact Nat.cast_pos.mpr h
  have hNL4 : L ^ 4 ≤ (N : ℝ) := by linarith [(div_lt_iff₀ hNpos).mp hL4]
  have h10kL2 : 10000 * L ^ 2 ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    linarith only [mul_le_mul_of_nonneg_right t1 (sq_nonneg L), hNL4,
      show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hN100k : (100000 : ℝ) ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
  have hN100 : 100 ≤ N := by
    exact_mod_cast (show (100 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hF0p : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos hN2)
  set Ssm := (nonNil3Semigroups N).filter fun op => (Dε - 1) * N ≤ Dε * maxIndepCard op
  -- Every `op ∈ Ssm` satisfies `Dε * (m₁ + q) ≤ N` and `P` bounds `≤ N`.
  have hsm_props : ∀ op ∈ Ssm, let A := maxIndepSet op; let P := paramsOf op A
      Assoc op ∧ IsMulIndep op A ∧ ¬ Nil3 op ∧ Dε * (P.m₁ + P.q) ≤ N ∧
      1 ≤ P.m₁ ∧ P.d < P.m₁ ∧ P.r₁ ≤ P.q ∧ P.c₁ ≤ P.q ∧
      (P.r₂p ≤ P.q - P.r₁ ∧ P.wL + P.w₂ ≤ N - P.m₁ - P.q ∧ P.wR ≤ N - P.m₁ - P.q) ∧
      (P.m₁ ≤ N ∧ P.q ≤ N ∧ P.r₁ ≤ N ∧ P.c₁ ≤ N ∧ P.r₂p ≤ N ∧
        P.wL ≤ N ∧ P.wR ≤ N ∧ P.w₂ ≤ N ∧ P.d ≤ N) := fun op hop =>
    sm_props_of_mem hN1 (Finset.mem_filter.mp hop).1 (Finset.mem_filter.mp hop).2
  have hbranch_or_flip : ∀ op ∈ Ssm, ¬ IsBaseTuple N (paramsOf op (maxIndepSet op)) →
      IsPeakBranch op ∨ IsPeakBranch (flipOp op) := fun op _ hnb => isPeakBranch_or_flip op hnb
  -- Helper: flip preserves `Ssm` (since `Nil3 (flipOp op) ↔ Nil3 op`)!
  have hflip_Ssm : ∀ op ∈ Ssm, flipOp op ∈ Ssm := fun op hop => by
    rcases Finset.mem_filter.mp hop with ⟨hnn, hm⟩
    rcases Finset.mem_filter.mp hnn with ⟨hall, hnnil⟩
    have ha : Assoc op := (Finset.mem_filter.mp hall).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, assoc_flipOp ha⟩, fun ⟨_, z, hz⟩ =>
        hnnil ⟨ha, z, fun a b c => by rw [ha]; exact hz c b a⟩⟩,
      by rwa [maxIndepCard_flipOp]⟩
  -- Helper: sum over `SmallParams` image `≤ (N + 1) ^ 9 * B`!
  have hsum_P : ∀ (T : Finset (Fin N → Fin N → Fin N)) (B : ℝ), T ⊆ Ssm → 0 ≤ B →
      (∀ P : SmallParams, ((T.filter fun op => paramsOf op (maxIndepSet op) = P).card : ℝ) ≤ B) →
      (T.card : ℝ) ≤ ((N + 1 : ℝ) ^ 9) * B := fun T B hTS hB hper => by
    have h1 : T.card = ∑ P ∈ T.image (fun op => paramsOf op (maxIndepSet op)),
        (T.filter fun op => paramsOf op (maxIndepSet op) = P).card :=
      Finset.card_eq_sum_card_image _ T
    have h2 : (T.image fun op => paramsOf op (maxIndepSet op)).card ≤ (N + 1) ^ 9 :=
      card_smallParams_image_le T _ fun op hop => (hsm_props op (hTS hop)).2.2.2.2.2.2.2.2.2
    rw [h1, Nat.cast_sum]
    refine (Finset.sum_le_sum fun P _ => hper P).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hB
  -- Per-tuple bound for `Tbase := {op ∈ Ssm | IsBaseTuple ∧ ¬ IsCritWindow}`: `≤ exp(-3/2 N L) F0`!
  let Tbase := Ssm.filter fun op =>
    IsBaseTuple N (paramsOf op (maxIndepSet op)) ∧ ¬ IsCritWindow N op
  have hTbase : (Tbase.card : ℝ) ≤
      ((N + 1 : ℝ) ^ 9) * (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ)) := by
    refine hsum_P Tbase _ (Finset.filter_subset _ _) (by positivity) fun P => ?_
    set TP := Tbase.filter fun op => paramsOf op (maxIndepSet op) = P
    by_cases hne : TP.card = 0; · rw [hne, Nat.cast_zero]; positivity
    obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rcases Finset.mem_filter.mp hop_w with ⟨hTb, hp_w⟩
    rcases Finset.mem_filter.mp hTb with ⟨hSw, hbw, hncw⟩
    have sp := hsm_props op_w hSw; dsimp only at sp; rw [hp_w] at sp hbw
    have hexp_le : ∀ c : ℝ, c ≤ -(3 / 2) →
        Real.exp (c * (N : ℝ) * L) * (F0 N : ℝ) ≤
          Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ) := fun c hc =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith only [hc, mul_nonneg hNpos.le hLpos.le])) hF0p.le
    rcases lt_or_ge (P.m₁ : ℝ) ((N : ℝ) / L ^ 2) with hvs | hm1_ge
    · have hF0_2 : (N : ℝ) ^ 2 * (L - Real.log (2 * L) - 2) ≤ Real.log (F0 N : ℝ) := by
        have h1 : L - Real.log (2 * L) - 2 ≤
            L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L := by
          linarith only [hrat, show 4 * Real.log (2 * L) / L = 4 * (Real.log (2 * L) / L) by ring]
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg (N : ℝ))).trans hF0_ge
      refine (card_verySmall_m1_le hN100 (by linarith only [hL1]) hF0_2 P sp.2.2.2.2.1
        hvs sp.2.2.2.1 TP
        fun op h => by
          rcases Finset.mem_filter.mp h with ⟨ht, hp⟩
          exact ⟨(hsm_props op (Finset.mem_filter.mp ht).1).2.1, hp⟩).trans
        (hexp_le (-2) (by norm_num))
    by_cases hpk120 : 9 / 20 * (N : ℝ) / L ≤ (P.m₁ : ℝ) ∧
        (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / L ∧ (P.q : ℝ) ≤ 120 * L
    · rcases hpk120 with ⟨hm_lo, hm_hi, hq_120⟩
      rcases Nat.eq_zero_or_pos P.q with hq0 | hq1
      · exact card_peak_q_zero_nonNil3_le hL1 hNL4 hrat P sp.2.2.2.1 hm_lo hm_hi hq0 TP
          fun op h => by
          rcases Finset.mem_filter.mp h with ⟨ht, hp⟩
          have s := hsm_props op (Finset.mem_filter.mp ht).1
          exact ⟨s.1, s.2.1, hp, s.2.2.1⟩
      · have hq_gt2 : 2 * L < (P.q : ℝ) := by
          by_contra hle; push Not at hle
          exact hncw ⟨(Finset.mem_filter.mp hSw).2,
            by simpa only [hp_w] using hm_lo, by simpa only [hp_w] using hm_hi,
            by simpa only [hp_w] using Nat.succ_le_of_lt hq1, by simpa only [hp_w] using hle⟩
        have hgd_case : P.q ≤ 168 * P.g ∨ P.m₁ < 2 * Mth * P.g ∨ P.q ≤ 56 * P.d := by
          rcases hbw with h | h | h | h | h | h
          · exfalso; linarith only [h, hm_lo]
          · exfalso; linarith only [h, hm_hi]
          · omega
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hgd_lb : 112 / 100 * (P.q : ℝ) + 2 * L ≤
            (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * L := by
          rcases hgd_case with h | h | h
          · have hr : (P.q : ℝ) ≤ 168 * (P.g : ℝ) := by exact_mod_cast h
            have hg1k : (1000 : ℝ) ≤ (P.g : ℝ) := by linarith only [hr, hq_gt2, hL1]
            have m1 := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg (α := ℝ) P.g)
            have m2 := mul_le_mul_of_nonneg_right hg1k hLpos.le
            linarith only [hr, m1, m2, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hLpos.le]
          · have hr : (P.m₁ : ℝ) ≤ 2 * (Mth : ℝ) * (P.g : ℝ) := by exact_mod_cast h.le
            have h0 := (div_le_iff₀ hLpos).mp hm_lo
            have hm := mul_le_mul_of_nonneg_right hr hLpos.le
            have hML : 2 * (Mth : ℝ) * L ≤ 1 / 30000 * (N : ℝ) := by
              have t : 60000 * (Mth : ℝ) ≤ L ^ 3 :=
                (show 60000 * (Mth : ℝ) ≤ L by linarith only [hL, hM1]).trans
                  (by nlinarith only [hL1, sq_nonneg L])
              linarith only [mul_le_mul_of_nonneg_right t hLpos.le, hNL4,
                show L ^ 3 * L = L ^ 4 by ring]
            have hg12k : (12000 : ℝ) ≤ (P.g : ℝ) := by
              have hm2 := mul_le_mul_of_nonneg_right hML (Nat.cast_nonneg (α := ℝ) P.g)
              by_contra hlt; push Not at hlt
              nlinarith only [h0, hm, hm2, hlt, hNpos]
            linarith only [mul_le_mul_of_nonneg_right hg12k hLpos.le, hq_120,
              mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hLpos.le]
          · have hr : (P.q : ℝ) ≤ 56 * (P.d : ℝ) := by exact_mod_cast h
            have hd200 : (200 : ℝ) ≤ (P.d : ℝ) := by linarith only [hr, hq_gt2, hL1]
            linarith only [mul_le_mul_of_nonneg_right hd200 hLpos.le, hq_120,
              mul_nonneg (Nat.cast_nonneg (α := ℝ) P.g) hLpos.le]
        refine (card_peak_smallq_gd_le hL.le hNL4 hrat P sp.2.2.2.1 hm_lo hm_hi hq1 hq_120
          (by by_contra h; push Not at h
              have g0 : P.g = 0 := by omega
              have d0 : P.d = 0 := by omega
              simp [g0, d0] at hgd_lb; linarith only [hgd_lb, hq_gt2, hLpos]) TP fun op h => by
            rcases Finset.mem_filter.mp h with ⟨ht, hp⟩
            have s := hsm_props op (Finset.mem_filter.mp ht).1
            exact ⟨s.1, s.2.1, hp⟩).trans ?_
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hF0p.le
        have m := mul_le_mul_of_nonneg_right hgd_lb hNpos.le
        nlinarith only [m, mul_nonneg hNpos.le hLpos.le]
    · -- Off-critical `IsBaseTuple`: directly apply `log_base_tuple_le` (`≤ exp(-3 N L) * F0 N`)!
      have hn := card_le_commonMul_mul hN1 P TP maxIndepSet (fun op h => by
        rcases Finset.mem_filter.mp h with ⟨ht, hp⟩
        have s := hsm_props op (Finset.mem_filter.mp ht).1
        have hcp := card_partition_smallM s.2.1
        have : P.m₁ + P.q < N := by
          have : 2 ≤ Dε := by
            exact_mod_cast (show (2 : ℝ) ≤ (Dε : ℝ) by linarith [thousand_le_Dε])
          nlinarith [sp.2.2.2.1]
        have e1 : (coreB0 op (maxIndepSet op)).card = P.m₁ := congr_arg SmallParams.m₁ hp
        have e2 : (remB1 op (maxIndepSet op)).card = P.q := congr_arg SmallParams.q hp
        exact ⟨s.1, s.2.1, Finset.card_pos.mp (by omega), hp⟩) _
        fun F _ _ _ _ _ _ _ _ _ _ _ hcf => fiber_base_le hN1 sp.2.2.2.2.1 hcf
      have hlog := log_base_tuple_le hL.le hNL4 hgaps P sp.2.2.2.2.1 hm1_ge sp.2.2.2.1
        sp.2.2.2.2.2.1 sp.2.2.2.2.2.2.1 sp.2.2.2.2.2.2.2.1 sp.2.2.2.2.2.2.2.2.1 hbw hpk120
      exact ((Nat.cast_le.mpr hn).trans hlog).trans (hexp_le (-3) (by norm_num))
  -- Branch set `Tbr_hi` (`2 * L < q`): each tuple has `≤ exp(-2 * N * L) * F0 N`.
  let Tbr_hi := Ssm.filter fun op =>
    IsPeakBranch op ∧ 2 * L < ((paramsOf op (maxIndepSet op)).q : ℝ)
  have hTbr_hi : (Tbr_hi.card : ℝ) ≤
      ((N + 1 : ℝ) ^ 9) * (Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ)) := by
    refine hsum_P Tbr_hi _ (Finset.filter_subset _ _) (by positivity) fun P => ?_
    set TP := Tbr_hi.filter fun op => paramsOf op (maxIndepSet op) = P
    by_cases hne : TP.card = 0; · rw [hne, Nat.cast_zero]; positivity
    obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rcases Finset.mem_filter.mp hop_w with ⟨hTb, hp_w⟩
    rcases Finset.mem_filter.mp hTb with ⟨hSw, _, hq2⟩
    rw [hp_w] at hq2
    have hdm := (hsm_props op_w hSw).2.2.2.1; rw [hp_w] at hdm
    refine (card_peak_branch_tuple_le hL.le hNL4 hrat P hdm TP fun op h => by
      rcases Finset.mem_filter.mp h with ⟨ht, hp⟩
      rcases Finset.mem_filter.mp ht with ⟨hs, hpb, _⟩
      exact ⟨(hsm_props op hs).1, (hsm_props op hs).2.1, hp, hpb⟩).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hF0p.le
    have m := mul_le_mul_of_nonneg_right hq2.le hNpos.le
    linarith only [m, mul_nonneg hNpos.le hLpos.le,
      show 2 * L * (N : ℝ) = 2 * ((N : ℝ) * L) by ring]
  have hpoly_exp : (4 : ℝ) * ((N + 1 : ℝ) ^ 9) ≤ Real.exp (1 / 100 * (N : ℝ)) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_lt_d9]
    have hlN1 : Real.log ((N : ℝ) + 1) ≤ 2 * L := by
      refine (Real.log_le_log (by positivity) (show (N : ℝ) + 1 ≤ 2 * (N : ℝ) by
        linarith only [hN100k])).trans ?_
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have hd : Real.log (N : ℝ) = L := rfl
      linarith only [hd, Real.log_two_lt_d9, hL1]
    push_cast; nlinarith only [hl4, hlN1, h10kL2, hL1]
  constructor
  · -- Part 1: `¬ IsCritWindow N` covered by `LargeM ∪ Tbase ∪ Tbr_hi ∪ (Tbr_hi.image flipOp)`!
    let Slg := (allSemigroups N).filter fun op => Dε * maxIndepCard op < (Dε - 1) * N
    have hcov1 : ((nonNil3Semigroups N).filter fun op => ¬ IsCritWindow N op) ⊆
        Slg ∪ Tbase ∪ Tbr_hi ∪ Tbr_hi.image flipOp := fun op hop => by
      rcases Finset.mem_filter.mp hop with ⟨hnn, hnc⟩
      by_cases hsm : (Dε - 1) * N ≤ Dε * maxIndepCard op
      · have hS : op ∈ Ssm := Finset.mem_filter.mpr ⟨hnn, hsm⟩
        by_cases hb : IsBaseTuple N (paramsOf op (maxIndepSet op))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, hb, hnc⟩)))
        · have hq2 : 2 * L < ((paramsOf op (maxIndepSet op)).q : ℝ) := by
            dsimp only [IsBaseTuple] at hb; push Not at hb
            by_contra hle; push Not at hle
            exact hnc ⟨hsm, hb.1, hb.2.1, Nat.pos_of_ne_zero hb.2.2.1, hle⟩
          rcases hbranch_or_flip op hS hb with hpb | hpbf
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hS, hpb, hq2⟩))
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨flipOp op,
              Finset.mem_filter.mpr ⟨hflip_Ssm op hS, hpbf, ?_⟩, flipOp_involutive op⟩)
            rwa [maxIndepSet_flipOp, show (paramsOf (flipOp op) (maxIndepSet op)).q =
              (paramsOf op (maxIndepSet op)).q by simp [paramsOf, remB1_flipOp]]
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnn).1, Nat.lt_of_not_ge hsm⟩)))
    have hnat : ((nonNil3Semigroups N).filter fun op => ¬ IsCritWindow N op).card ≤
        Slg.card + Tbase.card + Tbr_hi.card + Tbr_hi.card := by
      have c := Finset.card_le_card hcov1
      have u1 := Finset.card_union_le (Slg ∪ Tbase ∪ Tbr_hi) (Tbr_hi.image flipOp)
      have u2 := Finset.card_union_le (Slg ∪ Tbase) Tbr_hi
      have u3 := Finset.card_union_le Slg Tbase
      have ui := Finset.card_image_le (s := Tbr_hi) (f := flipOp)
      omega
    have hlg' : (Slg.card : ℝ) ≤ Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ) := by
      have h0 := hlarge; rw [Finset.filter_congr_decidable] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith only [mul_nonneg hNpos.le hLpos.le])) hF0p.le)
    have hbr' : (Tbr_hi.card : ℝ) ≤
        ((N + 1 : ℝ) ^ 9) * (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ)) :=
      hTbr_hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith only [mul_nonneg hNpos.le hLpos.le])) hF0p.le) (by positivity))
    have h1p : (1 : ℝ) ≤ (N + 1 : ℝ) ^ 9 := one_le_pow₀ (by linarith only [hNpos])
    have hsum1 : (((nonNil3Semigroups N).filter fun op => ¬ IsCritWindow N op).card : ℝ) ≤
        (4 * ((N + 1 : ℝ) ^ 9)) * (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ)) := by
      refine (Nat.cast_le.mpr hnat).trans ?_; push_cast
      have hlg2 : (Slg.card : ℝ) ≤
          (N + 1 : ℝ) ^ 9 * (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ)) :=
        hlg'.trans (le_mul_of_one_le_left (by positivity) h1p)
      linarith only [hlg2, hTbase, hbr',
        show 4 * (N + 1 : ℝ) ^ 9 * (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ)) =
          4 * ((N + 1 : ℝ) ^ 9 * (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ))) by ring]
    rw [Finset.filter_congr_decidable]
    calc _ ≤ Real.exp (1 / 100 * (N : ℝ)) *
          (Real.exp (-(3 / 2) * (N : ℝ) * L) * (F0 N : ℝ)) :=
          hsum1.trans (mul_le_mul_of_nonneg_right hpoly_exp (by positivity))
      _ = Real.exp (1 / 100 * (N : ℝ) - 3 / 2 * (N : ℝ) * L) * (F0 N : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(5 / 4) * (N : ℝ) * L) * (F0 N : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (by nlinarith only [mul_le_mul_of_nonneg_left hL1 hNpos.le])) hF0p.le
  · -- Part 2: `IsCritWindow N ⊆ Cbase ∪ Cbr ∪ Cbr.image flipOp`, each `≤ exp(-21/20 N) F0`.
    let Scrit := (nonNil3Semigroups N).filter fun op => IsCritWindow N op
    let Cbase := Scrit.filter fun op => IsBaseTuple N (paramsOf op (maxIndepSet op))
    let Cbr := Ssm.filter fun op => IsPeakBranch op
    have hcov2 : Scrit ⊆ Cbase ∪ Cbr ∪ Cbr.image flipOp := fun op hop => by
      have hS : op ∈ Ssm := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hop).1, (Finset.mem_filter.mp hop).2.1⟩
      by_cases hb : IsBaseTuple N (paramsOf op (maxIndepSet op))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hop, hb⟩))
      · rcases hbranch_or_flip op hS hb with hpb | hpbf
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, hpb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨flipOp op, Finset.mem_filter.mpr ⟨hflip_Ssm op hS, hpbf⟩, flipOp_involutive op⟩)
    have hCbase : (Cbase.card : ℝ) ≤
        ((N + 1 : ℝ) ^ 9) * (Real.exp (-(21 / 20) * (N : ℝ)) * (F0 N : ℝ)) := by
      refine hsum_P Cbase _ (fun op h => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
         (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1⟩) (by positivity) fun P => ?_
      set TP := Cbase.filter fun op => paramsOf op (maxIndepSet op) = P
      by_cases hne : TP.card = 0; · rw [hne, Nat.cast_zero]; positivity
      obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rcases Finset.mem_filter.mp hop_w with ⟨hCb, hp_w⟩
      rcases Finset.mem_filter.mp hCb with ⟨hCr, hbw⟩
      rcases Finset.mem_filter.mp hCr with ⟨hnn, hsm_w, hm_lo, hm_hi, hq1, hq2⟩
      rw [hp_w] at hbw hm_lo hm_hi hq1 hq2
      have hdm := (hsm_props op_w (Finset.mem_filter.mpr ⟨hnn, hsm_w⟩)).2.2.2.1; rw [hp_w] at hdm
      have hgd1 : 1 ≤ P.g ∨ 1 ≤ P.d := by
        rcases hbw with h | h | h | h | h | h
        · exfalso; linarith only [h, hm_lo]
        · exfalso; linarith only [h, hm_hi]
        · omega
        · left; omega
        · left; by_contra hg0; push Not at hg0
          have : P.g = 0 := by omega
          rw [this, mul_zero] at h; exact Nat.not_lt_zero _ h
        · right; omega
      refine (card_peak_smallq_gd_le hL.le hNL4 hrat P hdm hm_lo hm_hi hq1
        (by linarith only [hq2, hLpos]) hgd1 TP fun op h => by
          rcases Finset.mem_filter.mp h with ⟨hc, hp⟩
          have s := hsm_props op (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1,
             (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.1⟩)
          exact ⟨s.1, s.2.1, hp⟩).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hF0p.le
      have hgd_lo : (1 / 80 : ℝ) ≤ 1 / 80 * (P.g : ℝ) + (P.d : ℝ) := by
        rcases hgd1 with h | h
        · linarith only [(Nat.one_le_cast.mpr h : (1 : ℝ) ≤ (P.g : ℝ)),
            Nat.cast_nonneg (α := ℝ) P.d]
        · linarith only [(Nat.one_le_cast.mpr h : (1 : ℝ) ≤ (P.d : ℝ)),
            Nat.cast_nonneg (α := ℝ) P.g]
      have hq_gd : (P.q : ℝ) ≤ 168 * (P.g : ℝ) + 56 * (P.d : ℝ) := by
        rcases hbw with h | h | h | h | h | h
        · exfalso; linarith only [h, hm_lo]
        · exfalso; linarith only [h, hm_hi]
        · omega
        · have : (P.q : ℝ) ≤ 168 * (P.g : ℝ) := by exact_mod_cast h
          linarith only [this, Nat.cast_nonneg (α := ℝ) P.d]
        · have hr : (P.m₁ : ℝ) ≤ 2 * (Mth : ℝ) * (P.g : ℝ) := by exact_mod_cast h.le
          have h0 := (div_le_iff₀ hLpos).mp hm_lo
          have hm := mul_le_mul_of_nonneg_right hr hLpos.le
          have hML : 2 * (Mth : ℝ) * L ^ 2 ≤ 1 / 1000 * (N : ℝ) := by
            have t : 2000 * (Mth : ℝ) ≤ L ^ 2 := by nlinarith only [hL, hM1]
            linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg L), hNL4,
              show L ^ 2 * L ^ 2 = L ^ 4 by ring]
          have hgL : L ≤ (P.g : ℝ) := by
            by_contra hlt; push Not at hlt
            have t := mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ 2 * (Mth : ℝ) * L by positivity)
            nlinarith only [h0, hm, hML, t, hL1, hNpos]
          linarith only [hq2, hgL, hLpos, Nat.cast_nonneg (α := ℝ) P.d]
        · have : (P.q : ℝ) ≤ 56 * (P.d : ℝ) := by exact_mod_cast h
          linarith only [this, Nat.cast_nonneg (α := ℝ) P.g]
      have hgd_q : 112 / 100 * (P.q : ℝ) + 21 / 20 ≤ (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * L := by
        have mg := mul_le_mul_of_nonneg_right hL1 (Nat.cast_nonneg (α := ℝ) P.g)
        have md := mul_le_mul_of_nonneg_right hL1 (Nat.cast_nonneg (α := ℝ) P.d)
        have ml := mul_le_mul_of_nonneg_left hgd_lo hLpos.le
        linarith only [hq_gd, mg, md, ml, hL1]
      have m := mul_le_mul_of_nonneg_right hgd_q hNpos.le
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd]; linarith only [m,
        show (112 / 100 * (P.q : ℝ) + 21 / 20) * (N : ℝ) =
          112 / 100 * (P.q : ℝ) * (N : ℝ) + 21 / 20 * (N : ℝ) by ring,
        show (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * L * (N : ℝ) =
          (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * (N : ℝ) * L by ring]
    have hCbr : (Cbr.card : ℝ) ≤
        ((N + 1 : ℝ) ^ 9) * (Real.exp (-(21 / 20) * (N : ℝ)) * (F0 N : ℝ)) := by
      refine hsum_P Cbr _ (Finset.filter_subset _ _) (by positivity) fun P => ?_
      set TP := Cbr.filter fun op => paramsOf op (maxIndepSet op) = P
      by_cases hne : TP.card = 0; · rw [hne, Nat.cast_zero]; positivity
      obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rcases Finset.mem_filter.mp hop_w with ⟨hCb, hp_w⟩
      rcases Finset.mem_filter.mp hCb with ⟨hSw, hpb⟩
      have hq1 : (1 : ℝ) ≤ (P.q : ℝ) := Nat.one_le_cast.mpr (by rw [← hp_w]; exact hpb.2.2.1)
      have hdm := (hsm_props op_w hSw).2.2.2.1; rw [hp_w] at hdm
      refine (card_peak_branch_tuple_le hL.le hNL4 hrat P hdm TP fun op h => by
        rcases Finset.mem_filter.mp h with ⟨hc, hp⟩
        rcases Finset.mem_filter.mp hc with ⟨hs, hb⟩
        exact ⟨(hsm_props op hs).1, (hsm_props op hs).2.1, hp, hb⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith only [mul_le_mul_of_nonneg_right hq1 hNpos.le])) hF0p.le
    have hnat : Scrit.card ≤ Cbase.card + Cbr.card + Cbr.card := by
      have c := Finset.card_le_card hcov2
      have u1 := Finset.card_union_le (Cbase ∪ Cbr) (Cbr.image flipOp)
      have u2 := Finset.card_union_le Cbase Cbr
      have ui := Finset.card_image_le (s := Cbr) (f := flipOp)
      omega
    have hsum2 : (Scrit.card : ℝ) ≤
        (4 * ((N + 1 : ℝ) ^ 9)) * (Real.exp (-(21 / 20) * (N : ℝ)) * (F0 N : ℝ)) := by
      refine (Nat.cast_le.mpr hnat).trans ?_; push_cast
      linarith only [hCbase, hCbr,
        show 0 ≤ ((N + 1 : ℝ) ^ 9) * (Real.exp (-(21 / 20) * (N : ℝ)) * (F0 N : ℝ)) by positivity]
    rw [Finset.filter_congr_decidable]
    calc (Scrit.card : ℝ)
        ≤ Real.exp (1 / 100 * (N : ℝ)) * (Real.exp (-(21 / 20) * (N : ℝ)) * (F0 N : ℝ)) :=
          hsum2.trans (mul_le_mul_of_nonneg_right hpoly_exp (by positivity))
      _ = Real.exp (-(104 / 100) * (N : ℝ)) * (F0 N : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(N : ℝ)) * (F0 N : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hNpos])) hF0p.le

/-! #### Lower bound `F0 n ≤ |Nil3|`, Kleitman-Rothschild-Spencer (1976), and Orbit-Stabilizer -/

/-- Number of labelled `3`-nilpotent semigroups on `Fin n`. -/
noncomputable def labelledNil3 (n : ℕ) : ℕ := Nat.card {m : Fin n → Fin n → Fin n // Nil3 m}

/-- Number of labelled semigroups on `Fin n` (OEIS A023814). -/
noncomputable def labelledSemigroups (n : ℕ) : ℕ := Nat.card {m : Fin n → Fin n → Fin n // Assoc m}

/-- Direct `F0 n` family of labelled `3`-nilpotent semigroups on `Fin n`: for `1 ≤ m < n` and any
map `g : ({x : Fin n // m ≤ x.1} × {x : Fin n // m ≤ x.1}) → Fin m`, setting `m a b = g(a, b)` when
`a, b ≥ m` and `⟨0, _⟩` otherwise defines a `3`-nilpotent semigroup with absorbing zero `0`. -/
lemma F0_le_labelledNil3 {n : ℕ} (hn : 2 ≤ n) : F0 n ≤ labelledNil3 n := by
  classical
  have h1 : ∃ m ∈ Finset.Ico 1 n, F0 n = m ^ ((n - m) ^ 2) := by
    have hne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun m => m ^ ((n - m) ^ 2))
    refine ⟨m, hm, ?_⟩
    unfold F0; rw [← Finset.sup'_eq_sup hne]; exact hsup
  rcases h1 with ⟨m, hm, hF0⟩
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
  have hnpos : 0 < n := by omega
  let A : Finset (Fin n) := Finset.univ.filter fun x => m ≤ x.1
  have hAc : A.card = n - m := by
    have : A = (Finset.Ico m n).attach.image fun k => ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ := by
      ext x; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun h => ⟨x.1, ⟨h, x.2⟩, rfl⟩, fun ⟨_, ⟨h, _⟩, hx⟩ => hx ▸ h⟩
    rw [this, Finset.card_image_of_injective _ fun a b h =>
      Subtype.ext (congr_arg Fin.val h), Finset.card_attach, Nat.card_Ico]
  let mk : (({x // x ∈ A} × {x // x ∈ A}) → Fin m) → (Fin n → Fin n → Fin n) := fun g a b =>
    if h : a ∈ A ∧ b ∈ A then ⟨(g (⟨a, h.1⟩, ⟨b, h.2⟩)).1, (g _).2.trans hmn⟩ else ⟨0, hnpos⟩
  have hnil : ∀ g, Nil3 (mk g) := fun g => by
    have h3 : ∀ a b c, mk g (mk g a b) c = ⟨0, hnpos⟩ := fun a b c => by
      have hnot : mk g a b ∉ A := by
        dsimp only [mk]; split_ifs with h
        · simp [A]
        · simp [A]; omega
      dsimp only [mk]; exact dif_neg fun h => hnot h.1
    have h3' : ∀ a b c, mk g a (mk g b c) = ⟨0, hnpos⟩ := fun a b c => by
      have hnot : mk g b c ∉ A := by
        dsimp only [mk]; split_ifs with h
        · simp [A]
        · simp [A]; omega
      dsimp only [mk]; exact dif_neg fun h => hnot h.2
    exact ⟨fun a b c => (h3 a b c).trans (h3' a b c).symm, ⟨0, hnpos⟩, h3⟩
  have hinj : Function.Injective mk := fun g₁ g₂ heq => by
    funext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hc := congr_arg Fin.val (congr_fun (congr_fun heq a) b)
    simp only [mk, dif_pos (⟨ha, hb⟩ : a ∈ A ∧ b ∈ A)] at hc
    exact Fin.ext hc
  let emb : (({x // x ∈ A} × {x // x ∈ A}) → Fin m) ↪ {op : Fin n → Fin n → Fin n // Nil3 op} :=
    ⟨fun g => ⟨mk g, hnil g⟩, fun g₁ g₂ h => hinj (congr_arg Subtype.val h)⟩
  have hle := Nat.card_le_card_of_injective emb emb.injective
  simpa only [labelledNil3, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, hAc, ← sq, ← hF0] using hle

/-- Quantitative Kleitman-Rothschild-Spencer bound: for all sufficiently large `n`, the ratio of
labelled non-`3`-nilpotent semigroups to labelled `3`-nilpotent semigroups is at most
`exp(-(4 / 5) * n)`. -/
theorem eventually_labelledNonNil3_div_le : ∀ᶠ n : ℕ in atTop,
    ((labelledSemigroups n - labelledNil3 n : ℕ) : ℝ) / (labelledNil3 n : ℝ) ≤
      Real.exp (-(4 / 5) * (n : ℝ)) := by
  filter_upwards [eventually_card_nonNil3_split, eventually_ge_atTop 100] with n hsp hn
  classical
  have h1 : labelledSemigroups n - labelledNil3 n = (nonNil3Semigroups n).card := by
    have hA : labelledSemigroups n = (allSemigroups n).card := by
      simp [labelledSemigroups, allSemigroups, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hN : labelledNil3 n = ((allSemigroups n).filter Nil3).card := by
      have : (allSemigroups n).filter Nil3 = Finset.univ.filter Nil3 := by
        ext op; simp only [allSemigroups, Finset.mem_filter, Finset.mem_univ, true_and,
          and_iff_right_iff_imp]; exact fun h => h.1
      rw [this]; simp [labelledNil3, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hadd := Finset.card_filter_add_card_filter_not (s := allSemigroups n) Nil3
    have hdef : nonNil3Semigroups n = (allSemigroups n).filter (fun op => ¬ Nil3 op) := by
      unfold nonNil3Semigroups; apply Finset.filter_congr_decidable
    rw [hA, hN, hdef]; omega
  have h2 : (nonNil3Semigroups n).card =
      ((nonNil3Semigroups n).filter fun op => IsCritWindow n op).card +
      ((nonNil3Semigroups n).filter fun op => ¬ IsCritWindow n op).card :=
    (Finset.card_filter_add_card_filter_not (s := nonNil3Semigroups n)
      (fun op => IsCritWindow n op)).symm
  have hF0_le : (F0 n : ℝ) ≤ (labelledNil3 n : ℝ) :=
    Nat.cast_le.mpr (F0_le_labelledNil3 (by omega))
  have hF0p : (0 : ℝ) < (F0 n : ℝ) := Nat.cast_pos.mpr (F0_pos (by omega))
  have hnp : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9, hnp]
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hs1 := hsp.1; have hs2 := hsp.2
  rw [Finset.filter_congr_decidable] at hs1 hs2
  have hs1' : (((nonNil3Semigroups n).filter fun op => ¬ IsCritWindow n op).card : ℝ) ≤
      Real.exp (-(n : ℝ)) * (F0 n : ℝ) :=
    hs1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hL1, hnp]))
      hF0p.le)
  have htot : ((labelledSemigroups n - labelledNil3 n : ℕ) : ℝ) ≤
      Real.exp (-(4 / 5) * (n : ℝ)) * (F0 n : ℝ) := by
    rw [h1, h2, Nat.cast_add]
    have h2e : (2 : ℝ) * Real.exp (-(n : ℝ)) ≤ Real.exp (-(4 / 5) * (n : ℝ)) := by
      have : (2 : ℝ) ≤ Real.exp (1 / 5 * (n : ℝ)) := le_trans
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
        (Real.exp_le_exp.mpr (by linarith only [hnp]))
      calc 2 * Real.exp (-(n : ℝ)) ≤ Real.exp (1 / 5 * (n : ℝ)) * Real.exp (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = Real.exp (-(4 / 5) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    linarith only [hs1', hs2, mul_le_mul_of_nonneg_right h2e hF0p.le]
  rw [div_le_iff₀ (lt_of_lt_of_le hF0p hF0_le)]
  exact htot.trans (mul_le_mul_of_nonneg_left hF0_le (Real.exp_pos _).le)

/-- The Kleitman-Rothschild-Spencer theorem (1976): asymptotically almost all labelled semigroups
of order `n` are nilpotent of degree `3`. -/
theorem labelledNil3_tendsto_one :
    Tendsto (fun n : ℕ => (labelledNil3 n : ℝ) / (labelledSemigroups n : ℝ)) atTop (𝓝 1) := by
  have hsq : ∀ᶠ n : ℕ in atTop,
      1 / (1 + Real.exp (-(4 / 5) * (n : ℝ))) ≤
        (labelledNil3 n : ℝ) / (labelledSemigroups n : ℝ) ∧
      (labelledNil3 n : ℝ) / (labelledSemigroups n : ℝ) ≤ 1 := by
    filter_upwards [eventually_labelledNonNil3_div_le, eventually_ge_atTop 2] with n hle hn
    have hleN : labelledNil3 n ≤ labelledSemigroups n := by
      classical
      simpa [labelledNil3, labelledSemigroups, Nat.card_eq_fintype_card, Fintype.card_subtype]
        using Finset.card_le_card (s := Finset.univ.filter Nil3) (t := Finset.univ.filter Assoc)
          (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩)
    have hpos : (0 : ℝ) < (labelledNil3 n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (F0_pos hn) (F0_le_labelledNil3 hn))
    have hsp : (0 : ℝ) < (labelledSemigroups n : ℝ) := lt_of_lt_of_le hpos (Nat.cast_le.mpr hleN)
    rw [Nat.cast_sub hleN, div_le_iff₀ hpos] at hle
    refine ⟨?_, (div_le_one hsp).mpr (Nat.cast_le.mpr hleN)⟩
    rw [div_le_div_iff₀ (by positivity) hsp]; linarith only [hle]
  have hlim : Tendsto (fun n : ℕ => 1 / (1 + Real.exp (-(4 / 5) * (n : ℝ)))) atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => Real.exp (-(4 / 5) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 5)
            tendsto_natCast_atTop_atTop)).congr fun n => by
              simp only [Function.comp_apply]; ring)
    simpa only [one_div, add_zero, inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hsq.mono fun _ h => h.1) (hsq.mono fun _ h => h.2)

/-- Automorphism finset of a binary operation `op` on `Fin n`. -/
noncomputable def autSet {n : ℕ} (op : Fin n → Fin n → Fin n) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter fun σ => ∀ a b, σ (op a b) = op (σ a) (σ b)

/-- Burnside / orbit-stabilizer identity for `classes n P`: for any isomorphism-invariant predicate
`P` on `Fin n → Fin n → Fin n`, `classes n P * n! = ∑ op with P op, (autSet op).card`. -/
lemma classes_mul_factorial_eq_sum_aut {n : ℕ} (P : (Fin n → Fin n → Fin n) → Prop)
    (hinv : ∀ {m₁ m₂}, P m₁ → Iso m₁ m₂ → P m₂) :
    letI := Classical.decPred P
    classes n P * n.factorial = ∑ op ∈ Finset.univ.filter P, (autSet op).card := by
  classical
  let act : Equiv.Perm (Fin n) → {m // P m} → {m // P m} := fun σ m =>
    ⟨fun a b => σ (m.1 (σ.symm a) (σ.symm b)),
     hinv m.2 ⟨σ, fun a b => by simp⟩⟩
  let rel : {m // P m} → {m // P m} → Prop := fun m₁ m₂ =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b)
  have hrel_iff : ∀ m₁ m₂, rel m₁ m₂ ↔ ∃ σ, act σ m₁ = m₂ := fun m₁ m₂ => by
    constructor
    · rintro ⟨σ, h⟩; refine ⟨σ, Subtype.ext (funext fun a => funext fun b => ?_)⟩
      simp only [act, h, Equiv.apply_symm_apply]
    · rintro ⟨σ, rfl⟩; exact ⟨σ, fun a b => by simp [act]⟩
  have heqv : Equivalence rel :=
    ⟨fun m => ⟨1, fun _ _ => rfl⟩,
     fun ⟨σ, h⟩ => ⟨σ.symm, fun a b => σ.injective (by simpa using (h (σ.symm a) (σ.symm b)).symm)⟩,
     fun ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨σ.trans τ, fun a b => by simp only [Equiv.trans_apply, h₁, h₂]⟩⟩
  let s : Setoid {m // P m} := ⟨rel, heqv⟩
  have hq : classes n P = Fintype.card (Quotient s) := by
    change Nat.card (Quotient s) = Fintype.card (Quotient s)
    exact Nat.card_eq_fintype_card
  -- Count pairs `(σ, m)` with `act σ m = m`: on each `s`-orbit `O`, `∑_{m ∈ O} |Stab(m)| = n!`!
  have horb : ∀ q : Quotient s,
      ∑ m ∈ Finset.univ.filter (fun m : {m // P m} => Quotient.mk s m = q),
        (autSet m.1).card = n.factorial := fun q => by
    obtain ⟨m₀, rfl⟩ := Quotient.exists_rep q
    let O := Finset.univ.filter fun m : {m // P m} => Quotient.mk s m = Quotient.mk s m₀
    let toO : Equiv.Perm (Fin n) → {m // P m} := fun σ => act σ m₀
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), toO σ ∈ O := fun σ _ =>
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Quotient.sound (heqv.symm ((hrel_iff m₀ _).mpr ⟨σ, rfl⟩))⟩
    have hfib : ∀ m ∈ O, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => toO σ = m).card =
        (autSet m.1).card := fun m hm => by
      have hrm : rel m₀ m := Quotient.exact (Finset.mem_filter.mp hm).2.symm
      obtain ⟨σ₀, hσ₀⟩ := (hrel_iff m₀ m).mp hrm
      refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) (fun σ hσ => ?_)
        (fun _ _ _ _ h => mul_right_cancel h) (fun τ hτ => ?_)
      · have he : act σ m₀ = m := (Finset.mem_filter.mp hσ).2
        unfold autSet; rw [Finset.filter_congr_decidable]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩
        have hm_eq := congr_fun (congr_fun (congr_arg Subtype.val he)
          (σ (σ₀.symm a))) (σ (σ₀.symm b))
        have h0 := congr_fun (congr_fun (congr_arg Subtype.val hσ₀) a) b
        dsimp only [act, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hm_eq h0 ⊢
        simp only [Equiv.symm_apply_apply] at hm_eq
        rw [← h0, Equiv.symm_apply_apply]; exact hm_eq
      · unfold autSet at hτ; rw [Finset.filter_congr_decidable] at hτ
        have hta := (Finset.mem_filter.mp hτ).2
        refine ⟨τ * σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
        refine Subtype.ext (funext fun a => funext fun b => ?_)
        have h0 := congr_fun (congr_fun (congr_arg Subtype.val hσ₀) (τ.symm a)) (τ.symm b)
        dsimp only [toO, act, Equiv.Perm.mul_apply] at h0 ⊢
        have h1 := hta (τ.symm a) (τ.symm b)
        simp only [Equiv.apply_symm_apply] at h1
        have es : ∀ x, (τ * σ₀).symm x = σ₀.symm (τ.symm x) := fun x => rfl
        rw [es a, es b, h0, h1]
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
    rw [hsum]; exact Finset.sum_congr rfl fun m hm => (hfib m hm).symm
  rw [hq]
  have hpart : ∑ m : {m // P m}, (autSet m.1).card =
      ∑ q : Quotient s, ∑ m ∈ Finset.univ.filter (fun m => Quotient.mk s m = q),
        (autSet m.1).card :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  have hsub_sum : ∑ m : {m // P m}, (autSet m.1).card =
      ∑ op ∈ Finset.univ.filter P, (autSet op).card :=
    Finset.sum_bij (fun m _ => m.1) (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun op h => ⟨⟨op, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [← hsub_sum, hpart, Finset.sum_congr rfl fun q _ => horb q, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- Lower bound `F0 n ≤ classes n Nil3 * n!` for `2 ≤ n` (orbit size `≤ n!`). -/
lemma F0_le_classesNil3_mul_factorial {n : ℕ} (hn : 2 ≤ n) :
    F0 n ≤ classes n Nil3 * n.factorial := by
  classical
  have hinv : ∀ {m₁ m₂ : Fin n → Fin n → Fin n}, Nil3 m₁ → Iso m₁ m₂ → Nil3 m₂ := by
    rintro m₁ m₂ ⟨ha, z, hz⟩ ⟨σ, hσ⟩
    refine ⟨fun a b c => ?_, σ z, fun a b c => ?_⟩
    · obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
      obtain ⟨c, rfl⟩ := σ.surjective c
      rw [← hσ, ← hσ, ha, hσ, hσ]
    · obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
      obtain ⟨c, rfl⟩ := σ.surjective c
      rw [← hσ, ← hσ, hz]
  have h1 := classes_mul_factorial_eq_sum_aut (n := n) Nil3 hinv
  rw [h1]
  have h1_aut : ∀ op ∈ Finset.univ.filter (Nil3 (n := n)), 1 ≤ (autSet op).card := fun op _ => by
    unfold autSet; rw [Finset.filter_congr_decidable]
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have hcard : labelledNil3 n = (Finset.univ.filter (Nil3 (n := n))).card := by
    simp [labelledNil3, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (F0_le_labelledNil3 hn).trans (by
    rw [hcard]
    exact (by simp : (Finset.univ.filter (Nil3 (n := n))).card =
      ∑ _op ∈ Finset.univ.filter (Nil3 (n := n)), 1).trans_le (Finset.sum_le_sum h1_aut))

/-- Subset of `maxIndepSet op` moved by a permutation `σ`. -/
noncomputable def movedA {N : ℕ} (op : Fin N → Fin N → Fin N) (σ : Equiv.Perm (Fin N)) :
    Finset (Fin N) := by
  classical exact (maxIndepSet op).filter fun x => σ x ≠ x

open scoped Classical in
/-- Tier-1 automorphism bound (`|movedA op σ| ≤ 600`): since every element outside
`movedA op σ ∪ B₀ ∪ B₁` lies in `A \ movedA op σ` and is fixed by `σ`, specifying `movedA op σ`
and `σ` on `movedA op σ ∪ B₀ ∪ B₁` gives at most `601 * N ^ (1200 + m₁ + q)` automorphisms. -/
private lemma card_autSmall_le {N : ℕ} (hN : 1 ≤ N) {op : Fin N → Fin N → Fin N} :
    let P := paramsOf op (maxIndepSet op)
    ((autSet op).filter fun σ => (movedA op σ).card ≤ 600).card ≤
      601 * N ^ (1200 + P.m₁ + P.q) := by
  intro P
  set A := maxIndepSet op; set B₀ := coreB0 op A; set B₁ := remB1 op A
  let SA := (autSet op).filter fun σ => (movedA op σ).card ≤ 600
  have hpart : SA.card ≤ ∑ t ∈ Finset.range 601,
      (SA.filter fun σ => (movedA op σ).card = t).card :=
    le_of_eq (Finset.card_eq_sum_card_fiberwise fun _ hσ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hσ).2))
  have hper : ∀ t ∈ Finset.range 601,
      (SA.filter fun σ => (movedA op σ).card = t).card ≤ N ^ (1200 + P.m₁ + P.q) := fun t ht => by
    have ht6 : t ≤ 600 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    set St := SA.filter fun σ => (movedA op σ).card = t
    refine (card_le_mul_of_key St (movedA op) (N ^ t) (N ^ (t + P.m₁ + P.q))
      (card_image_card_eq_le St _ t fun _ h => (Finset.mem_filter.mp h).2)
      fun σ₀ hσ₀ => ?_).trans ?_
    · set M := movedA op σ₀
      have hMc : M.card = t := (Finset.mem_filter.mp hσ₀).2
      let Dom := M ∪ B₀ ∪ B₁
      have hDom : Dom.card ≤ t + P.m₁ + P.q := by
        have u1 : Dom.card ≤ (M ∪ B₀).card + B₁.card := Finset.card_union_le (M ∪ B₀) B₁
        have u2 := Finset.card_union_le M B₀
        have e1 : B₀.card = P.m₁ := rfl; have e2 : B₁.card = P.q := rfl; omega
      refine (card_le_prod_of_palette (St.filter fun σ => movedA op σ = M) Dom
        (fun σ v => σ v) (fun _ => Finset.univ) (fun _ => N)
        (fun σ₁ h1 σ₂ h2 hag => ?_) (fun _ _ _ _ => Finset.mem_univ _)
        (fun _ _ => by simp)).trans
        (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hN hDom)
      refine Equiv.ext fun v => ?_
      by_cases hv : v ∈ Dom; · exact hag v hv
      have hvA : v ∈ A := by
        by_contra hnA
        by_cases hB : v ∈ B₀
        · exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ hB))
        · exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hnA, hB⟩))
      have hnvM : v ∉ M := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hf1 : σ₁ v = v := by
        have hm := (Finset.mem_filter.mp h1).2; rw [← hm] at hnvM
        unfold movedA at hnvM; rw [Finset.filter_congr_decidable] at hnvM
        by_contra hne; exact hnvM (Finset.mem_filter.mpr ⟨hvA, hne⟩)
      have hf2 : σ₂ v = v := by
        have hm := (Finset.mem_filter.mp h2).2; rw [← hm] at hnvM
        unfold movedA at hnvM; rw [Finset.filter_congr_decidable] at hnvM
        by_contra hne; exact hnvM (Finset.mem_filter.mpr ⟨hvA, hne⟩)
      rw [hf1, hf2]
    · rw [← pow_add]; exact Nat.pow_le_pow_right hN (by omega)
  rw [Finset.filter_congr_decidable]
  exact hpart.trans ((Finset.sum_le_sum hper).trans (by simp))

open scoped Classical in
/-- Tier-2 automorphism-rigidity fiber inequality (`|movedA op σ| > 600`, `P.g < 500`, `P.d < 10`):
on any `IsTightFiber`, avoiding the fixed `≤ 532`-element guard set `XR ∪ frameBdrR fr ∪ im yR`,
each large automorphism admits a `10`-element `σ`-independent subset `T ⊆ A` (`σ x ∉ T`), omitting
`T ×ˢ (A \ (XC ∪ frameBdrC fr))` (size `≥ 10 * (a - 530)`) from `A ×ˢ A` without circularity. -/
private lemma sum_autLarge_fiber_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams}
    (hm1 : 1 ≤ P.m₁) (hg_sm : P.g < 500) (hd_sm : P.d < 10) (ha_1k : 1000 ≤ N - P.m₁ - P.q)
    {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    {XR XC : Finset (Fin N)} {zstar : Fin N}
    (hFA : ∀ op ∈ F, maxIndepSet op = A)
    (htf : IsTightFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr XR XC zstar) :
    let a := N - P.m₁ - P.q
    let pL := P.m₁ + P.r₁ + P.wL + 1
    ∑ op ∈ F, ((autSet op).filter fun σ => 600 < (movedA op σ).card).card ≤
      N.factorial * N ^ 10 * pL ^ ((P.q - P.r₁) * a) * P.m₁ ^ (a ^ 2 - 10 * (a - 530)) := by
  classical
  intro a pL
  by_cases hFne : F.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]; simp
  obtain ⟨op₀, hop₀⟩ := hFne
  have hcf := htf.cf
  have hfr0 := (hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
  have hAc : A.card = a := hcf.cards.2.2.2.2.2.2.2.2
  let GuardR : Finset (Fin N) := XR ∪ frameBdrR fr ∪ Finset.univ.image fr.2.2.2.2.2.1
  let GuardC : Finset (Fin N) := XC ∪ frameBdrC fr
  have hGR_c : GuardR.card ≤ 532 := by
    have u1 : GuardR.card ≤ (XR ∪ frameBdrR fr).card +
        (Finset.univ.image fr.2.2.2.2.2.1).card :=
      Finset.card_union_le (XR ∪ frameBdrR fr) (Finset.univ.image fr.2.2.2.2.2.1)
    have u2 := Finset.card_union_le XR (frameBdrR fr)
    have c1 := htf.xr_card
    have c2 := card_frameBdrR_le hfr0
    have c3 : (Finset.univ.image fr.2.2.2.2.2.1).card ≤ P.d + 1 :=
      Finset.card_image_le.trans (by simp)
    have : P.r₁ ≤ P.g := by dsimp [SmallParams.g]; omega
    omega
  have hGC_c : GuardC.card ≤ 530 := by
    have u : GuardC.card ≤ XC.card + (frameBdrC fr).card :=
      Finset.card_union_le XC (frameBdrC fr)
    have c1 := htf.xc_card; have c2 := card_frameBdrC_le hfr0
    have : P.c₁ ≤ P.g := by dsimp [SmallParams.g]; omega
    omega
  -- For every `op ∈ F` and `σ ∈ autSet op` with `600 < |movedA op σ|`, extract `T ⊆ A \ GuardR`
  -- of size `10` with `∀ x ∈ T, σ x ∉ T`!
  let Tset (σ : Equiv.Perm (Fin N)) : Finset (Finset (Fin N)) :=
    ((A \ GuardR).powersetCard 10).filter fun T => ∀ x ∈ T, σ x ∉ T
  have hex_T : ∀ op ∈ F, ∀ σ ∈ autSet op, 600 < (movedA op σ).card → ∃ T ∈ Tset σ, True := by
    intro op hop σ _ hgt
    let M' := movedA op σ \ GuardR
    have hM'_sub : M' ⊆ A \ GuardR := Finset.sdiff_subset_sdiff
      (by unfold movedA; rw [Finset.filter_congr_decidable, hFA op hop]
          exact Finset.filter_subset _ _) (fun _ h => h)
    have hM'_c : 30 ≤ M'.card := by
      have : (movedA op σ).card - GuardR.card ≤ M'.card :=
        Finset.le_card_sdiff GuardR (movedA op σ)
      omega
    have hloop : ∀ x ∈ M', σ x ≠ x := fun x hx => by
      have hm := (Finset.mem_sdiff.mp hx).1
      unfold movedA at hm; rw [Finset.filter_congr_decidable] at hm
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨Z, hZM, hZc, hZi⟩ := exists_indep_one_ceil σ M' hloop
    obtain ⟨T, hTZ, hTc⟩ := Finset.exists_subset_card_eq (s := Z) (n := 10) (by omega)
    exact ⟨T, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hTZ.trans (hZM.trans hM'_sub), hTc⟩,
      fun x hx hxT => hZi x (hTZ hx) (hTZ hxT)⟩, trivial⟩
  -- For any fixed `σ` and `T ∈ Tset σ`, count `F_σ := {op ∈ F | σ ∈ autSet op}`!
  set Mfib := pL ^ ((P.q - P.r₁) * a) * P.m₁ ^ (a ^ 2 - 10 * (a - 530))
  have hfib_σT : ∀ (σ : Equiv.Perm (Fin N)) (T : Finset (Fin N)), T ∈ Tset σ →
      (F.filter fun op => σ ∈ autSet op).card ≤ Mfib := fun σ T hT => by
    rcases Finset.mem_filter.mp hT with ⟨hTpc, hTind⟩
    rcases Finset.mem_powersetCard.mp hTpc with ⟨hTsub, hTc⟩
    have hTA : T ⊆ A := hTsub.trans Finset.sdiff_subset
    have hTdisj : ∀ x ∈ T, x ∉ GuardR := fun x hx => (Finset.mem_sdiff.mp (hTsub hx)).2
    set Fσ := F.filter fun op => σ ∈ autSet op
    let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
    obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
    set B₁ := Aᶜ \ B₀
    refine (card_le_pow_mul_of_restrict Fσ ((B₁ \ R₁) ×ˢ A) encL (fun _ => PalL) pL _
      (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp hop).1 p.1
        (Finset.sdiff_subset (Finset.mem_product.mp hp).1) p.2 (Finset.mem_product.mp hp).2)
      (fun _ _ => hPalL_c) fun op₁ _ => ?_).trans
      (by rw [Finset.card_product, Finset.card_sdiff_of_subset hcf.subs.1,
          hcf.cards.2.1, hcf.cards.2.2.1, hAc])
    rw [Finset.filter_congr_decidable (s := Fσ)]
    set F₁ := Fσ.filter fun op => ∀ p ∈ (B₁ \ R₁) ×ˢ A, encL op p = encL op₁ p
    let Omit := T ×ˢ (A \ GuardC)
    let Kept := (A ×ˢ A) \ Omit
    have hOmit_sub : Omit ⊆ A ×ˢ A :=
      Finset.product_subset_product hTA Finset.sdiff_subset
    have hKept_le : Kept.card ≤ a ^ 2 - 10 * (a - 530) := by
      rw [Finset.card_sdiff_of_subset hOmit_sub, Finset.card_product, Finset.card_product,
        hAc, hTc, sq]
      have : a - 530 ≤ (A \ GuardC).card := by
        have := Finset.le_card_sdiff GuardC A; omega
      have hm := Nat.mul_le_mul_left 10 this; omega
    refine (card_le_prod_of_palette F₁ Kept (fun op p => op p.1 p.2) (fun _ => B₀) (fun _ => P.m₁)
      (fun x hx y hy hag => ?_)
      (fun op hop p hp => (hcf.mem op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1).2.2.1
        ▸ Finset.mem_image.mpr ⟨p, Finset.sdiff_subset hp, rfl⟩)
      (fun _ _ => hcf.cards.1.le)).trans
      (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hm1 hKept_le)
    -- Zero-circularity 8-step uniqueness `x = y`!
    rcases Finset.mem_filter.mp hx with ⟨hxσ, hxL⟩
    rcases Finset.mem_filter.mp hy with ⟨hyσ, hyL⟩
    rcases Finset.mem_filter.mp hxσ with ⟨hxF, hxaut⟩
    rcases Finset.mem_filter.mp hyσ with ⟨hyF, hyaut⟩
    unfold autSet at hxaut hyaut; rw [Finset.filter_congr_decidable] at hxaut hyaut
    have hσx := (Finset.mem_filter.mp hxaut).2
    have hσy := (Finset.mem_filter.mp hyaut).2
    have hsx := hcf.mem x hxF; have hsy := hcf.mem y hyF
    obtain ⟨hB1B0, hB0B1, hB1B1, hAB1_nc, hside⟩ := hcf.agree x hxF y hyF
    have hkept : ∀ u ∈ A, ∀ v ∈ A, (u, v) ∉ Omit → x u v = y u v := fun u hu v hv hno =>
      hag (u, v) (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hno⟩)
    -- (1) `(B₁ \ R₁) × A`
    have hB1A_nr : ∀ u ∈ B₁ \ R₁, ∀ v ∈ A, x u v = y u v := fun u hu v hv =>
      eq_of_encL ((hxL (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)).trans
        (hyL (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)).symm)
    -- (2) `frameBdr A fr`, hence `A × B₀` and `B₀ × A`!
    have hbdr : ∀ p ∈ frameBdr A fr, x p.1 p.2 = y p.1 p.2 := fun p hp => by
      rcases Finset.mem_union.mp hp with h | h <;> rcases Finset.mem_product.mp h with ⟨h1, h2⟩
      · have h1A : p.1 ∈ A := (Finset.union_subset hfr0.1 fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr0.2.2.2.2.2.1 i).2.1) h1
        exact hkept p.1 h1A p.2 h2 fun ho => hTdisj p.1 (Finset.mem_product.mp ho).1
          (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · have h2A : p.2 ∈ A := (Finset.union_subset (fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr0.2.2.2.2.1 i).1) hfr0.2.2.1) h2
        exact hkept p.1 h1 p.2 h2A fun ho =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).2).2 (Finset.mem_union_right _ h2)
    obtain ⟨hAB0, hBA0, _⟩ := ab0_eq_and_cell hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
      hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2 hside hbdr
    -- (3) Full `B₁ × A` (using `XR ⊆ GuardR`, so `XR ×ˢ A` is outside `Omit`!)
    have hB1A : ∀ u ∈ B₁, ∀ v ∈ A, x u v = y u v := fun u hu v hv => by
      by_cases hR : u ∈ R₁
      · obtain ⟨w, hw, z, hz, ex, ey⟩ := htf.xr_wit x hxF y hyF u hR
        have hzA := htf.xr_sub hz
        have ezv : x z v = y z v := hkept z hzA v hv fun ho =>
          hTdisj z (Finset.mem_product.mp ho).1
            (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
        have hzvB : y z v ∈ B₀ := hsy.2.2.1 ▸ Finset.mem_image.mpr
          ⟨(z, v), Finset.mem_product.mpr ⟨hzA, hv⟩, rfl⟩
        calc x u v = x (x w z) v := by rw [← ex]
          _ = x w (x z v) := hsx.1 w z v
          _ = y w (y z v) := by rw [ezv]; exact hB1B0 w hw _ hzvB
          _ = y (y w z) v := (hsy.1 w z v).symm
          _ = y u v := by rw [ey]
      · exact hB1A_nr u (Finset.mem_sdiff.mpr ⟨hu, hR⟩) v hv
    -- (4) Full `A × B₁` (using `XC ⊆ GuardC`, so `A ×ˢ XC` is outside `Omit`!)
    have hAB1 : ∀ u ∈ A, ∀ v ∈ B₁, x u v = y u v := fun u hu v hv => by
      by_cases hC : v ∈ C₁
      · obtain ⟨w, hw, z, hz, ex, ey⟩ := htf.xc_wit x hxF y hyF v hC
        have hzA := htf.xc_sub hz
        have euz : x u z = y u z := hkept u hu z hzA fun ho =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).2).2 (Finset.mem_union_left _ hz)
        have huzB : y u z ∈ B₀ := hsy.2.2.1 ▸ Finset.mem_image.mpr
          ⟨(u, z), Finset.mem_product.mpr ⟨hu, hzA⟩, rfl⟩
        calc x u v = x u (x z w) := by rw [← ex]
          _ = x (x u z) w := (hsx.1 u z w).symm
          _ = y (y u z) w := by rw [euz]; exact hB0B1 _ huzB w hw
          _ = y u (y z w) := hsy.1 u z w
          _ = y u v := by rw [ey]
      · exact hAB1_nc u hu v (Finset.mem_sdiff.mpr ⟨hv, hC⟩)
    -- Helper: for any `u ∈ A \ T` and ANY `t : Fin N`, `x u t = y u t`!
    have hrow_notT : ∀ u ∈ A, u ∉ T → ∀ t : Fin N, x u t = y u t := fun u hu hunT t => by
      by_cases htA : t ∈ A
      · exact hkept u hu t htA fun ho => hunT (Finset.mem_product.mp ho).1
      · by_cases htB : t ∈ B₀; · exact hAB0 u hu t htB
        · exact hAB1 u hu t (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htA, htB⟩)
    -- (5) `B₀ × B₀` (using `d0_act` with `u₀ ∈ A \ T` if `d = 0`, or `yR i ∉ T` if `d ≥ 1`!)
    have hB0B0 : ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, x b₁ b₂ = y b₁ b₂ := fun b₁ hb₁ b₂ hb₂ => by
      by_cases hd0 : P.d = 0
      · obtain ⟨u₀, hu₀⟩ : (A \ T).Nonempty := Finset.card_pos.mp (by
          have := Finset.le_card_sdiff T A; omega)
        rcases Finset.mem_sdiff.mp hu₀ with ⟨huA, hunT⟩
        rw [(htf.d0_act hd0 x hxF).2.2 b₁ hb₁ b₂ hb₂ u₀ huA,
          (htf.d0_act hd0 y hyF).2.2 b₁ hb₁ b₂ hb₂ u₀ huA]
        exact hrow_notT u₀ huA hunT zstar
      · rcases hfx : hsx.2.2.2.2.2.2.2.2.2 with ⟨_, _, hSRA, _, _, hbRx, _, _, hcovRx, hsepRx, _⟩
        rcases hfy : hsy.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, hbRy, _, _, _, hsepRy, _⟩
        set SR := fr.2.1; set yR := fr.2.2.2.2.2.1
        set zR := fr.2.2.2.2.2.2.1; set bR := fr.2.2.2.2.2.2.2
        obtain ⟨i, hi⟩ := hcovRx b₁ (hsx.2.2.1.symm ▸ hb₁)
        have hbi : bR i ∈ B₀ := hsx.2.2.1 ▸ (hbRx i).2.2.2
        have hiy : ∀ s ∈ SR, y b₁ s = y (bR i) s := fun s hs =>
          (hBA0 b₁ hb₁ s (hSRA hs)).symm.trans ((hi s hs).trans (hBA0 (bR i) hbi s (hSRA hs)))
        have hyRnT : yR i ∉ T := fun h => hTdisj (yR i) h
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have h1 : x b₁ b₂ = x (bR i) b₂ := by
          rcases Finset.mem_image.mp (hsx.2.2.1.symm ▸ hb₂) with ⟨⟨w₁, w₂⟩, hw, rfl⟩
          rw [← hsx.1, hsepRx b₁ (hsx.2.2.1.symm ▸ hb₁) (bR i) (hbRx i).2.2.2 hi w₁
            (Finset.mem_product.mp hw).1, hsx.1]
        have h2 : y b₁ b₂ = y (bR i) b₂ := by
          rcases Finset.mem_image.mp (hsy.2.2.1.symm ▸ hb₂) with ⟨⟨w₁, w₂⟩, hw, rfl⟩
          rw [← hsy.1, hsepRy b₁ (hsy.2.2.1.symm ▸ hb₁) (bR i) (hbRy i).2.2.2 hiy w₁
            (Finset.mem_product.mp hw).1, hsy.1]
        rw [h1, (hbRx i).2.2.1, hsx.1, h2, (hbRy i).2.2.1, hsy.1,
          hAB0 (zR i) (hbRx i).2.1 b₂ hb₂]
        exact hrow_notT (yR i) (hbRx i).1 hyRnT (y (zR i) b₂)
    -- (6) Therefore `x u v = y u v` for EVERY `(u, v)` with `u ∉ T`!
    have hnotT : ∀ u v : Fin N, u ∉ T → x u v = y u v := fun u v hunT => by
      by_cases huA : u ∈ A; · exact hrow_notT u huA hunT v
      by_cases huB : u ∈ B₀
      · by_cases hvA : v ∈ A; · exact hBA0 u huB v hvA
        by_cases hvB : v ∈ B₀; · exact hB0B0 u huB v hvB
        exact hB0B1 u huB v (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvA, hvB⟩)
      · have hu1 : u ∈ B₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huA, huB⟩
        by_cases hvA : v ∈ A; · exact hB1A u hu1 v hvA
        by_cases hvB : v ∈ B₀; · exact hB1B0 u hu1 v hvB
        exact hB1B1 u hu1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvA, hvB⟩)
    -- (7) For `u ∈ T`, `σ u ∉ T`, so `σ (x u v) = x (σ u) (σ v) = y (σ u) (σ v) = σ (y u v)`.
    funext u v
    by_cases huT : u ∈ T
    · exact σ.injective ((hσx u v).trans ((hnotT (σ u) (σ v) (hTind u huT)).trans (hσy u v).symm))
    · exact hnotT u v huT
  -- Double-count `∑ op ∈ F, |autLarge op| ≤ ∑ σ, ∑ T ∈ Tset σ, |F_σ| ≤ N! * N^10 * Mfib`!
  have hstep1 : ∑ op ∈ F, ((autSet op).filter fun σ => 600 < (movedA op σ).card).card =
      ∑ σ : Equiv.Perm (Fin N),
        (F.filter fun op => σ ∈ autSet op ∧ 600 < (movedA op σ).card).card := by
    have he : ∀ op ∈ F, ((autSet op).filter fun σ => 600 < (movedA op σ).card).card =
        ∑ σ : Equiv.Perm (Fin N),
          (if σ ∈ autSet op ∧ 600 < (movedA op σ).card then (1 : ℕ) else 0) := fun op _ => by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_congr rfl he, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hstep2 : ∀ σ : Equiv.Perm (Fin N),
      (F.filter fun op => σ ∈ autSet op ∧ 600 < (movedA op σ).card).card ≤
        N ^ 10 * Mfib := fun σ => by
    set G := F.filter fun op => σ ∈ autSet op ∧ 600 < (movedA op σ).card
    rcases Finset.eq_empty_or_nonempty G with h0 | ⟨opw, hopw⟩
    · rw [h0, Finset.card_empty]; exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hopw with ⟨hFw, haw, hgtw⟩
      obtain ⟨Tw, hTw, _⟩ := hex_T opw hFw σ haw hgtw
      have hG : G.card ≤ Mfib := (Finset.card_le_card fun op h =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩).trans
        (hfib_σT σ Tw hTw)
      exact hG.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 10 N hN))
  have hstep3 : ∑ _σ : Equiv.Perm (Fin N), N ^ 10 * Mfib = N.factorial * N ^ 10 * Mfib := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
  exact (hstep1.trans_le ((Finset.sum_le_sum fun σ _ => hstep2 σ).trans hstep3.le)).trans
    (le_of_eq (by dsimp only [Mfib]; ring))

/-- Master weighted automorphism bound: for all sufficiently large `N`,
`∑ op ∈ nonNil3Semigroups N, (autSet op).card ≤ exp(-(1 / 3) * N) * F0 N`! -/
theorem eventually_sum_aut_nonNil3_le : ∀ᶠ N : ℕ in atTop,
    ((∑ op ∈ nonNil3Semigroups N, (autSet op).card : ℕ) : ℝ) ≤
      Real.exp (-(1 / 3) * (N : ℝ)) * (F0 N : ℝ) := by
  filter_upwards [eventually_card_nonNil3_split,
    tendsto_log_nat.eventually_gt_atTop (100000 * (Mth : ℝ)),
    tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40000)),
    (tendsto_pow_log_div_nat 4).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hsplit hL hrat hL4
  classical
  set L := Real.log (N : ℝ)
  have hM1 : (1 : ℝ) ≤ (Mth : ℝ) := Nat.one_le_cast.mpr Mth_pos
  have hL1 : 100000 ≤ L := by nlinarith only [hL, hM1]
  have hLpos : 0 < L := by linarith only [hL1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [L] at hL1; linarith
    · exact Nat.cast_pos.mpr h
  have hNL4 : L ^ 4 ≤ (N : ℝ) := by linarith [(div_lt_iff₀ hNpos).mp hL4]
  have h10kL2 : 10000 * L ^ 2 ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    linarith only [mul_le_mul_of_nonneg_right t1 (sq_nonneg L), hNL4,
      show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hN100k : (100000 : ℝ) ≤ (N : ℝ) := by nlinarith only [h10kL2, hL1]
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hF0p : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos hN2)
  have hfac_le : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * L) := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (le_of_eq (by
      rw [← Real.exp_log (pow_pos hNpos N), Real.log_pow]))
  have haut_fac : ∀ op : Fin N → Fin N → Fin N, (autSet op).card ≤ N.factorial := fun op =>
    (Finset.card_le_univ _).trans (by rw [Fintype.card_perm, Fintype.card_fin])
  let Snc := (nonNil3Semigroups N).filter fun op => ¬ IsCritWindow N op
  let Scrit := (nonNil3Semigroups N).filter fun op => IsCritWindow N op
  -- Piece 1: outside `IsCritWindow N`, `∑ |autSet| ≤ |Snc| * N! ≤ exp(-(1/4) N L) F0 ≤ exp(-N) F0`!
  have hP1 : ((∑ op ∈ Snc, (autSet op).card : ℕ) : ℝ) ≤ Real.exp (-(N : ℝ)) * (F0 N : ℝ) := by
    have h1 : (∑ op ∈ Snc, (autSet op).card : ℕ) ≤ Snc.card * N.factorial :=
      (Finset.sum_le_sum fun op _ => haut_fac op).trans (by simp)
    have hs1 := hsplit.1; rw [Finset.filter_congr_decidable] at hs1
    calc ((∑ op ∈ Snc, (autSet op).card : ℕ) : ℝ)
        ≤ (Snc.card : ℝ) * (N.factorial : ℝ) := by exact_mod_cast h1
      _ ≤ (Real.exp (-(5 / 4) * (N : ℝ) * L) * (F0 N : ℝ)) * Real.exp ((N : ℝ) * L) :=
          mul_le_mul hs1 hfac_le (by positivity) (by positivity)
      _ = Real.exp (-(1 / 4) * (N : ℝ) * L) * (F0 N : ℝ) := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(N : ℝ)) * (F0 N : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (by nlinarith only [mul_le_mul_of_nonneg_left hL1 hNpos.le])) hF0p.le
  -- Piece 2: `Scrit` with `|movedA op σ| ≤ 600` (`≤ exp(-0.44 N) * F0 N`).
  let wSm (op : Fin N → Fin N → Fin N) : ℕ :=
    ((autSet op).filter fun σ => (movedA op σ).card ≤ 600).card
  let wLg (op : Fin N → Fin N → Fin N) : ℕ :=
    ((autSet op).filter fun σ => 600 < (movedA op σ).card).card
  have hP2 : ((∑ op ∈ Scrit, wSm op : ℕ) : ℝ) ≤ Real.exp (-(2 / 5) * (N : ℝ)) * (F0 N : ℝ) := by
    have hper : ∀ op ∈ Scrit, ((wSm op : ℕ) : ℝ) ≤ Real.exp (56 / 100 * (N : ℝ)) := fun op hop => by
      rcases (Finset.mem_filter.mp hop).2 with ⟨_, _, hm_hi, _, hq2⟩
      set P := paramsOf op (maxIndepSet op)
      have hc := card_autSmall_le hN1 (op := op); dsimp only at hc
      rw [Finset.filter_congr_decidable] at hc
      refine (Nat.cast_le.mpr hc).trans ?_
      rw [← Real.log_le_iff_le_exp (by positivity)]; push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hl6 : Real.log 601 ≤ 10 := by
        have : (601 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        refine (Real.log_le_log (by norm_num) this).trans ?_
        rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      have hmL : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_hi
      have hqL : (P.q : ℝ) * L ≤ 2 * L ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hq2 hLpos.le]
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd]; push_cast
      nlinarith only [hl6, hmL, hqL, h10kL2, hL1]
    have hs2 := hsplit.2; rw [Finset.filter_congr_decidable] at hs2
    rw [Nat.cast_sum]
    calc ∑ op ∈ Scrit, ((wSm op : ℕ) : ℝ)
        ≤ ∑ _op ∈ Scrit, Real.exp (56 / 100 * (N : ℝ)) := Finset.sum_le_sum hper
      _ = (Scrit.card : ℝ) * Real.exp (56 / 100 * (N : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (Real.exp (-(N : ℝ)) * (F0 N : ℝ)) * Real.exp (56 / 100 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hs2 (Real.exp_pos _).le
      _ = Real.exp (-(44 / 100) * (N : ℝ)) * (F0 N : ℝ) := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(2 / 5) * (N : ℝ)) * (F0 N : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hNpos])) hF0p.le
  -- Piece 3: `Scrit` with `|movedA op σ| > 600` (`g ≥ 500 ∨ d ≥ 10` vs `g < 500 ∧ d < 10`).
  have hP3 : ((∑ op ∈ Scrit, wLg op : ℕ) : ℝ) ≤ Real.exp (-(N : ℝ)) * (F0 N : ℝ) := by
    have hperP : ∀ P : SmallParams,
        ((∑ op ∈ Scrit.filter (fun op => paramsOf op (maxIndepSet op) = P), wLg op : ℕ) : ℝ) ≤
          Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ) := fun P => by
      set TP := Scrit.filter fun op => paramsOf op (maxIndepSet op) = P
      by_cases hne : TP.card = 0
      · rw [Finset.card_eq_zero.mp hne, Finset.sum_empty, Nat.cast_zero]; positivity
      obtain ⟨op_w, hop_w⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rcases Finset.mem_filter.mp hop_w with ⟨hCw, hp_w⟩
      rcases Finset.mem_filter.mp hCw with ⟨hnn_w, hsm_w, hm_lo, hm_hi, hq1, hq2⟩
      rw [hp_w] at hm_lo hm_hi hq1 hq2
      have hTP_props : ∀ op ∈ TP, Assoc op ∧ IsMulIndep op (maxIndepSet op) ∧
          (maxIndepSet op).Nonempty ∧ paramsOf op (maxIndepSet op) = P ∧
          Dε * (P.m₁ + P.q) ≤ N ∧ P.r₁ ≤ P.q ∧ P.c₁ ≤ P.q := fun op hop => by
        rcases Finset.mem_filter.mp hop with ⟨hc, hp⟩
        rcases Finset.mem_filter.mp hc with ⟨hnn, hsm⟩
        have ha : Assoc op := (Finset.mem_filter.mp (Finset.mem_filter.mp hnn).1).2
        have hi : IsMulIndep op (maxIndepSet op) := (maxIndepSet_spec op).1
        have hcp := card_partition_smallM hi
        have hdm : Dε * (P.m₁ + P.q) ≤ N := by
          have e1 : (coreB0 op (maxIndepSet op)).card = P.m₁ := congr_arg SmallParams.m₁ hp
          have e2 : (remB1 op (maxIndepSet op)).card = P.q := congr_arg SmallParams.q hp
          have h1 : Dε * (maxIndepSet op).card + Dε * (P.m₁ + P.q) = Dε * N := by
            rw [← mul_add, show (maxIndepSet op).card + (P.m₁ + P.q) = N by omega]
          have h2 : (Dε - 1) * N + N = Dε * N := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left N Dε_pos')]
          have h3 : (Dε - 1) * N ≤ Dε * (maxIndepSet op).card := (maxIndepSet_spec op).2 ▸ hsm.1
          omega
        have hlt : P.m₁ + P.q < N := by
          have : 2 ≤ Dε := by
            exact_mod_cast (show (2 : ℝ) ≤ (Dε : ℝ) by linarith [thousand_le_Dε])
          nlinarith
        have e1 : (coreB0 op (maxIndepSet op)).card = P.m₁ := congr_arg SmallParams.m₁ hp
        have e2 : (remB1 op (maxIndepSet op)).card = P.q := congr_arg SmallParams.q hp
        have hr1 : P.r₁ ≤ P.q := by rw [← hp]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hc1 : P.c₁ ≤ P.q := by
          rw [← hp]; dsimp only [paramsOf, setC1]
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
            (le_of_eq (congr_arg Finset.card (remB1_flipOp op (maxIndepSet op))))
        exact ⟨ha, hi, Finset.card_pos.mp (by omega), hp, hdm, hr1, hc1⟩
      obtain ⟨_, _, _, _, hdm, hr1_q, hc1_q⟩ := hTP_props op_w hop_w
      by_cases hgd_big : 500 ≤ P.g ∨ 10 ≤ P.d
      · -- Subcase 3a (`g ≥ 500 ∨ d ≥ 10`): `card_peak_smallq_gd_le` saves `≥ 6.25 * N * L`!
        have hsum_f : (∑ op ∈ TP, wLg op : ℕ) ≤ TP.card * N.factorial :=
          (Finset.sum_le_sum fun op _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans
            (haut_fac op)).trans (by simp)
        have hcard := card_peak_smallq_gd_le hL.le hNL4 hrat P hdm hm_lo hm_hi hq1
          (by linarith only [hq2, hLpos]) (by omega) TP fun op h => by
            have s := hTP_props op h; exact ⟨s.1, s.2.1, s.2.2.2.1⟩
        dsimp only at hcard
        have hgd6 : (6 : ℝ) ≤ 1 / 80 * (P.g : ℝ) + (P.d : ℝ) := by
          rcases hgd_big with h | h
          · have : (500 : ℝ) ≤ (P.g : ℝ) := by exact_mod_cast h
            linarith only [this, Nat.cast_nonneg (α := ℝ) P.d]
          · have : (10 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast h
            linarith only [this, Nat.cast_nonneg (α := ℝ) P.g]
        calc ((∑ op ∈ TP, wLg op : ℕ) : ℝ)
            ≤ (TP.card : ℝ) * (N.factorial : ℝ) := by exact_mod_cast hsum_f
          _ ≤ (Real.exp (112 / 100 * (P.q : ℝ) * (N : ℝ) -
                (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * (N : ℝ) * L) * (F0 N : ℝ)) *
              Real.exp ((N : ℝ) * L) := mul_le_mul hcard hfac_le (by positivity) (by positivity)
          _ = Real.exp (112 / 100 * (P.q : ℝ) * (N : ℝ) + (N : ℝ) * L -
                (1 / 80 * (P.g : ℝ) + (P.d : ℝ)) * (N : ℝ) * L) * (F0 N : ℝ) := by
              rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ) := by
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hF0p.le
              have m1 := mul_le_mul_of_nonneg_right hq2 hNpos.le
              have m2 := mul_le_mul_of_nonneg_right hgd6 (mul_nonneg hNpos.le hLpos.le)
              linarith only [m1, m2, mul_nonneg hNpos.le hLpos.le,
                show 2 * L * (N : ℝ) = 2 * ((N : ℝ) * L) by ring]
      · -- Subcase 3b (`g < 500 ∧ d < 10`): `sum_autLarge_fiber_le` saves `≥ 9 N L` vs `3.5 N L`.
        push Not at hgd_big; rcases hgd_big with ⟨hg_sm, hd_sm⟩
        have hm1 : 1 ≤ P.m₁ := by
          exact_mod_cast (show (1 : ℝ) ≤ (P.m₁ : ℝ) from
            le_trans (by rw [le_div_iff₀ hLpos]; nlinarith only [h10kL2, hL1]) hm_lo)
        have hmq_6 : (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / 1000000 :=
          (show (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ) by
            rw [le_div_iff₀ (Nat.cast_pos.mpr Dε_pos')]
            exact_mod_cast (by linarith only [hdm] : (P.m₁ + P.q) * Dε ≤ N)).trans
          (div_le_div_of_nonneg_left hNpos.le (by norm_num) million_le_Dε)
        have hm1_N : P.m₁ < N := by
          exact_mod_cast (show (P.m₁ : ℝ) < (N : ℝ) by
            linarith only [hmq_6, Nat.cast_nonneg (α := ℝ) P.q, hNpos])
        set a := N - P.m₁ - P.q
        have ha_eq : (a : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ) := by
          have hle : P.m₁ + P.q ≤ N := by
            exact_mod_cast (show (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) by
              linarith only [hmq_6, hNpos])
          rw [show a = N - (P.m₁ + P.q) by omega, Nat.cast_sub hle]; push_cast; ring
        have ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ) := by linarith only [ha_eq, hmq_6, hNpos]
        have ha_le : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        have ha_1k : 1000 ≤ a := by
          exact_mod_cast (show (1000 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN100k])
        set pL := P.m₁ + P.r₁ + P.wL + 1
        have hsum_nat : ∑ op ∈ TP, wLg op ≤ commonMulTight N P *
            (N.factorial * N ^ 10 * pL ^ ((P.q - P.r₁) * a) * P.m₁ ^ (a ^ 2 - 10 * (a - 530))) :=
          sum_le_commonMulTight_mul hN1 P TP wLg
            (fun op h => by have s := hTP_props op h; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩) _
            fun F _ _ _ _ _ _ _ _ _ _ _ _ _ hFA htf => by
              have h0 := sum_autLarge_fiber_le hN1 hm1 hg_sm hd_sm ha_1k hFA htf
              refine le_trans (Finset.sum_le_sum fun op _ => ?_) h0
              dsimp only [wLg]; rw [Finset.filter_congr_decidable]
        have hsub : 10 * (a - 530) ≤ a ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
        have hcm_p : (0 : ℝ) < (commonMulTight N P : ℝ) :=
          Nat.cast_pos.mpr (commonMulTight_pos hm1 hm1_N.le)
        have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
        have hpLp : (0 : ℝ) < (pL : ℝ) := Nat.cast_pos.mpr (by dsimp [pL]; omega)
        have hfacp : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
        have hrhs_p : (0 : ℝ) < ((commonMulTight N P * (N.factorial * N ^ 10 *
            pL ^ ((P.q - P.r₁) * a) * P.m₁ ^ (a ^ 2 - 10 * (a - 530))) : ℕ) : ℝ) := by
          push_cast
          exact mul_pos hcm_p (mul_pos (mul_pos (mul_pos hfacp (pow_pos hNpos _))
            (pow_pos hpLp _)) (pow_pos hm1p _))
        have hlog_goal : Real.log (((commonMulTight N P * (N.factorial * N ^ 10 *
              pL ^ ((P.q - P.r₁) * a) * P.m₁ ^ (a ^ 2 - 10 * (a - 530))) : ℕ) : ℝ)) ≤
            -2 * (N : ℝ) * L + Real.log (F0 N : ℝ) := by
          have hbase := log_tight_common_le P hNpos hL1 hNL4 hrat hm1 hm1_N hr1_q hc1_q hm_lo hm_hi
            ha_eq ha_le (by linarith only [hmq_6, Nat.cast_nonneg (α := ℝ) P.m₁, hNpos])
          have hlogm_ge : 95 / 100 * L ≤ Real.log (P.m₁ : ℝ) := by
            have h1 : (N : ℝ) / (3 * L) ≤ (P.m₁ : ℝ) := le_trans
              (by rw [div_le_div_iff₀ (by positivity) hLpos]; nlinarith only [hNpos, hLpos]) hm_lo
            refine le_trans ?_ (Real.log_le_log (by positivity) h1)
            rw [Real.log_div hNpos.ne' (by positivity),
              show 3 * L = (3 / 2) * (2 * L) by ring, Real.log_mul (by norm_num) (by positivity)]
            have h2 : Real.log (2 * L) < 1 / 40000 * L := (div_lt_iff₀ hLpos).mp hrat
            have h3 : Real.log (3 / 2 : ℝ) ≤ 1 :=
              (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            have hd : Real.log (N : ℝ) = L := rfl; linarith only [hd, h2, h3, hL1]
          have hsav : 9 * (N : ℝ) * L ≤ ((10 * (a - 530) : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) := by
            have r1 : 98 / 10 * (N : ℝ) ≤ ((10 * (a - 530) : ℕ) : ℝ) := by
              push_cast; rw [Nat.cast_sub (by omega : 530 ≤ a)]; push_cast
              linarith only [ha_ge, hN100k]
            linarith only [mul_le_mul r1 hlogm_ge (mul_nonneg (by norm_num) hLpos.le)
                (Nat.cast_nonneg _),
              mul_nonneg hNpos.le hLpos.le,
              show 98 / 10 * (N : ℝ) * (95 / 100 * L) = 931 / 100 * ((N : ℝ) * L) by ring]
          have hlog_fac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * L :=
            (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.factorial_pos N))).mpr hfac_le
          have heq : Real.log (((commonMulTight N P *
              (N.factorial * N ^ 10 * pL ^ ((P.q - P.r₁) * a) *
              P.m₁ ^ (a ^ 2 - 10 * (a - 530))) : ℕ) : ℝ)) =
              Real.log ((commonMulTight N P : ℝ) *
                (pL : ℝ) ^ ((P.q - P.r₁) * a) * (P.m₁ : ℝ) ^ (a ^ 2)) +
              Real.log (N.factorial : ℝ) + 10 * L -
              ((10 * (a - 530) : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) := by
            have hp1 : (0 : ℝ) < (N : ℝ) ^ 10 := pow_pos hNpos _
            have hp2 : (0 : ℝ) < (pL : ℝ) ^ ((P.q - P.r₁) * a) := pow_pos hpLp _
            have hp3 : (0 : ℝ) < (P.m₁ : ℝ) ^ (a ^ 2 - 10 * (a - 530)) := pow_pos hm1p _
            have hp4 : (0 : ℝ) < (P.m₁ : ℝ) ^ (a ^ 2) := pow_pos hm1p _
            push_cast
            rw [Real.log_mul hcm_p.ne' (mul_pos (mul_pos (mul_pos hfacp hp1) hp2) hp3).ne',
              Real.log_mul (mul_pos (mul_pos hfacp hp1) hp2).ne' hp3.ne',
              Real.log_mul (mul_pos hfacp hp1).ne' hp2.ne',
              Real.log_mul hfacp.ne' hp1.ne',
              Real.log_mul (mul_pos hcm_p hp2).ne' hp4.ne',
              Real.log_mul hcm_p.ne' hp2.ne']
            simp only [Real.log_pow]; rw [Nat.cast_sub hsub]; push_cast
            have hd : Real.log (N : ℝ) = L := rfl; rw [hd]; ring
          rw [heq]
          have hov : 1 / 1000 * (N : ℝ) + 11 / 10 * (P.q : ℝ) * (N : ℝ) +
              (20 * (P.q : ℝ) + 3 * (P.g : ℝ) + 10 * (P.q : ℝ) * (P.g : ℝ)) * L +
              (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) + 10 * L ≤
              5 / 2 * (N : ℝ) * L := by
            have hg5 : (P.g : ℝ) ≤ 500 := by exact_mod_cast hg_sm.le
            have hd10 : (P.d : ℝ) ≤ 10 := by exact_mod_cast hd_sm.le
            have hd_c : (if P.d = 0 then 2 * L else 332 / 100 * (P.d : ℝ) * (N : ℝ)) ≤
                40 * (N : ℝ) := by
              split_ifs
              · nlinarith only [h10kL2, hL1]
              · nlinarith only [mul_le_mul_of_nonneg_right hd10 hNpos.le]
            have m1 := mul_le_mul_of_nonneg_right hq2 hNpos.le
            have m2 := mul_le_mul_of_nonneg_left hL1 hNpos.le
            have m3 : (P.q : ℝ) * (P.g : ℝ) * L ≤ 1000 * L ^ 2 := by
              have t : (P.q : ℝ) * (P.g : ℝ) ≤ 1000 * L := by
                nlinarith only [hq2, hg5, hLpos, Nat.cast_nonneg (α := ℝ) P.q]
              nlinarith only [mul_le_mul_of_nonneg_right t hLpos.le]
            nlinarith only [hd_c, m1, m2, m3, hg5, hq2, h10kL2, hL1, hNpos]
          have hrc_nn : 0 ≤ ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * (a : ℝ) * Real.log (P.m₁ : ℝ) :=
            mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)) (by linarith only [hlogm_ge, hLpos])
          linarith only [hbase, hlog_fac, hsav, hov, hrc_nn, mul_nonneg hNpos.le hLpos.le]
        exact (Nat.cast_le.mpr hsum_nat).trans (((Real.log_le_iff_le_exp hrhs_p).mp
          hlog_goal).trans (le_of_eq (by rw [Real.exp_add, Real.exp_log hF0p])))
    -- Sum `hperP` over `≤ (N + 1) ^ 9` tuples!
    have hfib_sum : ∑ op ∈ Scrit, wLg op =
        ∑ P ∈ Scrit.image (fun op => paramsOf op (maxIndepSet op)),
          ∑ op ∈ Scrit.filter (fun op => paramsOf op (maxIndepSet op) = P), wLg op :=
      (Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) _).symm
    have himg : (Scrit.image fun op => paramsOf op (maxIndepSet op)).card ≤ (N + 1) ^ 9 :=
      card_smallParams_image_le Scrit _ fun op _ => by
        have hle : ∀ s : Finset (Fin N), s.card ≤ N := fun s =>
          (Finset.card_le_univ s).trans (by simp)
        exact ⟨hle _, hle _, hle _, hle _, hle _, hle _, hle _, hle _,
          (Nat.sub_le _ _).trans (max_le (Finset.card_image_le.trans (hle _))
            (Finset.card_image_le.trans (hle _)))⟩
    have hpoly : ((N + 1 : ℝ) ^ 9) ≤ Real.exp ((N : ℝ) * L) := by
      have : (N + 1 : ℝ) ^ 9 ≤ (N : ℝ) ^ (18 : ℕ) := by
        rw [show (18 : ℕ) = 2 * 9 by norm_num, pow_mul]
        exact pow_le_pow_left₀ (by linarith only [hNpos] : (0 : ℝ) ≤ (N : ℝ) + 1)
          (show (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 by nlinarith only [hN100k]) 9
      refine this.trans ?_
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      have hd : Real.log (N : ℝ) = L := rfl
      rw [hd]; push_cast; nlinarith only [hN100k, hLpos]
    rw [hfib_sum, Nat.cast_sum]
    calc _ ≤ ∑ _P ∈ Scrit.image (fun op => paramsOf op (maxIndepSet op)),
            (Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ)) := Finset.sum_le_sum fun P _ => hperP P
      _ ≤ ((N + 1 : ℝ) ^ 9) * (Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast himg) (by positivity)
      _ ≤ Real.exp ((N : ℝ) * L) * (Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = Real.exp (-((N : ℝ) * L)) * (F0 N : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(N : ℝ)) * (F0 N : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (by nlinarith only [mul_le_mul_of_nonneg_left hL1 hNpos.le])) hF0p.le
  -- Combine Pieces 1, 2, 3: `(2 * exp(-N) + exp(-2/5 N)) ≤ exp(-1/3 N)`!
  have htotal_eq : ∑ op ∈ nonNil3Semigroups N, (autSet op).card =
      (∑ op ∈ Snc, (autSet op).card) + (∑ op ∈ Scrit, wSm op) + (∑ op ∈ Scrit, wLg op) := by
    have h1 : ∑ op ∈ nonNil3Semigroups N, (autSet op).card =
        (∑ op ∈ Scrit, (autSet op).card) + (∑ op ∈ Snc, (autSet op).card) :=
      (Finset.sum_filter_add_sum_filter_not (nonNil3Semigroups N) (IsCritWindow N) _).symm
    have h2 : ∀ op ∈ Scrit, (autSet op).card = wSm op + wLg op := fun op _ => by
      have := (Finset.card_filter_add_card_filter_not (s := autSet op)
        (fun σ => (movedA op σ).card ≤ 600)).symm
      simpa only [not_le, wSm, wLg] using this
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]; ring
  rw [htotal_eq, Nat.cast_add, Nat.cast_add]
  have he_sum : 2 * Real.exp (-(N : ℝ)) + Real.exp (-(2 / 5) * (N : ℝ)) ≤
      Real.exp (-(1 / 3) * (N : ℝ)) := by
    have h1 : Real.exp (-(N : ℝ)) ≤ Real.exp (-(2 / 5) * (N : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hNpos])
    have h2 : (3 : ℝ) ≤ Real.exp ((2 / 5 - 1 / 3) * (N : ℝ)) := by
      have : (3 : ℝ) ≤ (Real.exp 1) ^ (2 : ℕ) := by nlinarith [Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul] at this
      exact this.trans (Real.exp_le_exp.mpr (by linarith only [hN100k]))
    calc 2 * Real.exp (-(N : ℝ)) + Real.exp (-(2 / 5) * (N : ℝ))
        ≤ 3 * Real.exp (-(2 / 5) * (N : ℝ)) := by linarith only [h1]
      _ ≤ Real.exp ((2 / 5 - 1 / 3) * (N : ℝ)) * Real.exp (-(2 / 5) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 3) * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  linarith only [hP1, hP2, hP3, mul_le_mul_of_nonneg_right he_sum hF0p.le]

/-! #### Main theorems: MathOverflow 357489 (Baez's Conjecture) and companions -/

/-- Additivity of `classes n` across `Nil3` and `Assoc ∧ ¬ Nil3`. -/
lemma classes_assoc_eq_add (n : ℕ) :
    classes n Assoc = classes n Nil3 + classes n (fun m => Assoc m ∧ ¬ Nil3 m) := by
  classical
  have hinvA : ∀ {m₁ m₂ : Fin n → Fin n → Fin n}, Assoc m₁ → Iso m₁ m₂ → Assoc m₂ := by
    rintro m₁ m₂ ha ⟨σ, hσ⟩ a b c
    obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
    obtain ⟨c, rfl⟩ := σ.surjective c; rw [← hσ, ← hσ, ha, hσ, hσ]
  have hinvN : ∀ {m₁ m₂ : Fin n → Fin n → Fin n}, Nil3 m₁ → Iso m₁ m₂ → Nil3 m₂ := by
    rintro m₁ m₂ ⟨ha, z, hz⟩ ⟨σ, hσ⟩
    refine ⟨hinvA ha ⟨σ, hσ⟩, σ z, fun a b c => ?_⟩
    obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
    obtain ⟨c, rfl⟩ := σ.surjective c; rw [← hσ, ← hσ, hz]
  have hinvC : ∀ {m₁ m₂ : Fin n → Fin n → Fin n},
      (Assoc m₁ ∧ ¬ Nil3 m₁) → Iso m₁ m₂ → (Assoc m₂ ∧ ¬ Nil3 m₂) := by
    rintro m₁ m₂ ⟨ha, hn⟩ ⟨σ, hσ⟩
    refine ⟨hinvA ha ⟨σ, hσ⟩, fun h2 => hn (hinvN h2 ⟨σ.symm, fun a b => σ.injective ?_⟩)⟩
    simpa using (hσ (σ.symm a) (σ.symm b)).symm
  have eA := classes_mul_factorial_eq_sum_aut (n := n) Assoc hinvA
  have eN := classes_mul_factorial_eq_sum_aut (n := n) Nil3 hinvN
  have eC := classes_mul_factorial_eq_sum_aut (n := n) (fun m => Assoc m ∧ ¬ Nil3 m) hinvC
  have hmul : classes n Assoc * n.factorial =
      (classes n Nil3 + classes n (fun m => Assoc m ∧ ¬ Nil3 m)) * n.factorial := by
    rw [Finset.filter_congr_decidable] at eA eN eC
    rw [add_mul, eA, eN, eC]
    have h1 : (Finset.univ.filter (Nil3 (n := n))) =
        (Finset.univ.filter (Assoc (n := n))).filter Nil3 := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    have h2 : (Finset.univ.filter fun m : Fin n → Fin n → Fin n => Assoc m ∧ ¬ Nil3 m) =
        (Finset.univ.filter (Assoc (n := n))).filter (fun m => ¬ Nil3 m) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) hmul

/-- Quantitative resolution of MathOverflow 357489: for all sufficiently large `n`, the ratio of
non-`3`-nilpotent semigroup isomorphism classes to `3`-nilpotent semigroup isomorphism classes is
at most `exp(-(1 / 3) * n)`. -/
theorem eventually_classesNonNil3_div_le : ∀ᶠ n : ℕ in atTop,
    ((classes n Assoc - classes n Nil3 : ℕ) : ℝ) / (classes n Nil3 : ℝ) ≤
      Real.exp (-(1 / 3) * (n : ℝ)) := by
  filter_upwards [eventually_sum_aut_nonNil3_le, eventually_ge_atTop 2] with n hsum hn
  classical
  have hinvC : ∀ {m₁ m₂ : Fin n → Fin n → Fin n},
      (Assoc m₁ ∧ ¬ Nil3 m₁) → Iso m₁ m₂ → (Assoc m₂ ∧ ¬ Nil3 m₂) := by
    rintro m₁ m₂ ⟨ha, hnn⟩ ⟨σ, hσ⟩
    have ha2 : Assoc m₂ := fun a b c => by
      obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
      obtain ⟨c, rfl⟩ := σ.surjective c; rw [← hσ, ← hσ, ha, hσ, hσ]
    refine ⟨ha2, fun ⟨_, z, hz⟩ => hnn ⟨ha, σ.symm z, fun a b c => σ.injective ?_⟩⟩
    rw [Equiv.apply_symm_apply, hσ, hσ, hz]
  have eC := classes_mul_factorial_eq_sum_aut (n := n) (fun m => Assoc m ∧ ¬ Nil3 m) hinvC
  have hset : (Finset.univ.filter fun m : Fin n → Fin n → Fin n => Assoc m ∧ ¬ Nil3 m) =
      nonNil3Semigroups n := by
    unfold nonNil3Semigroups; ext m; simp [allSemigroups]
  rw [Finset.filter_congr_decidable, hset] at eC
  have hsub : classes n Assoc - classes n Nil3 = classes n (fun m => Assoc m ∧ ¬ Nil3 m) := by
    rw [classes_assoc_eq_add]; omega
  have hF0_cl : (F0 n : ℝ) ≤ (classes n Nil3 : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast F0_le_classesNil3_mul_factorial hn
  have hfp : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hF0p : (0 : ℝ) < (F0 n : ℝ) := Nat.cast_pos.mpr (F0_pos hn)
  have hclp : (0 : ℝ) < (classes n Nil3 : ℝ) := by
    by_contra h; push Not at h
    nlinarith only [hF0_cl, hF0p, mul_nonpos_of_nonpos_of_nonneg h hfp.le]
  rw [hsub, div_le_iff₀ hclp]
  have hmul : (classes n (fun m => Assoc m ∧ ¬ Nil3 m) : ℝ) * (n.factorial : ℝ) ≤
      (Real.exp (-(1 / 3) * (n : ℝ)) * (classes n Nil3 : ℝ)) * (n.factorial : ℝ) := by
    have h1 : (classes n (fun m => Assoc m ∧ ¬ Nil3 m) : ℝ) * (n.factorial : ℝ) =
        ((∑ op ∈ nonNil3Semigroups n, (autSet op).card : ℕ) : ℝ) := by exact_mod_cast eC
    rw [h1, mul_assoc]
    exact hsum.trans (mul_le_mul_of_nonneg_left hF0_cl (Real.exp_pos _).le)
  exact le_of_mul_le_mul_right hmul hfp

/-- **MathOverflow 357489 (John C. Baez, 2020)**: asymptotically almost all finite semigroups, up
to isomorphism (OEIS A027851), are nilpotent of degree `3`: `S_3(n) / S(n) → 1` as `n → ∞`. -/
theorem mathoverflow_357489 :
    Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) := by
  have hsq : ∀ᶠ n : ℕ in atTop,
      1 / (1 + Real.exp (-(1 / 3) * (n : ℝ))) ≤
        (classes n Nil3 : ℝ) / (classes n Assoc : ℝ) ∧
      (classes n Nil3 : ℝ) / (classes n Assoc : ℝ) ≤ 1 := by
    filter_upwards [eventually_classesNonNil3_div_le, eventually_ge_atTop 2] with n hle hn
    have hleN : classes n Nil3 ≤ classes n Assoc := by rw [classes_assoc_eq_add]; omega
    have hclp : (0 : ℝ) < (classes n Nil3 : ℝ) := Nat.cast_pos.mpr (by
      have h1 := F0_le_classesNil3_mul_factorial hn; have h2 := F0_pos hn
      rcases Nat.eq_zero_or_pos (classes n Nil3) with h0 | hp
      · rw [h0, zero_mul] at h1; omega
      · exact hp)
    have hap : (0 : ℝ) < (classes n Assoc : ℝ) := lt_of_lt_of_le hclp (Nat.cast_le.mpr hleN)
    rw [Nat.cast_sub hleN, div_le_iff₀ hclp] at hle
    refine ⟨?_, (div_le_one hap).mpr (Nat.cast_le.mpr hleN)⟩
    rw [div_le_div_iff₀ (by positivity) hap]; linarith only [hle]
  have hlim : Tendsto (fun n : ℕ => 1 / (1 + Real.exp (-(1 / 3) * (n : ℝ)))) atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => Real.exp (-(1 / 3) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
            tendsto_natCast_atTop_atTop)).congr fun n => by
              simp only [Function.comp_apply]; ring)
    simpa only [one_div, add_zero, inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hsq.mono fun _ h => h.1) (hsq.mono fun _ h => h.2)

/-- Strict degree-`3` nilpotency (`S ^ 3 = {z}` and `S ^ 2 ≠ {z}`, excluding null semigroups). -/
def StrictNil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop :=
  Assoc m ∧ ∃ z, (∀ a b c, m (m a b) c = z) ∧ ∃ a b, m a b ≠ z

/-- Asymptotically almost all isomorphism classes of semigroups of order `n` are strictly
`3`-nilpotent (`classes n StrictNil3 / classes n Assoc → 1`), since for `n ≥ 1` there is only a
single isomorphism class of null semigroups (`S ^ 2 = {z}`). -/
theorem classesStrictNil3_tendsto_one :
    Tendsto (fun n : ℕ => (classes n StrictNil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) := by
  have hdiff : ∀ n : ℕ, 1 ≤ n → classes n Nil3 = classes n StrictNil3 + 1 := fun n hn => by
    classical
    let IsNull : (Fin n → Fin n → Fin n) → Prop := fun m => Assoc m ∧ ∃ z, ∀ a b, m a b = z
    have hiff : ∀ m : Fin n → Fin n → Fin n, Nil3 m ∧ ¬ StrictNil3 m ↔ IsNull m := fun m => by
      constructor
      · rintro ⟨⟨ha, z, hz⟩, hns⟩
        refine ⟨ha, z, fun a b => ?_⟩
        by_contra hne; exact hns ⟨ha, z, hz, a, b, hne⟩
      · rintro ⟨ha, z, hz⟩
        refine ⟨⟨ha, z, fun a b c => hz (m a b) c⟩, fun ⟨_, z', hz', a, b, hne⟩ => hne ?_⟩
        have hzz : z = z' := (hz (m a a) a).symm.trans (hz' a a a)
        rw [← hzz]; exact hz a b
    have hinvN : ∀ {m₁ m₂ : Fin n → Fin n → Fin n}, Nil3 m₁ → Iso m₁ m₂ → Nil3 m₂ := by
      rintro m₁ m₂ ⟨ha, z, hz⟩ ⟨σ, hσ⟩
      refine ⟨fun a b c => ?_, σ z, fun a b c => ?_⟩
      · obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
        obtain ⟨c, rfl⟩ := σ.surjective c; rw [← hσ, ← hσ, ha, hσ, hσ]
      · obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
        obtain ⟨c, rfl⟩ := σ.surjective c; rw [← hσ, ← hσ, hz]
    have hinvS : ∀ {m₁ m₂ : Fin n → Fin n → Fin n},
        StrictNil3 m₁ → Iso m₁ m₂ → StrictNil3 m₂ := by
      rintro m₁ m₂ ⟨ha, z, hz, a₀, b₀, hne⟩ ⟨σ, hσ⟩
      refine ⟨(hinvN ⟨ha, z, hz⟩ ⟨σ, hσ⟩).1, σ z, fun a b c => ?_,
        σ a₀, σ b₀, fun h => hne (σ.injective ((hσ a₀ b₀).trans h))⟩
      obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b
      obtain ⟨c, rfl⟩ := σ.surjective c; rw [← hσ, ← hσ, hz]
    have hinv0 : ∀ {m₁ m₂ : Fin n → Fin n → Fin n}, IsNull m₁ → Iso m₁ m₂ → IsNull m₂ := by
      rintro m₁ m₂ ⟨ha, z, hz⟩ ⟨σ, hσ⟩
      refine ⟨(hinvN ⟨ha, z, fun a b c => hz _ c⟩ ⟨σ, hσ⟩).1, σ z, fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := σ.surjective a; obtain ⟨b, rfl⟩ := σ.surjective b; rw [← hσ, hz]
    have hnull1 : classes n IsNull = 1 := by
      dsimp only [classes]
      let m0 : {m : Fin n → Fin n → Fin n // IsNull m} :=
        ⟨fun _ _ => ⟨0, hn⟩, fun _ _ _ => rfl, ⟨0, hn⟩, fun _ _ => rfl⟩
      refine Nat.card_eq_one_iff_exists.mpr ⟨Quot.mk _ m0, fun q => ?_⟩
      obtain ⟨m, rfl⟩ := Quot.exists_rep q
      rcases m.2.2 with ⟨z, hz⟩
      exact Quot.sound ⟨Equiv.swap z ⟨0, hn⟩, fun a b => by simp [m0, hz]⟩
    have eN := classes_mul_factorial_eq_sum_aut (n := n) Nil3 hinvN
    have eS := classes_mul_factorial_eq_sum_aut (n := n) StrictNil3 hinvS
    have e0 := classes_mul_factorial_eq_sum_aut (n := n) IsNull hinv0
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) ?_
    rw [Finset.filter_congr_decidable] at eN eS e0
    rw [add_mul, ← hnull1, eN, eS, e0]
    have f1 : Finset.univ.filter (StrictNil3 (n := n)) =
        (Finset.univ.filter (Nil3 (n := n))).filter StrictNil3 := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ha, z, hz, hex⟩ => ⟨⟨ha, z, hz⟩, ha, z, hz, hex⟩, fun h => h.2⟩
    have f2 : Finset.univ.filter IsNull =
        (Finset.univ.filter (Nil3 (n := n))).filter (fun m => ¬ StrictNil3 m) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hiff m).symm
    rw [f1, f2, Finset.sum_filter_add_sum_filter_not]
  have h1o : Tendsto (fun n : ℕ => (1 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (1 : ℝ) / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 10] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr ?_)
    -- `F0 n ≥ 2 ^ ((n - 2)^2) > n * n!` for `n ≥ 10`!
    have hcl_le : classes n Nil3 ≤ classes n Assoc := by rw [classes_assoc_eq_add]; omega
    refine le_trans ?_ hcl_le
    by_contra hlt; push Not at hlt
    have h1 := F0_le_classesNil3_mul_factorial (n := n) (by omega)
    have h2 : 2 ^ ((n - 2) ^ 2) ≤ F0 n :=
      Finset.le_sup (f := fun m => m ^ ((n - m) ^ 2)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have h3 : n * n.factorial < 2 ^ ((n - 2) ^ 2) := by
      have hf : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      have hn2 : n ≤ 2 ^ (n - 6) := by
        clear h1 h2 hcl_le hlt hf
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h1p : 1 ≤ 2 ^ (k - 6) := Nat.one_le_pow _ _ (by norm_num)
          rw [show k + 1 - 6 = (k - 6) + 1 by omega, pow_succ]; omega
      calc n * n.factorial ≤ n ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left n hf
        _ ≤ (2 ^ (n - 6)) ^ (n + 1) := Nat.pow_le_pow_left hn2 _
        _ = 2 ^ ((n - 6) * (n + 1)) := (pow_mul _ _ _).symm
        _ < 2 ^ ((n - 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by
            have : (n - 6) * (n + 1) + 1 ≤ (n - 2) ^ 2 := by
              zify [show 6 ≤ n by omega, show 2 ≤ n by omega]; nlinarith
            omega)
    have h4 : classes n Nil3 * n.factorial ≤ n * n.factorial := Nat.mul_le_mul_right _ hlt.le
    omega
  have heq : (fun n : ℕ => (classes n Nil3 : ℝ) / (classes n Assoc : ℝ) -
      1 / (classes n Assoc : ℝ)) =ᶠ[atTop]
      fun n : ℕ => (classes n StrictNil3 : ℝ) / (classes n Assoc : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hdiff n hn]; push_cast; ring
  simpa using (mathoverflow_357489.sub h1o).congr' heq

/-- Two operations on `Fin n` are equivalent if they are isomorphic or anti-isomorphic. -/
def EquivOrAnti {n : ℕ} (m₁ m₂ : Fin n → Fin n → Fin n) : Prop :=
  Iso m₁ m₂ ∨ Iso m₁ (flipOp m₂)

/-- Number of equivalence classes (up to isomorphism and anti-isomorphism, OEIS A001423) of
operations on `Fin n` satisfying `P`. -/
noncomputable def equivClasses (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} => EquivOrAnti m₁.1 m₂.1)

/-- Asymptotically almost all equivalence classes of semigroups of order `n` (up to isomorphism and
anti-isomorphism, OEIS A001423) are nilpotent of degree `3`, since the quotient from isomorphism
classes to equivalence classes is at most `2`-to-`1`. -/
theorem equivClassesNil3_tendsto_one :
    Tendsto (fun n : ℕ => (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ)) atTop (𝓝 1) := by
  classical
  have hflipN : ∀ {n : ℕ} {m : Fin n → Fin n → Fin n}, Nil3 m → Nil3 (flipOp m) :=
    fun ⟨ha, z, hz⟩ =>
      ⟨assoc_flipOp ha, z, fun a b c => by dsimp [flipOp]; rw [← ha]; exact hz c b a⟩
  have hiso_flip : ∀ {n : ℕ} {a b : Fin n → Fin n → Fin n},
      Iso a b → Iso (flipOp a) (flipOp b) := fun ⟨σ, h⟩ => ⟨σ, fun x y => h y x⟩
  have hsymm : ∀ {n : ℕ} {a b : Fin n → Fin n → Fin n}, Iso a b → Iso b a :=
    fun ⟨σ, h⟩ => ⟨σ.symm, fun x y => σ.injective (by simpa using (h (σ.symm x) (σ.symm y)).symm)⟩
  have htrans : ∀ {n : ℕ} {a b c : Fin n → Fin n → Fin n}, Iso a b → Iso b c → Iso a c :=
    fun ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨σ.trans τ, fun x y => by simp only [Equiv.trans_apply, h₁, h₂]⟩
  have heqv : ∀ {n : ℕ}, Equivalence (@EquivOrAnti n) :=
    ⟨fun _ => Or.inl ⟨1, fun _ _ => rfl⟩,
     fun h => h.elim (fun hi => Or.inl (hsymm hi))
       (fun hi => Or.inr (hsymm (hiso_flip hi))),
     fun h₁ h₂ => by
       rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
       · exact Or.inl (htrans h₁ h₂)
       · exact Or.inr (htrans h₁ h₂)
       · exact Or.inr (htrans h₁ (hiso_flip h₂))
       · exact Or.inl (htrans h₁ (hiso_flip h₂))⟩
  -- `classes n Nil3 ≤ 2 * equivClasses n Nil3` (each `EquivOrAnti`-class has `≤ 2` `Iso`-classes).
  have h2le : ∀ n : ℕ, classes n Nil3 ≤ 2 * equivClasses n Nil3 := fun n => by
    let Qiso := Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Nil3 m} => Iso m₁.1 m₂.1
    let Qeq := Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Nil3 m} => EquivOrAnti m₁.1 m₂.1
    dsimp only [classes, equivClasses]
    change Nat.card Qiso ≤ 2 * Nat.card Qeq
    let rep : Qeq → {m // Nil3 m} := fun q => Classical.choose (Quot.exists_rep q)
    have hrep : ∀ q, Quot.mk _ (rep q) = q := fun q => Classical.choose_spec (Quot.exists_rep q)
    let f : Qeq × Bool → Qiso := fun ⟨q, b⟩ =>
      if b then Quot.mk _ (rep q) else Quot.mk _ ⟨flipOp (rep q).1, hflipN (rep q).2⟩
    have hsurj : Function.Surjective f := fun qi => by
      obtain ⟨m, rfl⟩ := Quot.exists_rep qi
      let q : Qeq := Quot.mk _ m
      have hrel : EquivOrAnti (rep q).1 m.1 := by
        let s : Setoid {m // Nil3 m} := ⟨fun a b => EquivOrAnti a.1 b.1,
          ⟨fun a => (@heqv n).refl a.1, fun h => (@heqv n).symm h,
            fun h₁ h₂ => (@heqv n).trans h₁ h₂⟩⟩
        exact @Quotient.exact _ s _ _ (hrep q)
      rcases hrel with h | h
      · exact ⟨(q, true), by dsimp [f]; exact Quot.sound h⟩
      · exact ⟨(q, false), by dsimp [f]; exact Quot.sound (hiso_flip h)⟩
    have : Finite Qiso := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    have : Finite Qeq := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    simpa [Nat.card_prod, mul_comm] using Nat.card_le_card_of_surjective f hsurj
  -- `equivClasses n Assoc ≤ equivClasses n Nil3 + classes n (Assoc ∧ ¬ Nil3)`!
  have hadd : ∀ n : ℕ, equivClasses n Assoc ≤
      equivClasses n Nil3 + classes n (fun m => Assoc m ∧ ¬ Nil3 m) := fun n => by
    let QA := Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Assoc m} => EquivOrAnti m₁.1 m₂.1
    let QN := Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Nil3 m} => EquivOrAnti m₁.1 m₂.1
    let QC := Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Assoc m ∧ ¬ Nil3 m} => Iso m₁.1 m₂.1
    dsimp only [equivClasses, classes]
    change Nat.card QA ≤ Nat.card QN + Nat.card QC
    have : Finite QA := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    have : Finite QN := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    have : Finite QC := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    rw [← Nat.card_sum]
    let g : QN ⊕ QC → QA := Sum.elim
      (Quot.lift (fun m => Quot.mk _ ⟨m.1, m.2.1⟩) fun _ _ h => Quot.sound h)
      (Quot.lift (fun m => Quot.mk _ ⟨m.1, m.2.1⟩) fun _ _ h => Quot.sound (Or.inl h))
    have hsurj : Function.Surjective g := fun qa => by
      obtain ⟨m, rfl⟩ := Quot.exists_rep qa
      by_cases hn : Nil3 m.1
      · exact ⟨Sum.inl (Quot.mk _ ⟨m.1, hn⟩), rfl⟩
      · exact ⟨Sum.inr (Quot.mk _ ⟨m.1, m.2, hn⟩), rfl⟩
    exact Nat.card_le_card_of_surjective g hsurj
  -- Also `equivClasses n Nil3 ≤ equivClasses n Assoc` (injection on `EquivOrAnti`-classes)!
  have hmono : ∀ n : ℕ, equivClasses n Nil3 ≤ equivClasses n Assoc := fun n => by
    dsimp only [equivClasses]
    let ι : (Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Nil3 m} => EquivOrAnti m₁.1 m₂.1) →
        (Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Assoc m} => EquivOrAnti m₁.1 m₂.1) :=
      Quot.lift (fun m => Quot.mk _ ⟨m.1, m.2.1⟩) fun _ _ h => Quot.sound h
    have : Finite (Quot fun m₁ m₂ : {m : Fin n → Fin n → Fin n // Assoc m} =>
        EquivOrAnti m₁.1 m₂.1) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
    refine Nat.card_le_card_of_injective ι fun q₁ q₂ h => ?_
    obtain ⟨m₁, rfl⟩ := Quot.exists_rep q₁; obtain ⟨m₂, rfl⟩ := Quot.exists_rep q₂
    let s : Setoid {m : Fin n → Fin n → Fin n // Assoc m} := ⟨fun a b => EquivOrAnti a.1 b.1,
      ⟨fun a => (@heqv n).refl a.1, fun h => (@heqv n).symm h,
            fun h₁ h₂ => (@heqv n).trans h₁ h₂⟩⟩
    exact Quot.sound (@Quotient.exact _ s ⟨m₁.1, m₁.2.1⟩ ⟨m₂.1, m₂.2.1⟩ h)
  have hsq : ∀ᶠ n : ℕ in atTop,
      1 / (1 + 2 * Real.exp (-(1 / 3) * (n : ℝ))) ≤
        (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ) ∧
      (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ) ≤ 1 := by
    filter_upwards [eventually_classesNonNil3_div_le, eventually_ge_atTop 2] with n hle hn
    have hclp : 0 < classes n Nil3 := by
      have h1 := F0_le_classesNil3_mul_factorial hn; have h2 := F0_pos hn
      rcases Nat.eq_zero_or_pos (classes n Nil3) with h0 | hp
      · rw [h0, zero_mul] at h1; omega
      · exact hp
    have heqp : (0 : ℝ) < (equivClasses n Nil3 : ℝ) := Nat.cast_pos.mpr (by have := h2le n; omega)
    have heap : (0 : ℝ) < (equivClasses n Assoc : ℝ) :=
      lt_of_lt_of_le heqp (Nat.cast_le.mpr (hmono n))
    have hc_le : (classes n (fun m => Assoc m ∧ ¬ Nil3 m) : ℝ) ≤
        2 * Real.exp (-(1 / 3) * (n : ℝ)) * (equivClasses n Nil3 : ℝ) := by
      have hsub : classes n Assoc - classes n Nil3 = classes n (fun m => Assoc m ∧ ¬ Nil3 m) := by
        rw [classes_assoc_eq_add]; omega
      rw [hsub, div_le_iff₀ (Nat.cast_pos.mpr hclp)] at hle
      have h2r : (classes n Nil3 : ℝ) ≤ 2 * (equivClasses n Nil3 : ℝ) := by exact_mod_cast h2le n
      linarith only [hle, mul_le_mul_of_nonneg_left h2r (Real.exp_pos (-(1 / 3) * (n : ℝ))).le]
    have ha_le : (equivClasses n Assoc : ℝ) ≤
        (equivClasses n Nil3 : ℝ) + (classes n (fun m => Assoc m ∧ ¬ Nil3 m) : ℝ) := by
      exact_mod_cast hadd n
    refine ⟨?_, (div_le_one heap).mpr (Nat.cast_le.mpr (hmono n))⟩
    rw [div_le_div_iff₀ (by positivity) heap]; linarith only [hc_le, ha_le]
  have hlim : Tendsto (fun n : ℕ => 1 / (1 + 2 * Real.exp (-(1 / 3) * (n : ℝ)))) atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => Real.exp (-(1 / 3) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
            tendsto_natCast_atTop_atTop)).congr fun n => by
              simp only [Function.comp_apply]; ring)
    simpa only [one_div, mul_zero, add_zero, inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (he.const_mul 2)).inv₀ (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hsq.mono fun _ h => h.1) (hsq.mono fun _ h => h.2)

/-- Combined summary packaging Baez's conjecture (MathOverflow 357489), its explicit `exp(-n / 3)`
exponential convergence rate, strict index-`3` nilpotency, equivalence classes up to isomorphism
and anti-isomorphism (OEIS A001423), and the self-contained Kleitman-Rothschild-Spencer theorem
(1976, OEIS A023814) with explicit `exp(-4 n / 5)` rate. -/
theorem summary :
    Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop,
      ((classes n Assoc - classes n Nil3 : ℕ) : ℝ) / (classes n Nil3 : ℝ) ≤
        Real.exp (-(1 / 3) * (n : ℝ))) ∧
    Tendsto (fun n : ℕ => (classes n StrictNil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (labelledNil3 n : ℝ) / (labelledSemigroups n : ℝ)) atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop,
      ((labelledSemigroups n - labelledNil3 n : ℕ) : ℝ) / (labelledNil3 n : ℝ) ≤
        Real.exp (-(4 / 5) * (n : ℝ))) :=
  ⟨mathoverflow_357489, eventually_classesNonNil3_div_le, classesStrictNil3_tendsto_one,
   equivClassesNil3_tendsto_one, labelledNil3_tendsto_one, eventually_labelledNonNil3_div_le⟩

end SmallM

end Mathoverflow357489

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.mathoverflow_357489' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.mathoverflow_357489

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.eventually_classesNonNil3_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.eventually_classesNonNil3_div_le

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.classesStrictNil3_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.classesStrictNil3_tendsto_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.equivClassesNil3_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.equivClassesNil3_tendsto_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.labelledNil3_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.labelledNil3_tendsto_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.eventually_labelledNonNil3_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.eventually_labelledNonNil3_div_le

set_option linter.hashCommand false in
/--
info: 'Mathoverflow357489.summary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow357489.summary

end
