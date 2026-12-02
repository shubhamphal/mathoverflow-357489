module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log

/-!
# Labelled Semigroup Structure and the Seven-Fiber Decomposition

Supporting module for `Mathoverflow357489` (MathOverflow 357489, asked by John C. Baez on
April 14, 2020). This file develops the core definitions `Assoc` and `Nil3`, the combinatorial
fiber, palette, and digraph independent-set lemmas (Section 1), the `3`-nilpotent main factor
`F0 N` and its sharp asymptotics (Section 2), the large-`m` bound for labelled semigroups with
`|maxIndepSet op| < (1 - eps) N` (Section 3), and the small-`m` canonical `B0`/`B1` decomposition
and seven-fiber logarithmic estimates `(F0)`--`(F6)` (Section 4).
-/

@[expose] public section

namespace Mathoverflow357489

open Finset Filter Topology

/-- Associativity of a binary operation on `Fin n`. -/
def Assoc {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := ∀ a b c, m (m a b) c = m a (m b c)

/-- Nilpotency of degree `3`: associativity together with a constant value for all triple
products. -/
def Nil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := Assoc m ∧ ∃ z, ∀ a b c, m (m a b) c = z


/-- Upper bound `Nat.choose n k ≤ n ^ k` via descending factorials. -/
lemma choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k :=
  Nat.le_of_mul_le_mul_left
    (Nat.descFactorial_eq_factorial_mul_choose n k ▸
      (Nat.descFactorial_le_pow n k).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)))
    (Nat.factorial_pos k)

/-- Cardinality of `s.powersetCard k` is at most `s.card ^ k`. -/
lemma card_powersetCard_le_pow {α : Type*} (s : Finset α) (k : ℕ) :
    (s.powersetCard k).card ≤ s.card ^ k := by
  rw [Finset.card_powersetCard]; exact choose_le_pow s.card k

/-- Image of fixed-size subsets of `Fin N` has cardinality at most `N ^ k`. -/
lemma card_image_card_eq_le {α : Type*} {N : ℕ} (S : Finset α) (f : α → Finset (Fin N)) (k : ℕ)
    (hf : ∀ x ∈ S, (f x).card = k) : (S.image f).card ≤ N ^ k := by
  refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin N)).powersetCard k) ?_).trans ?_
  · intro T hT; rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf x hx⟩
  · simpa using card_powersetCard_le_pow (Finset.univ : Finset (Fin N)) k

/-- Weighted variant of `card_le_mul_of_key`: bounds `∑ x ∈ S, w x` along a key map. -/
lemma sum_le_mul_of_key {α κ : Type*} [DecidableEq κ] (S : Finset α) (w : α → ℕ) (key : α → κ)
    (K M : ℕ) (hK : (S.image key).card ≤ K)
    (hM : ∀ x₀ ∈ S, ∑ x ∈ S.filter (fun x => key x = key x₀), w x ≤ M) :
    ∑ x ∈ S, w x ≤ K * M := by
  have h1 : ∑ x ∈ S, w x ≤ ∑ _k ∈ S.image key, M := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem key hx) w]
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_image.mp hk with ⟨x₀, hx₀, rfl⟩
    exact hM x₀ hx₀
  rw [Finset.sum_const, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right M hK)

/-- Weighted variant of `card_le_pow_mul_of_restrict`. -/
lemma sum_le_pow_mul_of_restrict {α ι γ : Type*} [DecidableEq γ]
    (S : Finset α) (w : α → ℕ) (I : Finset ι) (g : α → ι → γ) (P : Finset γ) (B M : ℕ)
    (hmem : ∀ x ∈ S, ∀ i ∈ I, g x i ∈ P) (hB : P.card ≤ B)
    (hM : ∀ x₀ ∈ S, ∑ x ∈ S.filter (fun x => ∀ i ∈ I, g x i = g x₀ i), w x ≤ M) :
    ∑ x ∈ S, w x ≤ B ^ I.card * M := by
  classical
  let key : α → ∀ i ∈ I, γ := fun x i _ => g x i
  have hK : (S.image key).card ≤ B ^ I.card := by
    have hsub : S.image key ⊆ I.pi fun _ => P := by
      intro f hf; rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
      exact Finset.mem_pi.mpr fun i hi => hmem x hx i hi
    calc (S.image key).card ≤ (I.pi fun _ => P).card := Finset.card_le_card hsub
      _ = P.card ^ I.card := by simp [Finset.card_pi]
      _ ≤ B ^ I.card := Nat.pow_le_pow_left hB _
  refine sum_le_mul_of_key S w key (B ^ I.card) M hK fun x₀ hx₀ => ?_
  have heq : (S.filter fun x => key x = key x₀) =
      S.filter fun x => ∀ i ∈ I, g x i = g x₀ i :=
    Finset.filter_congr fun x _ =>
      ⟨fun h i hi => congr_fun (congr_fun h i) hi,
       fun h => funext fun i => funext fun hi => h i hi⟩
  rw [heq]; exact hM x₀ hx₀

/-! ### Section 1: Combinatorial fiber, palette, and digraph independent-set lemmas -/

section Combinatorics

/-- Bounding `S.card` by partitioning along a key map with bounded image and bounded fibers. -/
lemma card_le_mul_of_key {α κ : Type*} [DecidableEq κ] (S : Finset α) (key : α → κ)
    (K M : ℕ) (hK : (S.image key).card ≤ K)
    (hM : ∀ x₀ ∈ S, (S.filter fun x => key x = key x₀).card ≤ M) :
    S.card ≤ K * M := by
  have h1 : S.card ≤ ∑ _k ∈ S.image key, M := by
    rw [Finset.card_eq_sum_card_image key S]
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_image.mp hk with ⟨x₀, hx₀, rfl⟩
    exact hM x₀ hx₀
  rw [Finset.sum_const, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right M hK)

/-- If `g : α → ι → γ` is injective on `S` and `g x i ∈ P i` with `(P i).card ≤ B i`, then
`S.card ≤ ∏ i ∈ I, B i`. -/
lemma card_le_prod_of_palette {α ι γ : Type*}
    (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ι → ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, g x i = g y i) → x = y)
    (hmem : ∀ x ∈ S, ∀ i ∈ I, g x i ∈ P i)
    (hB : ∀ i ∈ I, (P i).card ≤ B i) :
    S.card ≤ ∏ i ∈ I, B i := by
  classical
  let g' : α → ∀ i ∈ I, γ := fun x i _ => g x i
  have hsub : S.image g' ⊆ I.pi P := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
    exact Finset.mem_pi.mpr (hmem x hx)
  have hinj' : Set.InjOn g' S := fun x hx y hy hxy =>
    hinj x hx y hy fun i hi => congr_fun (congr_fun hxy i) hi
  calc S.card = (S.image g').card := (Finset.card_image_of_injOn hinj').symm
    _ ≤ (I.pi P).card := Finset.card_le_card hsub
    _ = ∏ i ∈ I, (P i).card := Finset.card_pi I P
    _ ≤ ∏ i ∈ I, B i := Finset.prod_le_prod' hB

/-- Image-cardinality bound for restrictions of `g x` to `I` with variable palette bounds `B i`. -/
lemma card_image_restrict_prod_le {α ι γ : Type*} [DecidableEq γ]
    (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ι → ℕ)
    (hmem : ∀ x ∈ S, ∀ i ∈ I, g x i ∈ P i) (hB : ∀ i ∈ I, (P i).card ≤ B i) :
    (S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)).card ≤ ∏ i ∈ I, B i := by
  classical
  let g' : α → ∀ i ∈ I, γ := fun x i _ => g x i
  have h1 : (S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)).card ≤
      (S.image g').card := by
    have heq : S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1) =
        (S.image g').image (fun (f : ∀ i ∈ I, γ) (i : {i // i ∈ I}) => f i.1 i.2) := by
      rw [Finset.image_image]; rfl
    rw [heq]; exact Finset.card_image_le
  have hsub : S.image g' ⊆ I.pi P := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
    exact Finset.mem_pi.mpr (hmem x hx)
  calc (S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)).card
      ≤ (I.pi P).card := h1.trans (Finset.card_le_card hsub)
    _ = ∏ i ∈ I, (P i).card := Finset.card_pi I P
    _ ≤ ∏ i ∈ I, B i := Finset.prod_le_prod' hB

/-- Constant-bound specialization of `card_image_restrict_prod_le`. -/
lemma card_image_restrict_le {α ι γ : Type*} [DecidableEq γ]
    (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B : ℕ)
    (hmem : ∀ x ∈ S, ∀ i ∈ I, g x i ∈ P i) (hB : ∀ i ∈ I, (P i).card ≤ B) :
    (S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)).card ≤ B ^ I.card :=
  (card_image_restrict_prod_le S I g P (fun _ => B) hmem hB).trans (by rw [Finset.prod_const])

/-- Conditioning on partial evaluation `g x|_I` with values in `Fintype γ`. -/
lemma card_image_restrict_fintype_le {α ι γ : Type*} [DecidableEq γ] [Fintype γ]
    (S : Finset α) (I : Finset ι) (g : α → ι → γ) :
    (S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)).card ≤
      (Fintype.card γ) ^ I.card :=
  card_image_restrict_le S I g (fun _ => Finset.univ) (Fintype.card γ)
    (fun _ _ _ _ => Finset.mem_univ _) (fun _ _ => by simp)

/-- Conditioning lemma combining `card_le_mul_of_key` and `card_image_restrict_le`. -/
lemma card_le_pow_mul_of_restrict {α ι γ : Type*} [DecidableEq γ]
    (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P : ι → Finset γ) (B M : ℕ)
    (hmem : ∀ x ∈ S, ∀ i ∈ I, g x i ∈ P i) (hB : ∀ i ∈ I, (P i).card ≤ B)
    (hM : ∀ x₀ ∈ S, (S.filter fun x => ∀ i ∈ I, g x i = g x₀ i).card ≤ M) :
    S.card ≤ B ^ I.card * M := by
  classical
  refine card_le_mul_of_key S (fun x : α => fun i : {i // i ∈ I} => g x i.1)
    (B ^ I.card) M (card_image_restrict_le S I g P B hmem hB) fun x₀ hx₀ => ?_
  refine (Finset.card_le_card fun x hx => ?_).trans (hM x₀ hx₀)
  rcases Finset.mem_filter.mp hx with ⟨hxS, hfeq⟩
  exact Finset.mem_filter.mpr ⟨hxS, fun i hi => congr_fun hfeq ⟨i, hi⟩⟩

/-- Number of subsets of a finset `U` is `2 ^ U.card`. -/
lemma card_image_subset_le {α β : Type*} [DecidableEq β] (S : Finset α) (U : Finset β)
    (f : α → Finset β) (hf : ∀ x ∈ S, f x ⊆ U) :
    (S.image f).card ≤ 2 ^ U.card := by
  have hsub : S.image f ⊆ U.powerset := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    exact Finset.mem_powerset.mpr (hf x hx)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])

/-- Split-palette image bound: if for every `x ∈ S` there is a subset `J ⊆ I` of cardinality
at least `t` mapping into `Q` (`Q.card ≤ q`) while `I \ J` maps into `P` (`P.card ≤ p`, `q ≤ p`),
the number of restrictions `g x|_I` is at most `2 ^ I.card * q ^ t * p ^ (I.card - t)`. -/
lemma card_image_split_palette_le {α ι γ : Type*} [DecidableEq γ]
    (S : Finset α) (I : Finset ι) (g : α → ι → γ) (P Q : ι → Finset γ) (p q t : ℕ)
    (hpq : q ≤ p) (ht : t ≤ I.card)
    (hsplit : ∀ x ∈ S, ∃ J ⊆ I, t ≤ J.card ∧
      (∀ i ∈ J, g x i ∈ Q i) ∧ (∀ i ∈ I, i ∉ J → g x i ∈ P i))
    (hP : ∀ i ∈ I, (P i).card ≤ p) (hQ : ∀ i ∈ I, (Q i).card ≤ q) :
    (S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)).card ≤
      2 ^ I.card * (q ^ t * p ^ (I.card - t)) := by
  classical
  set R := S.image (fun x : α => fun i : {i // i ∈ I} => g x i.1)
  have hR : ∀ r ∈ R, ∃ J ⊆ I, t ≤ J.card ∧
      (∀ (i : ι) (hi : i ∈ I), i ∈ J → r ⟨i, hi⟩ ∈ Q i) ∧
      (∀ (i : ι) (hi : i ∈ I), i ∉ J → r ⟨i, hi⟩ ∈ P i) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    rcases hsplit x hx with ⟨J, hJI, hJt, hJQ, hJP⟩
    exact ⟨J, hJI, hJt, fun i _ hij => hJQ i hij, fun i hi hij => hJP i hi hij⟩
  let Jof : ({i // i ∈ I} → γ) → Finset ι := fun r =>
    if hr : r ∈ R then (hR r hr).choose else ∅
  refine card_le_mul_of_key R Jof (2 ^ I.card) (q ^ t * p ^ (I.card - t))
    (card_image_subset_le R I Jof fun r hr => by
      simp only [Jof, dif_pos hr]; exact (hR r hr).choose_spec.1) ?_
  intro r₀ hr₀
  set J₀ := Jof r₀ with hJ₀_def
  have hspec₀ := (hR r₀ hr₀).choose_spec
  have hJ₀_eq : J₀ = (hR r₀ hr₀).choose := by simp [hJ₀_def, Jof, dif_pos hr₀]
  have hsub : J₀ ⊆ I := hJ₀_eq ▸ hspec₀.1
  have htj : t ≤ J₀.card := hJ₀_eq ▸ hspec₀.2.1
  have hji : J₀.card ≤ I.card := Finset.card_le_card hsub
  let Pal : ι → Finset γ := fun i => if i ∈ J₀ then Q i else P i
  let B : ι → ℕ := fun i => if i ∈ J₀ then q else p
  have hle : (R.filter fun r => Jof r = J₀).card ≤ ∏ i ∈ I.attach, B i.1 := by
    refine card_le_prod_of_palette _ I.attach (fun r i => r i) (fun i => Pal i.1)
      (fun i => B i.1)
      (fun r₁ _ r₂ _ h => funext fun i => h i (Finset.mem_attach I i))
      (fun r hr i _ => ?_)
      (fun i _ => by dsimp [Pal, B]; split_ifs; exacts [hQ i.1 i.2, hP i.1 i.2])
    rcases Finset.mem_filter.mp hr with ⟨hrR, hJr⟩
    have hsp := (hR r hrR).choose_spec
    have heq : (hR r hrR).choose = J₀ := by simpa [Jof, dif_pos hrR] using hJr
    dsimp [Pal]
    split_ifs with hij
    · exact hsp.2.2.1 i.1 i.2 (heq.symm ▸ hij)
    · exact hsp.2.2.2 i.1 i.2 (heq.symm ▸ hij)
  rw [Finset.prod_attach I B] at hle
  refine hle.trans ?_
  have hprod : ∏ i ∈ I, B i = q ^ J₀.card * p ^ (I.card - J₀.card) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
    congr 1
    · calc ∏ i ∈ J₀, B i = ∏ _i ∈ J₀, q := Finset.prod_congr rfl fun i hi => if_pos hi
        _ = q ^ J₀.card := Finset.prod_const q
    · calc ∏ i ∈ I \ J₀, B i = ∏ _i ∈ I \ J₀, p :=
            Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
        _ = p ^ (I.card - J₀.card) := by
            rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub]
  rw [hprod]
  set d₁ := J₀.card - t
  set d₂ := I.card - J₀.card
  have h1 : J₀.card = t + d₁ := by omega
  have h2 : I.card - t = d₁ + d₂ := by omega
  rw [h1, h2, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul_left (q ^ t)
    (Nat.mul_le_mul_right (p ^ d₂) (Nat.pow_le_pow_left hpq d₁))

/-- If `g : β → β` fixes every element of `F ⊆ B`, every `B`-fiber of `g` has cardinality at most
`B.card + 1 - F.card`. -/
lemma card_fiber_le_of_fix {β : Type*} [DecidableEq β] (B F : Finset β) (g : β → β) (v : β)
    (hFB : F ⊆ B) (hfix : ∀ u ∈ F, g u = u) :
    (B.filter fun u => g u = v).card ≤ B.card + 1 - F.card := by
  have hdisj : Disjoint (B.filter fun u => g u = v) (F.erase v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_erase.mp hu2).1
      ((hfix u (Finset.mem_of_mem_erase hu2)).symm.trans (Finset.mem_filter.mp hu1).2)
  have hcard := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset (fun u => g u = v) B)
      ((Finset.erase_subset v F).trans hFB))
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have her : F.card - 1 ≤ (F.erase v).card := Finset.pred_card_le_card_erase
  omega

/-- If `sig : β → σ` takes at least `k + 1` values on `B`, every `B`-fiber has cardinality at most
`B.card - k`. -/
lemma card_fiber_le_of_card_image {β σ : Type*} [DecidableEq σ]
    (B : Finset β) (sig : β → σ) (k : ℕ) (hk : k + 1 ≤ (B.image sig).card) (s : σ) :
    (B.filter fun b => sig b = s).card ≤ B.card - k := by
  classical
  have h1 : ((B.image sig).erase s).card ≤ (B.filter fun b => sig b ≠ s).card := by
    have hsub : (B.image sig).erase s ⊆ (B.filter fun b => sig b ≠ s).image sig := by
      intro t ht
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase ht) with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, (Finset.mem_erase.mp ht).1⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : (B.filter fun b => sig b = s).card + (B.filter fun b => sig b ≠ s).card = B.card :=
    Finset.card_filter_add_card_filter_not (fun b => sig b = s)
  have h3 : (B.image sig).card - 1 ≤ ((B.image sig).erase s).card :=
    Finset.pred_card_le_card_erase
  omega

/-- In a loopless functional digraph (`f v ≠ v` on `S`) with `3 * k ≤ S.card`, there is an
independent subset `Z ⊆ S` of cardinality `k` (`∀ z ∈ Z, f z ∉ Z`). -/
lemma exists_indep_one_aux {α : Type*} (f : α → α) :
    ∀ (k : ℕ) (S : Finset α), (∀ v ∈ S, f v ≠ v) → (k = 0 ∨ 3 * (k - 1) + 1 ≤ S.card) →
      ∃ Z ⊆ S, Z.card = k ∧ ∀ z ∈ Z, f z ∉ Z
  | 0, _, _, _ => ⟨∅, Finset.empty_subset _, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | k + 1, S, hloop, hcard' => by
    classical
    have hcard : 3 * k + 1 ≤ S.card := by rcases hcard' with h | h; exacts [by omega, h]
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let outd : α → ℕ := fun v => if f v ∈ S then 1 else 0
    let ind : α → ℕ := fun v => (S.filter fun w => f w = v).card
    have hout : ∑ v ∈ S, outd v ≤ S.card :=
      (Finset.sum_le_sum (g := fun _ => 1) fun v _ => by dsimp [outd]; split_ifs <;> omega).trans
        (by simp)
    have hin : ∑ v ∈ S, ind v ≤ S.card := by
      have heq : ∑ v ∈ S, ind v = (S.filter fun w => f w ∈ S).card := by
        have hfb := Finset.card_eq_sum_card_fiberwise (f := f) (s := S.filter fun w => f w ∈ S)
          (t := S) (fun w hw => (Finset.mem_filter.mp hw).2)
        rw [hfb]
        refine Finset.sum_congr rfl fun v hv => congr_arg Finset.card ?_
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, hfw⟩ => ⟨⟨hw, hfw ▸ hv⟩, hfw⟩, fun ⟨⟨hw, _⟩, hfw⟩ => ⟨hw, hfw⟩⟩
      rw [heq]; exact Finset.card_filter_le _ _
    have hsum : ∑ v ∈ S, (outd v + ind v) < ∑ _v ∈ S, 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have := hne.card_pos; omega
    obtain ⟨v, hvS, hvdeg⟩ : ∃ v ∈ S, outd v + ind v ≤ 2 := by
      by_contra h
      have hall : ∀ u ∈ S, 3 ≤ outd u + ind u := fun u hu =>
        Nat.lt_of_not_le fun hle => h ⟨u, hu, hle⟩
      exact absurd (Finset.sum_le_sum fun u hu => hall u hu) (not_le.mpr hsum)
    let bad : Finset α := insert v ((if f v ∈ S then {f v} else ∅) ∪ S.filter fun w => f w = v)
    have hbad : bad.card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have hu := Finset.card_union_le (if f v ∈ S then ({f v} : Finset α) else ∅)
        (S.filter fun w => f w = v)
      have ho : (if f v ∈ S then ({f v} : Finset α) else ∅).card = outd v := by
        dsimp [outd]; split_ifs <;> simp
      rw [ho] at hu; dsimp [ind] at hvdeg; omega
    let S' := S \ bad
    have hS'card : k = 0 ∨ 3 * (k - 1) + 1 ≤ S'.card := by
      have hs : S.card - bad.card ≤ S'.card := Finset.le_card_sdiff bad S
      rcases k with _ | k'
      · exact Or.inl rfl
      · exact Or.inr (by simp only [Nat.add_sub_cancel]; omega)
    obtain ⟨Z', hZ'sub, hZ'card, hZ'ind⟩ :=
      exists_indep_one_aux f k S' (fun u hu => hloop u (Finset.sdiff_subset hu)) hS'card
    have hvnotZ' : v ∉ Z' := fun hv =>
      (Finset.mem_sdiff.mp (hZ'sub hv)).2 (Finset.mem_insert_self _ _)
    refine ⟨insert v Z', Finset.insert_subset hvS (hZ'sub.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem hvnotZ', hZ'card], ?_⟩
    intro z hz hfz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rcases Finset.mem_insert.mp hfz with hfv | hfv'
      · exact hloop z hvS hfv
      · have hm := Finset.mem_sdiff.mp (hZ'sub hfv')
        exact hm.2 (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (by rw [if_pos hm.1]; simp)))
    · rcases Finset.mem_insert.mp hfz with hfv | hfv'
      · have hm := Finset.mem_sdiff.mp (hZ'sub hz')
        exact hm.2 (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, hfv⟩)))
      · exact hZ'ind z hz' hfv'

lemma exists_indep_one {α : Type*} (f : α → α) (k : ℕ) (S : Finset α)
    (hloop : ∀ v ∈ S, f v ≠ v) (hcard : 3 * k ≤ S.card) :
    ∃ Z ⊆ S, Z.card = k ∧ ∀ z ∈ Z, f z ∉ Z :=
  exists_indep_one_aux f k S hloop (by omega)

lemma exists_indep_one_ceil {α : Type*} (f : α → α) (S : Finset α)
    (hloop : ∀ v ∈ S, f v ≠ v) :
    ∃ Z ⊆ S, Z.card = (S.card + 2) / 3 ∧ ∀ z ∈ Z, f z ∉ Z :=
  exists_indep_one_aux f ((S.card + 2) / 3) S hloop (by omega)

/-- In a loopless 2-outdegree digraph (`f₁ v ≠ v`, `f₂ v ≠ v` on `S`), there is an independent
subset `Z ⊆ S` of cardinality `k` whenever `k = 0` or `5 * (k - 1) + 1 ≤ S.card`. -/
lemma exists_indep_two_aux {α : Type*} (f₁ f₂ : α → α) :
    ∀ (k : ℕ) (S : Finset α), (∀ v ∈ S, f₁ v ≠ v ∧ f₂ v ≠ v) →
      (k = 0 ∨ 5 * (k - 1) + 1 ≤ S.card) →
      ∃ Z ⊆ S, Z.card = k ∧ ∀ z ∈ Z, f₁ z ∉ Z ∧ f₂ z ∉ Z
  | 0, _, _, _ => ⟨∅, Finset.empty_subset _, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | k + 1, S, hloop, hcard' => by
    classical
    have hcard : 5 * k + 1 ≤ S.card := by rcases hcard' with h | h; exacts [by omega, h]
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let out1 : α → ℕ := fun v => if f₁ v ∈ S then 1 else 0
    let out2 : α → ℕ := fun v => if f₂ v ∈ S then 1 else 0
    let in1 : α → ℕ := fun v => (S.filter fun w => f₁ w = v).card
    let in2 : α → ℕ := fun v => (S.filter fun w => f₂ w = v).card
    have ho : ∀ g : α → α, ∑ v ∈ S, (if g v ∈ S then 1 else 0) ≤ S.card := fun g =>
      (Finset.sum_le_sum (g := fun _ => 1) fun v _ => by split_ifs <;> omega).trans (by simp)
    have hi : ∀ g : α → α, ∑ v ∈ S, (S.filter fun w => g w = v).card ≤ S.card := fun g => by
      have heq : ∑ v ∈ S, (S.filter fun w => g w = v).card =
          (S.filter fun w => g w ∈ S).card := by
        have hfb := Finset.card_eq_sum_card_fiberwise (f := g) (s := S.filter fun w => g w ∈ S)
          (t := S) (fun w hw => (Finset.mem_filter.mp hw).2)
        rw [hfb]
        refine Finset.sum_congr rfl fun v hv => congr_arg Finset.card ?_
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, hgw⟩ => ⟨⟨hw, hgw ▸ hv⟩, hgw⟩, fun ⟨⟨hw, _⟩, hgw⟩ => ⟨hw, hgw⟩⟩
      rw [heq]; exact Finset.card_filter_le _ _
    have hsum : ∑ v ∈ S, (out1 v + out2 v + in1 v + in2 v) < ∑ _v ∈ S, 5 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h1 := ho f₁; have h2 := ho f₂; have h3 := hi f₁; have h4 := hi f₂
      have := hne.card_pos; dsimp [out1, out2, in1, in2]; omega
    obtain ⟨v, hvS, hvdeg⟩ : ∃ v ∈ S, out1 v + out2 v + in1 v + in2 v ≤ 4 := by
      by_contra h
      have hall : ∀ u ∈ S, 5 ≤ out1 u + out2 u + in1 u + in2 u := fun u hu =>
        Nat.lt_of_not_le fun hle => h ⟨u, hu, hle⟩
      exact absurd (Finset.sum_le_sum fun u hu => hall u hu) (not_le.mpr hsum)
    let o1 : Finset α := if f₁ v ∈ S then {f₁ v} else ∅
    let o2 : Finset α := if f₂ v ∈ S then {f₂ v} else ∅
    let i1 : Finset α := S.filter fun w => f₁ w = v
    let i2 : Finset α := S.filter fun w => f₂ w = v
    let bad : Finset α := insert v (o1 ∪ o2 ∪ i1 ∪ i2)
    have hbad : bad.card ≤ 5 := by
      have hc1 : o1.card = out1 v := by dsimp [o1, out1]; split_ifs <;> simp
      have hc2 : o2.card = out2 v := by dsimp [o2, out2]; split_ifs <;> simp
      have hu1 := Finset.card_union_le (o1 ∪ o2 ∪ i1) i2
      have hu2 := Finset.card_union_le (o1 ∪ o2) i1
      have hu3 := Finset.card_union_le o1 o2
      have hins := Finset.card_insert_le v (o1 ∪ o2 ∪ i1 ∪ i2)
      rw [← hc1, ← hc2] at hvdeg
      have hvd : o1.card + o2.card + i1.card + i2.card ≤ 4 := hvdeg
      change (insert v (o1 ∪ o2 ∪ i1 ∪ i2)).card ≤ 5; omega
    let S' := S \ bad
    have hS'card : k = 0 ∨ 5 * (k - 1) + 1 ≤ S'.card := by
      have hs : S.card - bad.card ≤ S'.card := Finset.le_card_sdiff bad S
      rcases k with _ | k'
      · exact Or.inl rfl
      · exact Or.inr (by simp only [Nat.add_sub_cancel]; omega)
    obtain ⟨Z', hZ'sub, hZ'card, hZ'ind⟩ :=
      exists_indep_two_aux f₁ f₂ k S' (fun u hu => hloop u (Finset.sdiff_subset hu)) hS'card
    have hvnotZ' : v ∉ Z' := fun hv =>
      (Finset.mem_sdiff.mp (hZ'sub hv)).2 (Finset.mem_insert_self _ _)
    refine ⟨insert v Z', Finset.insert_subset hvS (hZ'sub.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem hvnotZ', hZ'card], ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · constructor <;> intro hfz <;> rcases Finset.mem_insert.mp hfz with hfv | hfv'
      · exact (hloop z hvS).1 hfv
      · have hm := Finset.mem_sdiff.mp (hZ'sub hfv')
        have : f₁ z ∈ o1 := by dsimp [o1]; rw [if_pos hm.1]; simp
        exact hm.2 (Finset.mem_insert_of_mem (by simp only [Finset.mem_union]; tauto))
      · exact (hloop z hvS).2 hfv
      · have hm := Finset.mem_sdiff.mp (hZ'sub hfv')
        have : f₂ z ∈ o2 := by dsimp [o2]; rw [if_pos hm.1]; simp
        exact hm.2 (Finset.mem_insert_of_mem (by simp only [Finset.mem_union]; tauto))
    · have hm := Finset.mem_sdiff.mp (hZ'sub hz')
      constructor <;> intro hfz <;> rcases Finset.mem_insert.mp hfz with hfv | hfv'
      · have : z ∈ i1 := Finset.mem_filter.mpr ⟨hm.1, hfv⟩
        exact hm.2 (Finset.mem_insert_of_mem (by simp only [Finset.mem_union]; tauto))
      · exact (hZ'ind z hz').1 hfv'
      · have : z ∈ i2 := Finset.mem_filter.mpr ⟨hm.1, hfv⟩
        exact hm.2 (Finset.mem_insert_of_mem (by simp only [Finset.mem_union]; tauto))
      · exact (hZ'ind z hz').2 hfv'

lemma exists_indep_two {α : Type*} (f₁ f₂ : α → α) (k : ℕ) (S : Finset α)
    (hloop : ∀ v ∈ S, f₁ v ≠ v ∧ f₂ v ≠ v) (hcard : 5 * k ≤ S.card) :
    ∃ Z ⊆ S, Z.card = k ∧ ∀ z ∈ Z, f₁ z ∉ Z ∧ f₂ z ∉ Z :=
  exists_indep_two_aux f₁ f₂ k S hloop (by omega)

lemma exists_indep_two_ceil {α : Type*} (f₁ f₂ : α → α) (S : Finset α)
    (hloop : ∀ v ∈ S, f₁ v ≠ v ∧ f₂ v ≠ v) :
    ∃ Z ⊆ S, Z.card = (S.card + 4) / 5 ∧ ∀ z ∈ Z, f₁ z ∉ Z ∧ f₂ z ∉ Z :=
  exists_indep_two_aux f₁ f₂ ((S.card + 4) / 5) S hloop (by omega)

end Combinatorics

/-! ### Section 2: The 3-nilpotent main factor `F₀(N)` and its sharp asymptotics -/

section AsymptoticsF0

/-- The core 3-nilpotent factor `F₀(N) := max_{1 ≤ m < N} m ^ ((N - m) ^ 2)`. -/
def F0 (N : ℕ) : ℕ :=
  (Finset.Ico 1 N).sup fun m => m ^ ((N - m) ^ 2)

/-- The logarithmic exponent `φ(N, m) := (N - m)² · log m`. -/
noncomputable def phi (N m : ℕ) : ℝ :=
  ((N - m : ℕ) : ℝ) ^ 2 * Real.log (m : ℝ)

lemma pow_le_F0 {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    m ^ ((N - m) ^ 2) ≤ F0 N :=
  Finset.le_sup (f := fun k => k ^ ((N - k) ^ 2)) (Finset.mem_Ico.mpr ⟨hm1, hmN⟩)

lemma F0_pos {N : ℕ} (hN : 2 ≤ N) : 0 < F0 N :=
  lt_of_lt_of_le (by positivity : 0 < 1 ^ ((N - 1) ^ 2)) (pow_le_F0 (le_refl 1) (by omega))

lemma phi_le_log_F0 {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    phi N m ≤ Real.log (F0 N : ℝ) := by
  have hle : ((m ^ ((N - m) ^ 2) : ℕ) : ℝ) ≤ (F0 N : ℝ) := Nat.cast_le.mpr (pow_le_F0 hm1 hmN)
  calc phi N m = Real.log (((m ^ ((N - m) ^ 2) : ℕ) : ℝ)) := by simp [phi, Real.log_pow]
    _ ≤ Real.log (F0 N : ℝ) := Real.log_le_log (by positivity) hle

lemma tendsto_log_nat : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_two_log_div_log :
    Tendsto (fun N : ℕ => Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x => by simp
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log (2 * x) / (2 * x))) atTop (nhds (2 * 0)) :=
    (h1.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)).const_mul 2
  rw [mul_zero] at h2
  refine (h2.comp tendsto_log_nat).congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 1] with N hN
  dsimp at hN ⊢; field_simp

lemma tendsto_pow_log_div_nat (k : ℕ) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ k / (N : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).congr fun x => by simp
  exact h1.comp tendsto_natCast_atTop_atTop

/-- Sharp lower bound on `log (F₀ N)` obtained by evaluating at `m = ⌊N / (2 log N)⌋`. -/
lemma eventually_log_F0_ge : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ^ 2 * (Real.log (N : ℝ) - Real.log (2 * Real.log (N : ℝ)) - 1 -
      4 * Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤ Real.log (F0 N : ℝ) := by
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 100,
    tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (tendsto_pow_log_div_nat 2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with N hL hrat hL2
  set L := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [L] at hL; linarith
    · exact Nat.cast_pos.mpr h
  have h2L : 0 < 2 * L := by linarith
  have hNL2 : 4 * L ^ 2 < (N : ℝ) := by
    have := (div_lt_iff₀ hNpos).mp hL2; linarith
  set m : ℕ := Nat.floor ((N : ℝ) / (2 * L))
  have hm_le : (m : ℝ) ≤ (N : ℝ) / (2 * L) := Nat.floor_le (by positivity)
  have hm_gt : (N : ℝ) / (2 * L) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hm_ge : (N : ℝ) / (2 * L) * (1 - 1 / L) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (2 * L ^ 2) := by
      rw [one_le_div (by positivity)]; nlinarith
    have heq : (N : ℝ) / (2 * L) * (1 - 1 / L) = (N : ℝ) / (2 * L) - (N : ℝ) / (2 * L ^ 2) := by
      field_simp
    linarith
  have hm1 : 1 ≤ m := by
    have : (2 : ℝ) ≤ (N : ℝ) / (2 * L) := by rw [le_div_iff₀ h2L]; nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  have hmN : m < N := by
    have : (m : ℝ) < (N : ℝ) := lt_of_le_of_lt hm_le (by rw [div_lt_iff₀ h2L]; nlinarith)
    exact_mod_cast this
  refine le_trans ?_ (phi_le_log_F0 hm1 hmN)
  have hlogm : L - Real.log (2 * L) - 2 / L ≤ Real.log (m : ℝ) := by
    have hx : 1 / 2 ≤ 1 - 1 / L := by
      have : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hxp : 0 < 1 - 1 / L := by linarith
    have h1 : Real.log ((N : ℝ) / (2 * L) * (1 - 1 / L)) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (mul_pos (div_pos hNpos h2L) hxp) hm_ge
    rw [Real.log_mul (div_pos hNpos h2L).ne' hxp.ne', Real.log_div hNpos.ne' h2L.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxp)
    rw [Real.log_inv] at h2
    have h3 : (1 - 1 / L)⁻¹ - 1 ≤ 2 / L := by
      rw [sub_le_iff_le_add', inv_le_iff_one_le_mul₀ hxp]
      have hLne : L ≠ 0 := by linarith
      have hprod : (1 + 2 / L) * (1 - 1 / L) = 1 + (L - 2) / L ^ 2 := by field_simp; ring
      rw [hprod]; linarith [show (0 : ℝ) ≤ (L - 2) / L ^ 2 from
        div_nonneg (by linarith) (sq_nonneg L)]
    linarith
  have hlog2L : 2 ≤ Real.log (2 * L) := by
    rw [Real.le_log_iff_exp_le h2L]
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hlogm_nn : 0 ≤ L - Real.log (2 * L) - 2 / L := by
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < L by linarith)).mp hrat
    have h2 : 2 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hnm2 : (N : ℝ) ^ 2 * (1 - 1 / L) ≤ ((N : ℝ) - (m : ℝ)) ^ 2 := by
    have hnm : (N : ℝ) * (1 - 1 / (2 * L)) ≤ (N : ℝ) - (m : ℝ) := by
      have : (N : ℝ) * (1 - 1 / (2 * L)) = (N : ℝ) - (N : ℝ) / (2 * L) := by ring
      linarith
    have hnn : 0 ≤ 1 - 1 / (2 * L) := by
      have : 1 / (2 * L) ≤ 1 / 2 := by rw [div_le_div_iff₀ h2L (by norm_num)]; linarith
      linarith
    have h1 : ((N : ℝ) * (1 - 1 / (2 * L))) ^ 2 ≤ ((N : ℝ) - (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnm 2
    have hid : ((N : ℝ) * (1 - 1 / (2 * L))) ^ 2 =
        (N : ℝ) ^ 2 * (1 - 1 / L) + (N : ℝ) ^ 2 / (4 * L ^ 2) := by field_simp; ring
    linarith [show (0 : ℝ) ≤ (N : ℝ) ^ 2 / (4 * L ^ 2) by positivity]
  dsimp [phi]
  calc (N : ℝ) ^ 2 * (L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L)
      ≤ (N : ℝ) ^ 2 * (1 - 1 / L) * (L - Real.log (2 * L) - 2 / L) := by
        suffices h : L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L ≤
            (1 - 1 / L) * (L - Real.log (2 * L) - 2 / L) by
          nlinarith [sq_nonneg (N : ℝ)]
        have heq : (1 - 1 / L) * (L - Real.log (2 * L) - 2 / L) =
            L - Real.log (2 * L) - 1 + (Real.log (2 * L) - 2) / L + 2 / L ^ 2 := by
          field_simp; ring
        rw [heq]
        have hpos1 : 0 ≤ (Real.log (2 * L) - 2) / L := div_nonneg (by linarith) (by linarith)
        have hpos2 : 0 ≤ 4 * Real.log (2 * L) / L := div_nonneg (by linarith) (by linarith)
        have hpos3 : 0 ≤ 2 / L ^ 2 := by positivity
        linarith
    _ ≤ ((N - m : ℕ) : ℝ) ^ 2 * (L - Real.log (2 * L) - 2 / L) :=
        by rw [Nat.cast_sub hmN.le]; exact mul_le_mul_of_nonneg_right hnm2 hlogm_nn
    _ ≤ ((N - m : ℕ) : ℝ) ^ 2 * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_left hlogm (sq_nonneg _)

private lemma phi_le_of_ratio {N m : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    (hLpos : 0 < Real.log (N : ℝ)) (hm1 : 1 ≤ m) (hmN : m < N) :
    let L := Real.log (N : ℝ)
    let c := (m : ℝ) * L / (N : ℝ)
    phi N m ≤ (N : ℝ) ^ 2 * (L - Real.log (2 * L) + Real.log (2 * c) - 2 * c +
      2 * c * (Real.log (2 * L) / L) - 2 * c * Real.log (2 * c) / L + c ^ 2 / L) := by
  intro L c
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hcpos : 0 < c := by positivity
  have hm_eq : (m : ℝ) = c * (N : ℝ) / L := by
    have : L ≠ 0 := hLpos.ne'; dsimp [c]; field_simp
  have hlogm : Real.log (m : ℝ) = L - Real.log (2 * L) + Real.log (2 * c) := by
    have : (m : ℝ) = (N : ℝ) / (2 * L) * (2 * c) := by rw [hm_eq]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity),
      Real.log_div hNpos.ne' (by positivity)]
  have hlogm_le : Real.log (m : ℝ) ≤ L := Real.log_le_log hmpos (Nat.cast_le.mpr hmN.le)
  have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) * (1 - c / L) := by
    rw [Nat.cast_sub hmN.le, hm_eq]; field_simp
  dsimp [phi]; rw [hsub]
  rw [show ((N : ℝ) * (1 - c / L)) ^ 2 * Real.log (m : ℝ) =
    (N : ℝ) ^ 2 * ((1 - 2 * c / L) * Real.log (m : ℝ) +
      (c / L) ^ 2 * Real.log (m : ℝ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (N : ℝ))
  have hcsq : (c / L) ^ 2 * Real.log (m : ℝ) ≤ c ^ 2 / L :=
    (mul_le_mul_of_nonneg_left hlogm_le (sq_nonneg _)).trans
      (le_of_eq (by have : L ≠ 0 := hLpos.ne'; field_simp))
  have hlin : (1 - 2 * c / L) * Real.log (m : ℝ) =
      L - Real.log (2 * L) + Real.log (2 * c) - 2 * c +
      2 * c * (Real.log (2 * L) / L) - 2 * c * Real.log (2 * c) / L := by
    have : L ≠ 0 := hLpos.ne'; rw [hlogm]; field_simp; ring
  linarith

private lemma neg_mul_log_le_one {u : ℝ} (hu : 0 < u) : -u * Real.log u ≤ 1 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu)
    rw [one_div, Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu.le
    rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at h2; linarith
  · nlinarith [Real.log_nonneg hu1.le]

private lemma log_le_half_sub_two {u : ℝ} (hu : 10 ≤ u) : Real.log u ≤ u / 2 - 2 := by
  have hsu : (3 : ℝ) < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt u / 3 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have hlog3 : Real.log 3 < 6 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  nlinarith [sq_nonneg (Real.sqrt u - 2)]

private lemma log_nine_tenths_bound : Real.log (9 / 10 : ℝ) + 1 / 10 ≤ -(1 / 200) := by
  rw [show Real.log (9 / 10 : ℝ) = -Real.log (10 / 9) by rw [← Real.log_inv]; norm_num]
  suffices h : Real.exp (21 / 200) ≤ 10 / 9 by
    have := Real.log_le_log (Real.exp_pos _) h; rw [Real.log_exp] at this; linarith
  have hb := Real.exp_bound (x := (21 / 200 : ℝ)) (by norm_num) (n := 3) (by norm_num)
  rw [abs_le] at hb
  simp [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb; linarith

private lemma log_eleven_tenths_bound : Real.log (11 / 10 : ℝ) - 1 / 10 ≤ -(1 / 250) := by
  suffices h : (11 / 10 : ℝ) ≤ Real.exp (24 / 250) by
    have := Real.log_le_log (by norm_num) h; rw [Real.log_exp] at this; linarith
  have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 250) 3
  simp [Finset.sum_range_succ, Nat.factorial] at this; linarith

private lemma log_ten_gt : (22 / 10 : ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (11 / 10) < 31 / 10 := by
    have hhalf : Real.exp (11 / 20 : ℝ) < 175 / 100 := by
      have hb := Real.exp_bound (x := (11 / 20 : ℝ))
        (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 5) (by norm_num)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 20), abs_le] at hb
      simp [Finset.sum_range_succ, Nat.factorial] at hb; norm_num at hb; linarith
    have hsq : Real.exp (11 / 10 : ℝ) = Real.exp (11 / 20) * Real.exp (11 / 20) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (11 / 20 : ℝ)]
  have hsq : Real.exp (22 / 10) = Real.exp (11 / 10) * Real.exp (11 / 10) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (11 / 10 : ℝ)]

private lemma phi_gap_hi {N m : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    (hL : 100000 < Real.log (N : ℝ))
    (hrat : Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ) < 1 / 40000)
    (hF0 : (N : ℝ) ^ 2 * (Real.log (N : ℝ) - Real.log (2 * Real.log (N : ℝ)) - 1 -
      4 * Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤ Real.log (F0 N : ℝ))
    (hpart4 : ∀ k : ℕ, 5 * (N : ℝ) / Real.log (N : ℝ) ≤ (k : ℝ) → k ≤ N / 3 →
      phi N k - Real.log (F0 N : ℝ) ≤ -(1 / 2) * (k : ℝ) * (N : ℝ) * Real.log (N : ℝ))
    (hm : 11 / 20 * (N : ℝ) / Real.log (N : ℝ) < (m : ℝ)) (hmN : m < N) :
    phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2 := by
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := by linarith only [hL]
  have herr : 4 * Real.log (2 * L) / L < 1 / 10000 := by
    rw [mul_div_assoc]; linarith only [hrat]
  rcases le_or_gt (m : ℝ) (5 * (N : ℝ) / L) with hm5 | hm5
  · have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm; linarith [show (0 : ℝ) < 11 / 20 * (N : ℝ) / L by positivity]
      · exact h
    have hp := phi_le_of_ratio hNpos hLpos hm1 hmN
    dsimp only at hp
    set c := (m : ℝ) * L / (N : ℝ)
    have hc_lo : 11 / 20 < c := by
      dsimp [c]; rw [lt_div_iff₀ hNpos]; linarith only [(div_lt_iff₀ hLpos).mp hm]
    have hc_hi : c ≤ 5 := by
      dsimp [c]; rw [div_le_iff₀ hNpos]; linarith only [(le_div_iff₀ hLpos).mp hm5]
    have hmono : Real.log (2 * c) - 2 * c ≤ Real.log (11 / 10) - 11 / 10 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 * c) / (11 / 10) by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1; linarith only [h1, hc_lo]
    have he1 : 2 * c * (Real.log (2 * L) / L) ≤ 1 / 4000 := by
      have hrl : 0 ≤ Real.log (2 * L) / L :=
        div_nonneg (Real.log_nonneg (by linarith only [hL])) hLpos.le
      nlinarith only [hc_hi, hc_lo, hrat, hrl]
    have he2 : 0 ≤ 2 * c * Real.log (2 * c) / L :=
      div_nonneg (mul_nonneg (by linarith only [hc_lo])
        (Real.log_nonneg (by linarith only [hc_lo]))) hLpos.le
    have he3 : c ^ 2 / L ≤ 1 / 4000 := by
      have hc25 : c ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (by linarith only [hc_lo]) hc_hi 2
      rw [div_le_iff₀ hLpos]; linarith only [hc25, hL]
    have hcore : L - Real.log (2 * L) + Real.log (2 * c) - 2 * c +
        2 * c * (Real.log (2 * L) / L) - 2 * c * Real.log (2 * c) / L + c ^ 2 / L -
        (L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L) ≤ -(1 / 300) := by
      linarith only [hmono, he1, he2, he3, herr, log_eleven_tenths_bound]
    have hm2 := mul_le_mul_of_nonneg_left hcore (sq_nonneg (N : ℝ))
    have hd := sub_le_sub hp hF0
    rw [← mul_sub] at hd
    exact (hd.trans hm2).trans (le_of_eq (by ring))
  · rcases le_or_gt m (N / 3) with hm3 | hm3
    · have h4 := hpart4 m hm5.le hm3
      have h5N : (5 : ℝ) * (N : ℝ) ^ 2 ≤ (m : ℝ) * (N : ℝ) * L := by
        have h1 := (div_lt_iff₀ hLpos).mp hm5
        have h2 := mul_le_mul_of_nonneg_right h1.le hNpos.le
        linarith only [h2, show 5 * (N : ℝ) * (N : ℝ) = 5 * (N : ℝ) ^ 2 by ring,
          show (m : ℝ) * L * (N : ℝ) = (m : ℝ) * (N : ℝ) * L by ring]
      linarith only [h4, h5N, sq_nonneg (N : ℝ)]
    · have hnm : ((N - m : ℕ) : ℝ) ≤ 2 / 3 * (N : ℝ) := by
        rw [Nat.cast_sub hmN.le]
        have h3m : N ≤ 3 * m := by omega
        have h3mr : (N : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h3m
        linarith only [h3mr]
      have hphi_49 : phi N m ≤ 4 / 9 * (N : ℝ) ^ 2 * L := by
        have h1 : ((N - m : ℕ) : ℝ) ^ 2 ≤ 4 / 9 * (N : ℝ) ^ 2 := by
          have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hnm 2
          linarith only [hp, show (2 / 3 * (N : ℝ)) ^ 2 = 4 / 9 * (N : ℝ) ^ 2 by ring]
        have h2 : Real.log (m : ℝ) ≤ L := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp; linarith only [hLpos]
          · exact Real.log_le_log (Nat.cast_pos.mpr hmpos) (Nat.cast_le.mpr hmN.le)
        rcases le_or_gt (Real.log (m : ℝ)) 0 with hneg | hpos
        · have h0 : phi N m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
          have hnn : 0 ≤ 4 / 9 * (N : ℝ) ^ 2 * L := by positivity
          linarith only [h0, hnn]
        · have hm2 := mul_le_mul h1 h2 hpos.le (by positivity)
          dsimp [phi]; linarith only [hm2]
      have hF0' : 1 / 2 * (N : ℝ) ^ 2 * L ≤ Real.log (F0 N : ℝ) := by
        have h1 : Real.log (2 * L) < 1 / 40000 * L := (div_lt_iff₀ hLpos).mp hrat
        have hcore : 1 / 2 * L ≤ L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L := by
          linarith only [h1, herr, hL]
        have hm2 := mul_le_mul_of_nonneg_left hcore (sq_nonneg (N : ℝ))
        linarith only [hm2, hF0,
          show (N : ℝ) ^ 2 * (1 / 2 * L) = 1 / 2 * (N : ℝ) ^ 2 * L by ring]
      have hN2L : (N : ℝ) ^ 2 * 100000 ≤ (N : ℝ) ^ 2 * L :=
        mul_le_mul_of_nonneg_left hL.le (sq_nonneg (N : ℝ))
      linarith only [hphi_49, hF0', hN2L, sq_nonneg (N : ℝ)]

/-- Strict concavity gaps of `φ(N, m) - log (F₀ N)` away from the peak `m ≈ N / (2 log N)`. -/
lemma eventually_phi_gaps : ∀ᶠ N : ℕ in atTop,
    let L := Real.log (N : ℝ)
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) < 9 / 20 * (N : ℝ) / L →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (N : ℝ) / (10 * L) →
      phi N m - Real.log (F0 N : ℝ) ≤
        -(1 / 5) * (N : ℝ) ^ 2 * Real.log ((N : ℝ) / ((m : ℝ) * L))) ∧
    (∀ m : ℕ, 11 / 20 * (N : ℝ) / L < (m : ℝ) → m < N →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2) ∧
    (∀ m : ℕ, 5 * (N : ℝ) / L ≤ (m : ℝ) → m ≤ N / 3 →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 2) * (m : ℝ) * (N : ℝ) * L) := by
  filter_upwards [eventually_log_F0_ge,
    tendsto_log_nat.eventually_gt_atTop 100000,
    tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40000))]
    with N hF0 hL hrat
  dsimp only at hF0 hL hrat ⊢
  set L := Real.log (N : ℝ)
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [L] at hL; linarith
    · exact h
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hLpos : 0 < L := by linarith
  have herr : 4 * Real.log (2 * L) / L < 1 / 10000 := by rw [mul_div_assoc]; linarith
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hrat_nn : 0 ≤ Real.log (2 * L) / L := div_nonneg (Real.log_nonneg (by linarith)) hLpos.le
  have hpart4 : ∀ m : ℕ, 5 * (N : ℝ) / L ≤ (m : ℝ) → m ≤ N / 3 →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 2) * (m : ℝ) * (N : ℝ) * L := by
    intro m hm hm3
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm; linarith [show (0 : ℝ) < 5 * (N : ℝ) / L by positivity]
      · exact h
    have hmN : m < N := by omega
    have hp := phi_le_of_ratio hNpos hLpos hm1 hmN
    dsimp only at hp
    set c := (m : ℝ) * L / (N : ℝ)
    have hc5 : 5 ≤ c := by dsimp [c]; rw [le_div_iff₀ hNpos]; linarith [(div_le_iff₀ hLpos).mp hm]
    have hcL : c ≤ L / 3 := by
      dsimp [c]; rw [div_le_div_iff₀ hNpos (by norm_num)]
      have : (3 : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 * m ≤ N by omega)
      nlinarith
    have hg : Real.log (2 * c) ≤ c - 2 := by
      linarith [log_le_half_sub_two (u := 2 * c) (by linarith)]
    have he1 : 2 * c * (Real.log (2 * L) / L) ≤ c / 1000 := by nlinarith
    have he2 : 0 ≤ 2 * c * Real.log (2 * c) / L :=
      div_nonneg (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * c by linarith)]) hLpos.le
    have he3 : c ^ 2 / L ≤ c / 3 := by rw [div_le_iff₀ hLpos]; nlinarith
    have hcore : L - Real.log (2 * L) + Real.log (2 * c) - 2 * c +
        2 * c * (Real.log (2 * L) / L) - 2 * c * Real.log (2 * c) / L + c ^ 2 / L -
        (L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L) ≤ -(1 / 2) * c := by linarith
    have hm2 := mul_le_mul_of_nonneg_left hcore (sq_nonneg (N : ℝ))
    have heq : (N : ℝ) ^ 2 * (-(1 / 2) * c) = -(1 / 2) * (m : ℝ) * (N : ℝ) * L := by
      dsimp [c]; field_simp
    linarith
  refine ⟨?_, ?_, ?_, hpart4⟩
  · intro m hm1 hm
    have hmN : m < N := Nat.cast_lt.mp
      (lt_of_lt_of_le hm (by rw [div_le_iff₀ hLpos]; nlinarith))
    have hp := phi_le_of_ratio hNpos hLpos hm1 hmN
    dsimp only at hp
    set c := (m : ℝ) * L / (N : ℝ)
    have hcpos : 0 < c := by positivity
    have hc : c < 9 / 20 := by
      dsimp [c]; rw [div_lt_iff₀ hNpos]; linarith [(lt_div_iff₀ hLpos).mp hm]
    have hmono : Real.log (2 * c) - 2 * c ≤ Real.log (9 / 10) - 9 / 10 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 * c) / (9 / 10) by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1; linarith
    have he1 : 2 * c * (Real.log (2 * L) / L) ≤ 1 / 4000 := by nlinarith
    have he2 : -(2 * c * Real.log (2 * c) / L) ≤ 1 / 10000 := by
      rw [← neg_div, div_le_iff₀ hLpos]
      have := neg_mul_log_le_one (show 0 < 2 * c by positivity); linarith
    have he3 : c ^ 2 / L ≤ 1 / 10000 := by rw [div_le_iff₀ hLpos]; nlinarith
    have hcore : L - Real.log (2 * L) + Real.log (2 * c) - 2 * c +
        2 * c * (Real.log (2 * L) / L) - 2 * c * Real.log (2 * c) / L + c ^ 2 / L -
        (L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L) ≤ -(1 / 300) := by
      linarith [log_nine_tenths_bound]
    have hm2 := mul_le_mul_of_nonneg_left hcore (sq_nonneg (N : ℝ))
    linarith
  · intro m hm1 hm
    have hmN : m < N := Nat.cast_lt.mp
      (lt_of_le_of_lt hm (by rw [div_lt_iff₀ (by positivity)]; nlinarith))
    have hp := phi_le_of_ratio hNpos hLpos hm1 hmN
    dsimp only at hp
    set c := (m : ℝ) * L / (N : ℝ)
    have hcpos : 0 < c := by positivity
    have hc : c ≤ 1 / 10 := by
      dsimp [c]; rw [div_le_iff₀ hNpos]
      have := (le_div_iff₀ (show (0 : ℝ) < 10 * L by positivity)).mp hm; linarith
    rw [show (N : ℝ) / ((m : ℝ) * L) = c⁻¹ by dsimp [c]; rw [inv_div]]
    have hcinv : 10 ≤ c⁻¹ := by
      rw [show (10 : ℝ) = (1 / 10 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ hcpos hc
    have hlogc : (22 / 10 : ℝ) ≤ Real.log c⁻¹ :=
      log_ten_gt.le.trans (Real.log_le_log (by norm_num) hcinv)
    have hlog2c : Real.log (2 * c) = Real.log 2 - Real.log c⁻¹ := by
      rw [Real.log_mul (by norm_num) hcpos.ne', Real.log_inv]; ring
    have he1 : 2 * c * (Real.log (2 * L) / L) ≤ 1 / 4000 := by nlinarith
    have he2 : -(2 * c * Real.log (2 * c) / L) ≤ 1 / 1000 := by
      rw [← neg_div, div_le_iff₀ hLpos]
      have := neg_mul_log_le_one (show 0 < 2 * c by positivity); linarith
    have he3 : c ^ 2 / L ≤ 1 / 1000 := by rw [div_le_iff₀ hLpos]; nlinarith
    have hcore : L - Real.log (2 * L) + Real.log (2 * c) - 2 * c +
        2 * c * (Real.log (2 * L) / L) - 2 * c * Real.log (2 * c) / L + c ^ 2 / L -
        (L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L) ≤ -(1 / 5) * Real.log c⁻¹ := by
      have : Real.log (2 * c) - 2 * c - (-(1 / 5) * Real.log c⁻¹) ≤ -(106 / 100) := by linarith
      linarith
    have hm2 := mul_le_mul_of_nonneg_left hcore (sq_nonneg (N : ℝ))
    linarith
  · exact fun m hm hmN => phi_gap_hi hNpos hL hrat hF0 hpart4 hm hmN

end AsymptoticsF0

/-! ### Section 3: Large-`m` labelled semigroups (`|A_max| < (1 - ε) N`) -/

section LargeM

/-- The set of all labelled semigroups (associative binary operations) on `Fin N`. -/
noncomputable def allSemigroups (N : ℕ) : Finset (Fin N → Fin N → Fin N) :=
  letI := Classical.decPred (@Assoc N)
  Finset.univ.filter Assoc

/-- `A ⊆ Fin N` is multiplicatively independent for `op` if `(A * A) ∩ A = ∅`. -/
def IsMulIndep {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, op x y ∉ A

/-- Maximum cardinality of a multiplicatively independent subset of `Fin N` for `op`. -/
noncomputable def maxIndepCard {N : ℕ} (op : Fin N → Fin N → Fin N) : ℕ :=
  letI := Classical.decPred (IsMulIndep op)
  ((Finset.univ : Finset (Fin N)).powerset.filter (IsMulIndep op)).sup Finset.card

/-- There always exists a multiplicatively independent subset achieving `maxIndepCard op`. -/
lemma exists_maxIndep {N : ℕ} (op : Fin N → Fin N → Fin N) :
    ∃ A : Finset (Fin N), IsMulIndep op A ∧ A.card = maxIndepCard op := by
  classical
  let fam := ((Finset.univ : Finset (Fin N)).powerset.filter (IsMulIndep op))
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  exact ⟨A, (Finset.mem_filter.mp hA).2, hsup.symm⟩

lemma card_le_maxIndepCard {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (hA : IsMulIndep op A) : A.card ≤ maxIndepCard op := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hA⟩)

/-- Fixed threshold denominator `Dε = 10 ^ 50` (so `ε = 1 / 10 ^ 50`). -/
@[irreducible] def Dε : ℕ := 10 ^ 50

/-- Real threshold `ε = 1 / 10 ^ 50`. -/
noncomputable def epsR : ℝ := 1 / (10 : ℝ) ^ 50

lemma epsR_pos : 0 < epsR := by unfold epsR; positivity

/-- Non-self left image of `g` inside `R`: `{z ∈ R | ∃ y ∈ R, y ≠ z ∧ op g y = z}`. -/
def leftHit {N : ℕ} (op : Fin N → Fin N → Fin N) (g : Fin N)
    (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun z => ∃ y ∈ R, y ≠ z ∧ op g y = z

/-- Non-self right image of `g` inside `R`: `{z ∈ R | ∃ y ∈ R, y ≠ z ∧ op y g = z}`. -/
def rightHit {N : ℕ} (op : Fin N → Fin N → Fin N) (g : Fin N)
    (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun z => ∃ y ∈ R, y ≠ z ∧ op y g = z

/-- Every product `op x y` with `x, y ∈ R` lies in `Rᶜ ∪ leftHit op x R ∪ {y}`. -/
lemma mem_compl_or_leftHit_or_self {N : ℕ} (op : Fin N → Fin N → Fin N)
    (R : Finset (Fin N)) {x y : Fin N} (_hx : x ∈ R) (hy : y ∈ R) :
    op x y ∈ Rᶜ ∪ leftHit op x R ∪ {y} := by
  classical
  by_cases hR : op x y ∈ R
  · by_cases heq : y = op x y
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq.symm)
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simp only [leftHit, Finset.mem_filter]
      exact ⟨hR, y, hy, heq, rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_compl.mpr hR))

/-- A single left-compression step record: generator `g`, removed subset `Z`, and the full row
and column of `g`. -/
abbrev CompStep (N : ℕ) := Fin N × Finset (Fin N) × (Fin N → Fin N) × (Fin N → Fin N)

/-- Validity of a sequence of left-compression steps of block size `K` starting from `R`. -/
def ValidSteps {N : ℕ} (op : Fin N → Fin N → Fin N) (K : ℕ) :
    Finset (Fin N) → List (CompStep N) → Finset (Fin N) → Prop
  | R, [], R_end => R_end = R ∧ ∀ g : Fin N, (leftHit op g R).card < 3 * K
  | R, (g, Z, row, col) :: rest, R_end =>
      Z ⊆ R ∧ Z.card = K ∧ row = op g ∧ col = (fun a => op a g) ∧
      (∀ z ∈ Z, ∃ y ∈ R \ Z, op g y = z) ∧ ValidSteps op K (R \ Z) rest R_end

/-- Greedy construction of a valid left-compression sequence of block size `K ≥ 1`. -/
lemma exists_validSteps {N : ℕ} (op : Fin N → Fin N → Fin N) {K : ℕ} (hK : 1 ≤ K) :
    ∀ R : Finset (Fin N), ∃ (steps : List (CompStep N)) (R_end : Finset (Fin N)),
      ValidSteps op K R steps R_end ∧ R_end ⊆ R ∧
      steps.length * K + R_end.card = R.card := by
  classical
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    classical
    by_cases hex : ∃ g : Fin N, 3 * K ≤ (leftHit op g R).card
    · obtain ⟨g, hg⟩ := hex
      have hf_all : ∀ z : Fin N, ∃ y : Fin N,
          z ∈ leftHit op g R → y ∈ R ∧ y ≠ z ∧ op g y = z := fun z => by
        by_cases h : ∃ y ∈ R, y ≠ z ∧ op g y = z
        · rcases h with ⟨y, hy⟩; exact ⟨y, fun _ => hy⟩
        · exact ⟨z, fun hz => absurd (Finset.mem_filter.mp hz).2 h⟩
      choose f hf using hf_all
      obtain ⟨Z, hZsub, hZcard, hZind⟩ :=
        exists_indep_one f K (leftHit op g R) (fun z hz => (hf z hz).2.1) hg
      have hZR : Z ⊆ R := hZsub.trans (Finset.filter_subset _ _)
      have hcard' : (R \ Z).card = n - K := by
        rw [Finset.card_sdiff_of_subset hZR, hn, hZcard]
      have hlt_n : n - K < n := by have := Finset.card_le_card hZR; omega
      obtain ⟨rest, R_end, hv, hsub, hlen⟩ := ih (n - K) hlt_n (R \ Z) hcard'
      refine ⟨(g, Z, fun z => op g z, fun u => op u g) :: rest, R_end,
        ⟨hZR, hZcard, rfl, rfl, fun z hz =>
          ⟨f z, Finset.mem_sdiff.mpr ⟨(hf z (hZsub hz)).1, hZind z hz⟩,
           (hf z (hZsub hz)).2.2⟩, hv⟩,
        hsub.trans Finset.sdiff_subset, ?_⟩
      · simp only [List.length_cons]
        have hsd : (R \ Z).card + K = R.card := by
          rw [Finset.card_sdiff_of_subset hZR, hZcard]
          have : K ≤ R.card := hZcard ▸ Finset.card_le_card hZR
          omega
        rw [← hn]; nlinarith
    · push Not at hex
      exact ⟨[], R, ⟨rfl, fun x => hex x⟩, Finset.Subset.rfl, by simp [hn]⟩

/-- Zero-circularity reconstruction: two associative operations sharing a valid step sequence and
agreeing on `R_end × R_end` are identical on all of `Fin N × Fin N`. -/
lemma eq_of_validSteps {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N}
    (ha₁ : Assoc op₁) (ha₂ : Assoc op₂) {K : ℕ} :
    ∀ {R R₁ R₂ : Finset (Fin N)} {steps : List (CompStep N)},
      ValidSteps op₁ K R steps R₁ → ValidSteps op₂ K R steps R₂ →
      (∀ x ∈ R₁, ∀ y ∈ R₁, op₁ x y = op₂ x y) →
      R₁ = R₂ ∧ (∀ x ∈ R, ∀ y ∈ R₁, op₁ x y = op₂ x y) ∧
        ((∀ c : Fin N, ∀ u ∈ R₁, op₁ c u = op₂ c u) → ∀ a : Fin N, ∀ y ∈ R, op₁ a y = op₂ a y)
  | R, R₁, R₂, [], hv₁, hv₂, hagree => by
    rcases hv₁ with ⟨rfl, _⟩; rcases hv₂ with ⟨rfl, _⟩
    exact ⟨rfl, hagree, fun hall a y hy => hall a y hy⟩
  | R, R₁, R₂, (g, Z, row, col) :: rest, hv₁, hv₂, hagree => by
    rcases hv₁ with ⟨_, _, hrow₁, hcol₁, hwit₁, hrest₁⟩
    rcases hv₂ with ⟨_, _, hrow₂, hcol₂, _, hrest₂⟩
    obtain ⟨hReq, hphase1, hphase2⟩ := eq_of_validSteps ha₁ ha₂ hrest₁ hrest₂ hagree
    have hp1 : ∀ x ∈ R, ∀ y ∈ R₁, op₁ x y = op₂ x y := by
      intro x hx y hy
      by_cases hxZ : x ∈ Z
      · obtain ⟨w, hw, hgw⟩ := hwit₁ x hxZ
        have hgw₂ : op₂ g w = x := by rw [← hrow₂, hrow₁, hgw]
        calc op₁ x y = op₁ (op₁ g w) y := by rw [hgw]
          _ = op₁ g (op₁ w y) := ha₁ g w y
          _ = op₂ g (op₁ w y) := by rw [← hrow₁, hrow₂]
          _ = op₂ g (op₂ w y) := by rw [hphase1 w hw y hy]
          _ = op₂ (op₂ g w) y := (ha₂ g w y).symm
          _ = op₂ x y := by rw [hgw₂]
      · exact hphase1 x (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩) y hy
    refine ⟨hReq, hp1, fun hall a y hy => ?_⟩
    by_cases hyZ : y ∈ Z
    · obtain ⟨w, hw, hgw⟩ := hwit₁ y hyZ
      have hgw₂ : op₂ g w = y := by rw [← hrow₂, hrow₁, hgw]
      have hcol_eq : op₁ a g = op₂ a g := congr_fun (hcol₁.symm.trans hcol₂) a
      calc op₁ a y = op₁ a (op₁ g w) := by rw [hgw]
        _ = op₁ (op₁ a g) w := (ha₁ a g w).symm
        _ = op₂ (op₁ a g) w := hphase2 hall (op₁ a g) w hw
        _ = op₂ (op₂ a g) w := by rw [hcol_eq]
        _ = op₂ a (op₂ g w) := ha₂ a g w
        _ = op₂ a y := by rw [hgw₂]
    · exact hphase2 hall a y (Finset.mem_sdiff.mpr ⟨hy, hyZ⟩)

lemma op_eq_of_validSteps_univ {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N}
    (ha₁ : Assoc op₁) (ha₂ : Assoc op₂) {K : ℕ} {R₁ R₂ : Finset (Fin N)}
    {steps : List (CompStep N)}
    (hv₁ : ValidSteps op₁ K Finset.univ steps R₁)
    (hv₂ : ValidSteps op₂ K Finset.univ steps R₂)
    (hagree : ∀ x ∈ R₁, ∀ y ∈ R₁, op₁ x y = op₂ x y) : op₁ = op₂ := by
  obtain ⟨_, hp1, hp2⟩ := eq_of_validSteps ha₁ ha₂ hv₁ hv₂ hagree
  exact funext fun a => funext fun b =>
    hp2 (fun c u hu => hp1 c (Finset.mem_univ c) u hu) a b (Finset.mem_univ b)

/-- Number of step tuples of fixed length `t` is at most `(N * 2^N * N^(2N)) ^ t`. -/
lemma card_compSteps_len_le (N t : ℕ) :
    Fintype.card (Fin t → CompStep N) ≤ (N * 2 ^ N * N ^ (2 * N)) ^ t := by
  have hstep : Fintype.card (CompStep N) = N * 2 ^ N * N ^ (2 * N) := by
    simp only [CompStep, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun]
    rw [two_mul, pow_add]; ring
  rw [Fintype.card_fun, Fintype.card_fin, hstep]

/-- Subset-of-size-`≤ 3K` bound: `{E ⊆ univ : E.card ≤ s}` has size at most `(N + 1) ^ s`. -/
lemma card_small_subsets_le (N s : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter fun E => E.card ≤ s).card ≤
      (N + 1) ^ s := by
  classical
  let decode : (Fin s → Option (Fin N)) → Finset (Fin N) := fun f =>
    (Finset.univ.image f).biUnion fun o => match o with | none => ∅ | some x => {x}
  have hsurj : ((Finset.univ : Finset (Finset (Fin N))).filter fun E => E.card ≤ s) ⊆
      Finset.univ.image decode := by
    intro E hE
    have hEs : E.card ≤ s := (Finset.mem_filter.mp hE).2
    let l := E.toList
    have hlen : l.length ≤ s := by simpa [l] using hEs
    let f : Fin s → Option (Fin N) := fun i => l[i.1]?
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    ext x
    simp only [decode, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o, ⟨i, rfl⟩, hxo⟩
      cases hfi : f i with
      | none => simp [hfi] at hxo
      | some y =>
        simp only [hfi, Finset.mem_singleton] at hxo
        have hmem : x ∈ l := List.mem_of_getElem? (hxo ▸ hfi)
        exact Finset.mem_toList.mp hmem
    · intro hx
      have hxl : x ∈ l := Finset.mem_toList.mpr hx
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hxl
      refine ⟨some x, ⟨⟨idx, by omega⟩, ?_⟩, Finset.mem_singleton_self x⟩
      simp [f, List.getElem?_eq_getElem hidx, hget]
  calc ((Finset.univ : Finset (Finset (Fin N))).filter fun E => E.card ≤ s).card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin s → Option (Fin N))).card := Finset.card_image_le
    _ = (N + 1) ^ s := by simp [Fintype.card_option]

/-- Conditioning on the family `x ↦ leftHit op x R` (each of size `≤ 3 * K`) multiplies the fiber
bound by at most `(N + 1) ^ (3 * K * N)`. -/
lemma card_leftHit_family_le {N : ℕ} (S : Finset (Fin N → Fin N → Fin N))
    (R : Finset (Fin N)) (K : ℕ)
    (hsmall : ∀ op ∈ S, ∀ x : Fin N, (leftHit op x R).card ≤ 3 * K) :
    (S.image (fun op : Fin N → Fin N → Fin N => fun x : Fin N => leftHit op x R)).card ≤
      (N + 1) ^ (3 * K * N) := by
  let small := (Finset.univ : Finset (Finset (Fin N))).filter fun E => E.card ≤ 3 * K
  have h1 := card_image_restrict_le S Finset.univ
    (fun op x => leftHit op x R) (fun _ => small) ((N + 1) ^ (3 * K))
    (fun op hop x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall op hop x⟩)
    (fun _ _ => card_small_subsets_le N (3 * K))
  let e : ({x // x ∈ (Finset.univ : Finset (Fin N))} → Finset (Fin N)) ≃
      (Fin N → Finset (Fin N)) :=
    { toFun := fun f x => f ⟨x, Finset.mem_univ x⟩
      invFun := fun f x => f x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : S.image (fun op => fun x : Fin N => leftHit op x R) =
      (S.image fun op => fun x : {x // x ∈ (Finset.univ : Finset (Fin N))} =>
        leftHit op x.1 R).image e := by rw [Finset.image_image]; rfl
  rw [heq, Finset.card_image_of_injective _ e.injective]
  exact h1.trans (by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul])

/-- Direct bound on a `R`-compressed fiber with fixed `steps`, `R`, and `E_x = leftHit op x R`:
given any further fiber `F` whose operations are associative with the same valid `steps` ending at
`R` and same `leftHit · · R`, `(R × R)`-palette bounding applies with size `≤ w + 3 * K + 1`. -/
lemma card_fiber_basic_le {N K : ℕ} (F : Finset (Fin N → Fin N → Fin N))
    (steps : List (CompStep N)) (R : Finset (Fin N)) (E : Fin N → Finset (Fin N))
    (hF : ∀ op ∈ F, Assoc op ∧ ValidSteps op K Finset.univ steps R ∧
      (∀ x, leftHit op x R = E x))
    (hE : ∀ x, (E x).card ≤ 3 * K) :
    F.card ≤ (Rᶜ.card + 3 * K + 1) ^ (R.card ^ 2) := by
  let I := R ×ˢ R
  let P : Fin N × Fin N → Finset (Fin N) := fun p => Rᶜ ∪ E p.1 ∪ {p.2}
  have hB : ∀ p ∈ I, (P p).card ≤ Rᶜ.card + 3 * K + 1 := fun p _ => by
    have h1 := Finset.card_union_le (Rᶜ ∪ E p.1) {p.2}
    have h2 := Finset.card_union_le Rᶜ (E p.1)
    have h3 := hE p.1
    rw [Finset.card_singleton] at h1; dsimp only [P]; omega
  calc F.card ≤ ∏ _p ∈ I, (Rᶜ.card + 3 * K + 1) := by
        refine card_le_prod_of_palette F I (fun op p => op p.1 p.2) P _
          (fun op₁ h₁ op₂ h₂ hag => op_eq_of_validSteps_univ (hF op₁ h₁).1 (hF op₂ h₂).1
            (hF op₁ h₁).2.1 (hF op₂ h₂).2.1
            (fun x hx y hy => hag (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)))
          (fun op hop p hp => by
            rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
            simpa [P, (hF op hop).2.2 p.1] using mem_compl_or_leftHit_or_self op R hx hy)
          hB
    _ = (Rᶜ.card + 3 * K + 1) ^ (R.card ^ 2) := by
        rw [Finset.prod_const, Finset.card_product, sq]

private lemma card_fiber_largeM_c4a_le {N K : ℕ}
    (F F_C4a : Finset (Fin N → Fin N → Fin N))
    (R W : Finset (Fin N)) (E : Fin N → Finset (Fin N))
    (Pal0 : Fin N × Fin N → Finset (Fin N))
    (k₄ : ℕ)
    (hassoc : ∀ op ∈ F, Assoc op)
    (heqF : ∀ a ∈ F, ∀ b ∈ F, (∀ x ∈ R, ∀ y ∈ R, a x y = b x y) → a = b)
    (hPal0_mem : ∀ op ∈ F, ∀ x ∈ R, ∀ y ∈ R, op x y ∈ Pal0 (x, y))
    (hPal0_def : ∀ p, Pal0 p = W ∪ E p.1 ∪ {p.2})
    (hPal0_card : ∀ p, (Pal0 p).card ≤ W.card + 3 * K + 1)
    (hE : ∀ x, (E x).card ≤ 3 * K)
    (hC4a_sub : ∀ op ∈ F_C4a, op ∈ F)
    (hsel : ∀ op ∈ F_C4a, ∃ E' ⊆ R, E'.card = k₄ ∧
      ∀ e ∈ E', op e e = e ∧ (W.filter fun u => op e u = u).card ≤ 9 * W.card / 10) :
    F_C4a.card ≤ 2 ^ N * 2 ^ (k₄ * W.card) *
      (9 * W.card / 10 + 3 * K + 1) ^ (k₄ * R.card) *
      (W.card + 3 * K + 1) ^ ((R.card - k₄) * R.card) := by
  set w := W.card; set r := R.card; set B := w + 3 * K + 1
  let Fe : (Fin N → Fin N → Fin N) → Fin N → Finset (Fin N) := fun op e =>
    W.filter fun u => op e u = u
  let E'of : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    if h : op ∈ F_C4a then (hsel op h).choose else ∅
  rw [mul_assoc (2 ^ N), mul_assoc (2 ^ N)]
  refine card_le_mul_of_key F_C4a E'of (2 ^ N) _
    ((card_image_subset_le F_C4a Finset.univ E'of fun _ _ => Finset.subset_univ _).trans
      (by simp)) fun op₀ hop₀ => ?_
  set E₀ := E'of op₀
  have hE0 : E₀ ⊆ R ∧ E₀.card = k₄ := by
    have hs := (hsel op₀ hop₀).choose_spec
    have heq : E₀ = (hsel op₀ hop₀).choose := by simp [E₀, E'of, dif_pos hop₀]
    exact ⟨heq ▸ hs.1, heq ▸ hs.2.1⟩
  let S₁ := F_C4a.filter fun op => E'of op = E₀
  let Feof : (Fin N → Fin N → Fin N) → ({e // e ∈ E₀} → Finset (Fin N)) := fun op e =>
    Fe op e.1
  rw [mul_assoc]
  refine card_le_mul_of_key S₁ Feof (2 ^ (k₄ * w)) _ ?_ fun op₁ hop₁ => ?_
  · have h1 := card_image_restrict_le S₁ E₀ Fe (fun _ => W.powerset) (2 ^ w)
      (fun _ _ _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
      (fun _ _ => by rw [Finset.card_powerset])
    rwa [hE0.2, ← pow_mul, mul_comm w k₄] at h1
  · rcases Finset.mem_filter.mp hop₁ with ⟨hop₁C, hE₁⟩
    have hsp₁ := (hsel op₁ hop₁C).choose_spec
    have heq₁ : (hsel op₁ hop₁C).choose = E₀ := by simpa [E'of, dif_pos hop₁C] using hE₁
    let Bsmall := 9 * w / 10 + 3 * K + 1
    let Pal : Fin N × Fin N → Finset (Fin N) := fun p =>
      if p.1 ∈ E₀ then Fe op₁ p.1 ∪ E p.1 ∪ {p.2} else Pal0 p
    let Bf : Fin N × Fin N → ℕ := fun p => if p.1 ∈ E₀ then Bsmall else B
    refine (card_le_prod_of_palette _ (R ×ˢ R) (fun op p => op p.1 p.2) Pal Bf
      (fun a ha b hb hag => heqF a
        (hC4a_sub a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
        b (hC4a_sub b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
        fun x hx y hy => hag (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)) ?_ ?_).trans ?_
    · intro a ha p hp
      rcases Finset.mem_filter.mp ha with ⟨ha1, haFe⟩
      rcases Finset.mem_filter.mp ha1 with ⟨haC, haE⟩
      have haF : a ∈ F := hC4a_sub a haC
      rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      dsimp [Pal]
      split_ifs with hxE
      · have hm := hPal0_mem a haF p.1 hx p.2 hy
        rw [hPal0_def] at hm
        simp only [Finset.mem_union] at hm ⊢
        rcases hm with (hW | hEx) | hself
        · have hspa := (hsel a haC).choose_spec
          have heqa : (hsel a haC).choose = E₀ := by
            dsimp only [E'of] at haE; rwa [dif_pos haC] at haE
          have hidem : a p.1 p.1 = p.1 := (hspa.2.2 p.1 (heqa.symm ▸ hxE)).1
          have hfix : a p.1 (a p.1 p.2) = a p.1 p.2 := by
            rw [← hassoc a haF, hidem]
          have hmem : a p.1 p.2 ∈ Fe op₁ p.1 := by
            have hfeq : Fe a p.1 = Fe op₁ p.1 := congr_fun haFe ⟨p.1, hxE⟩
            rw [← hfeq]; exact Finset.mem_filter.mpr ⟨hW, hfix⟩
          exact Or.inl (Or.inl hmem)
        · exact Or.inl (Or.inr hEx)
        · exact Or.inr hself
      · exact hPal0_mem a haF p.1 hx p.2 hy
    · intro p _
      dsimp [Pal, Bf]
      split_ifs with hxE
      · have h1 := Finset.card_union_le (Fe op₁ p.1 ∪ E p.1) {p.2}
        have h2 := Finset.card_union_le (Fe op₁ p.1) (E p.1)
        have h3 : (Fe op₁ p.1).card ≤ 9 * w / 10 := (hsp₁.2.2 p.1 (heq₁.symm ▸ hxE)).2
        have h4 := hE p.1; rw [Finset.card_singleton] at h1; dsimp [Bsmall]; omega
      · exact hPal0_card p
    · have hsplit : R ×ˢ R = (E₀ ×ˢ R) ∪ ((R \ E₀) ×ˢ R) := by
        ext p; simp only [Finset.mem_product, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨hx, hy⟩ => if h : p.1 ∈ E₀ then Or.inl ⟨h, hy⟩ else Or.inr ⟨⟨hx, h⟩, hy⟩,
          fun h => by rcases h with ⟨hx, hy⟩ | ⟨⟨hx, _⟩, hy⟩; exacts [⟨hE0.1 hx, hy⟩, ⟨hx, hy⟩]⟩
      have hdisj : Disjoint (E₀ ×ˢ R) ((R \ E₀) ×ˢ R) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).1).2 (Finset.mem_product.mp hp1).1
      rw [hsplit, Finset.prod_union hdisj]
      have hp1 : ∏ p ∈ E₀ ×ˢ R, Bf p = Bsmall ^ (k₄ * r) := by
        calc ∏ p ∈ E₀ ×ˢ R, Bf p = ∏ _p ∈ E₀ ×ˢ R, Bsmall :=
              Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_product.mp hp).1
          _ = Bsmall ^ (k₄ * r) := by rw [Finset.prod_const, Finset.card_product, hE0.2]
      have hp2 : ∏ p ∈ (R \ E₀) ×ˢ R, Bf p = B ^ ((r - k₄) * r) := by
        calc ∏ p ∈ (R \ E₀) ×ˢ R, Bf p = ∏ _p ∈ (R \ E₀) ×ˢ R, B :=
              Finset.prod_congr rfl fun p hp =>
                if_neg (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2
          _ = B ^ ((r - k₄) * r) := by
              rw [Finset.prod_const, Finset.card_product, Finset.card_sdiff_of_subset hE0.1,
                hE0.2]
      rw [hp1, hp2]

private lemma card_fiber_largeM_c4b_le {N K : ℕ} (hN : 1 ≤ N)
    (F F_C4b : Finset (Fin N → Fin N → Fin N))
    (R : Finset (Fin N)) (E : Fin N → Finset (Fin N))
    (Pal0 : Fin N × Fin N → Finset (Fin N))
    (hassoc : ∀ op ∈ F, Assoc op)
    (heqF : ∀ a ∈ F, ∀ b ∈ F, (∀ x ∈ R, ∀ y ∈ R, a x y = b x y) → a = b)
    (hPal0_mem : ∀ op ∈ F, ∀ x ∈ R, ∀ y ∈ R, op x y ∈ Pal0 (x, y))
    (hPal0_def : ∀ p, Pal0 p = Rᶜ ∪ E p.1 ∪ {p.2})
    (hPal0_card : ∀ p, (Pal0 p).card ≤ Rᶜ.card + 3 * K + 1)
    (hE : ∀ x, (E x).card ≤ 3 * K)
    (hsub : ∀ op ∈ F_C4b, op ∈ F)
    (hsel : ∀ op ∈ F_C4b, ∃ e ∈ R, op e e = e ∧
      (R.filter fun x => op e x = x).card ≤ N / 10 ∧
      9 * Rᶜ.card / 10 < (Rᶜ.filter fun u => op e u = u).card) :
    F_C4b.card ≤ N * N ^ N * N ^ (Rᶜ.card * R.card) *
      (Rᶜ.card - 9 * Rᶜ.card / 10 + 3 * K + 2) ^ ((R.card - N / 10 - 3 * K) * R.card) *
      (Rᶜ.card + 3 * K + 1) ^ (R.card ^ 2 - (R.card - N / 10 - 3 * K) * R.card) := by
  classical
  set W := Rᶜ; set w := W.card; set r := R.card; set B := w + 3 * K + 1
  let Fe : (Fin N → Fin N → Fin N) → Fin N → Finset (Fin N) := fun op e =>
    W.filter fun u => op e u = u
  let z0 : Fin N := ⟨0, hN⟩
  let eof : (Fin N → Fin N → Fin N) → Fin N := fun op =>
    if h : op ∈ F_C4b then (hsel op h).choose else z0
  let key : (Fin N → Fin N → Fin N) →
      Fin N × (Fin N → Fin N) × ({p // p ∈ W ×ˢ R} → Fin N) := fun op =>
    (eof op, op (eof op), fun p => op p.1.1 p.1.2)
  rw [mul_assoc (N * N ^ N * N ^ (w * r))]
  refine card_le_mul_of_key F_C4b key (N * N ^ N * N ^ (w * r)) _
    ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans (le_of_eq (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_product, ← mul_assoc])))
    fun op₀ hop₀ => ?_
  have hsp₀ := (hsel op₀ hop₀).choose_spec
  set e₀ := eof op₀
  have he₀_eq : e₀ = (hsel op₀ hop₀).choose := by simp [e₀, eof, dif_pos hop₀]
  have hidem₀ : op₀ e₀ e₀ = e₀ := he₀_eq ▸ hsp₀.2.1
  have hfix : (R.filter fun x => op₀ e₀ x = x).card ≤ N / 10 := he₀_eq ▸ hsp₀.2.2.1
  have hFe₀ : 9 * w / 10 + 1 ≤ (Fe op₀ e₀).card := he₀_eq ▸ hsp₀.2.2.2
  have hop₀F : op₀ ∈ F := hsub op₀ hop₀
  set Fix₀ := R.filter fun z => op₀ e₀ z = z
  have hFixR : Fix₀ ⊆ R := Finset.filter_subset _ _
  -- Because `e₀` is idempotent, for EVERY `x ∈ R`, either `op₀ e₀ x ∈ W` or `op₀ e₀ x ∈ Fix₀`!
  have himg : ∀ x ∈ R, op₀ e₀ x ∈ W ∨ op₀ e₀ x ∈ Fix₀ := fun x _ => by
    by_cases hW : op₀ e₀ x ∈ W
    · exact Or.inl hW
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.notMem_compl.mp hW, ?_⟩)
      rw [← hassoc op₀ hop₀F e₀ e₀ x, hidem₀]
  -- Condition on `op` on `Fix₀ ×ˢ R` in `Pal0` (`≤ B ^ (Fix₀.card * r)` choices), then every
  -- remaining cell in `(R \ Fix₀) ×ˢ R` lies in a single fiber of `op₀ e₀` on `W` (plus `E ∪ {y}`)!
  set Bsm := w - 9 * w / 10 + 3 * K + 1
  set S₁ := F_C4b.filter fun op => key op = key op₀
  refine (card_le_pow_mul_of_restrict S₁ (Fix₀ ×ˢ R) (fun op p => op p.1 p.2) Pal0 B
    (Bsm ^ ((r - Fix₀.card) * r))
    (fun a ha p hp => hPal0_mem a (hsub a (Finset.mem_filter.mp ha).1)
      p.1 (hFixR (Finset.mem_product.mp hp).1) p.2 (Finset.mem_product.mp hp).2)
    (fun p _ => hPal0_card p) fun op₁ hop₁ => ?_).trans ?_
  · rw [Finset.filter_congr_decidable]
    set S₂ := S₁.filter fun op => ∀ p ∈ Fix₀ ×ˢ R, op p.1 p.2 = op₁ p.1 p.2
    let Pal : Fin N × Fin N → Finset (Fin N) := fun p =>
      (W.filter fun u => op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2) ∪ E p.1 ∪ {p.2}
    have hkey₁ := (Finset.mem_filter.mp hop₁).2
    simp only [key, Prod.mk.injEq] at hkey₁
    refine (card_le_prod_of_palette S₂ ((R \ Fix₀) ×ˢ R) (fun op p => op p.1 p.2) Pal
      (fun _ => Bsm)
      (fun a ha b hb hag => heqF a (hsub a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
        b (hsub b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1) fun x hx y hy => by
          by_cases hxF : x ∈ Fix₀
          · have hp : (x, y) ∈ Fix₀ ×ˢ R := Finset.mem_product.mpr ⟨hxF, hy⟩
            exact ((Finset.mem_filter.mp ha).2 _ hp).trans ((Finset.mem_filter.mp hb).2 _ hp).symm
          · exact hag (x, y) (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxF⟩, hy⟩))
      ?_ ?_).trans (by
        rw [Finset.prod_const, Finset.card_product, Finset.card_sdiff_of_subset hFixR])
    · intro a ha p hp
      rcases Finset.mem_filter.mp ha with ⟨ha1, haFix⟩
      rcases Finset.mem_filter.mp ha1 with ⟨haC, haK⟩
      have haF : a ∈ F := hsub a haC
      rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      have hxR : p.1 ∈ R := (Finset.mem_sdiff.mp hx).1
      simp only [key, Prod.mk.injEq] at haK
      rcases haK with ⟨hae, harow, haWR⟩
      have hrow : ∀ u, a e₀ u = op₀ e₀ u := fun u => by have := congr_fun harow u; rwa [hae] at this
      have hm := hPal0_mem a haF p.1 hxR p.2 hy; rw [hPal0_def] at hm
      simp only [Pal, Finset.mem_union] at hm ⊢
      rcases hm with (hW | hEx) | hself
      · refine Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hW, ?_⟩))
        calc op₀ e₀ (a p.1 p.2) = a e₀ (a p.1 p.2) := (hrow _).symm
          _ = a (a e₀ p.1) p.2 := (hassoc a haF e₀ p.1 p.2).symm
          _ = a (op₀ e₀ p.1) p.2 := by rw [hrow]
          _ = op₁ (op₀ e₀ p.1) p.2 := by
              rcases himg p.1 hxR with huW | huF
              · exact (congr_fun haWR ⟨(op₀ e₀ p.1, p.2), Finset.mem_product.mpr ⟨huW, hy⟩⟩).trans
                  (congr_fun hkey₁.2.2 ⟨(op₀ e₀ p.1, p.2), Finset.mem_product.mpr ⟨huW, hy⟩⟩).symm
              · exact haFix (op₀ e₀ p.1, p.2) (Finset.mem_product.mpr ⟨huF, hy⟩)
      · exact Or.inl (Or.inr hEx)
      · exact Or.inr hself
    · intro p _
      have hfib : (W.filter fun u => op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2).card ≤
          w + 1 - (Fe op₀ e₀).card :=
        card_fiber_le_of_fix W (Fe op₀ e₀) (op₀ e₀) _
          (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2)
      have h1 := Finset.card_union_le
        ((W.filter fun u => op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2) ∪ E p.1) {p.2}
      have h2 := Finset.card_union_le
        (W.filter fun u => op₀ e₀ u = op₁ (op₀ e₀ p.1) p.2) (E p.1)
      have h3 := hE p.1; rw [Finset.card_singleton] at h1
      dsimp only [Pal, Bsm]
      omega
  · -- Monotonicity: since `Bsm ≤ B` and `r - N/10 - 3*K ≤ r - Fix₀.card`, trade `Bsm` for `B`!
    rw [Finset.card_product]
    set t₀ := r - N / 10 - 3 * K
    set d := (r - Fix₀.card) - t₀
    have hsplit : r - Fix₀.card = t₀ + d := by omega
    have hsum : Fix₀.card * r + d * r = r ^ 2 - t₀ * r := by
      have hf_le : Fix₀.card ≤ r := Finset.card_le_card hFixR
      have ht_le : t₀ ≤ r - Fix₀.card := by omega
      have hfd : Fix₀.card + d = r - t₀ := by omega
      calc Fix₀.card * r + d * r = (Fix₀.card + d) * r := (Nat.add_mul _ _ _).symm
        _ = (r - t₀) * r := by rw [hfd]
        _ = r ^ 2 - t₀ * r := by rw [Nat.sub_mul, sq]
    have hBsm_le : Bsm ≤ B := by dsimp only [Bsm, B]; omega
    calc B ^ (Fix₀.card * r) * Bsm ^ ((r - Fix₀.card) * r)
        = B ^ (Fix₀.card * r) * (Bsm ^ (t₀ * r) * Bsm ^ (d * r)) := by
            rw [hsplit, Nat.add_mul, pow_add]
      _ ≤ B ^ (Fix₀.card * r) * (Bsm ^ (t₀ * r) * B ^ (d * r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBsm_le _))
      _ = Bsm ^ (t₀ * r) * B ^ (r ^ 2 - t₀ * r) := by
            rw [← hsum, pow_add]; ring
      _ ≤ (w - 9 * w / 10 + 3 * K + 2) ^ (t₀ * r) * B ^ (r ^ 2 - t₀ * r) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp only [Bsm]; omega) _)

/-- Fixed-`R`, fixed-`E` combinatorial upper bound when every `op ∈ F` has `maxIndepCard op < a_cut`
and `w = Rᶜ.card` lies in the middle window: decomposes `F` into the 7 subcases `HL, HR, C1, C2,
C3a, C3b, C4a, C4b` and bounds each explicitly! -/
lemma card_fiber_largeM_middle_le {N K : ℕ} (F : Finset (Fin N → Fin N → Fin N))
    (steps : List (CompStep N)) (R : Finset (Fin N)) (E : Fin N → Finset (Fin N))
    (hN : 1 ≤ N)
    (hF : ∀ op ∈ F, Assoc op ∧ ValidSteps op K Finset.univ steps R ∧
      (∀ x, leftHit op x R = E x) ∧ Dε * maxIndepCard op < (Dε - 1) * N)
    (hE : ∀ x, (E x).card ≤ 3 * K)
    (hw_small : 10 * Dε * Rᶜ.card ≤ N)
    (_hK_small : 30 * K ≤ N) :
    let w := Rᶜ.card
    let r := R.card
    let B := w + 3 * K + 1
    let h_thr := N / (10 * Dε)
    let c_thr := N / (6 * Dε)
    F.card ≤
      -- (HL) & (HR): |H_L| ≥ h_thr or |H_R| ≥ h_thr
      2 * (2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10))) +
      -- (C1): |P| ≥ c_thr, k₁ = c_thr / 5 rows deleted
      (2 ^ N * N ^ (2 * (c_thr / 5)) * N ^ (2 * w * N) * B ^ ((r - c_thr / 5) * r)) +
      -- (C2): |L| ≥ c_thr, k₂ = c_thr / 3 rows restricted to ≤ N / 10 + 3 * K entries
      (2 ^ N * N ^ (c_thr / 3) * N ^ (2 * w * N) *
        B ^ ((r - c_thr / 3) * r + (c_thr / 3) * (N / 10 + 3 * K))) +
      -- (C3a): ∃ g, |E_R(g, R)| > N / 10, k₃ = N / 30 cols deleted
      (N * 2 ^ N * N ^ N * B ^ (r * (r - N / 30))) +
      -- (C3b): |M| ≥ c_thr and ∀ g, |E_R(g, R)| ≤ N / 10, k₂ = c_thr / 3 cols restricted to ≤ N/5
      (2 ^ N * N ^ (c_thr / 3) * N ^ (2 * w * N) *
        B ^ (r * (r - c_thr / 3) + (c_thr / 3) * (2 * (N / 10)))) +
      -- (C4a): ≥ c_thr / 2 idempotents with |Fix_L(e) ∩ W| ≤ 9 w / 10
      (2 ^ N * 2 ^ ((c_thr / 2) * w) * (9 * w / 10 + 3 * K + 1) ^ ((c_thr / 2) * r) *
        B ^ ((r - c_thr / 2) * r)) +
      -- (C4b): ∃ e* ∈ E \ H_L with |Fix_L(e*) ∩ W| > 9 w / 10
      (N * N ^ N * N ^ (w * r) * (w - 9 * w / 10 + 3 * K + 2) ^ ((r - N / 10 - 3 * K) * r) *
        B ^ (r ^ 2 - (r - N / 10 - 3 * K) * r)) := by
  classical
  intro w r B h_thr c_thr
  have hwr : w + r = N := by
    dsimp [w, r]; simp [Finset.card_compl_add_card]
  have hBpos : 1 ≤ B := by dsimp [B]; omega
  let W := Rᶜ
  have hWcard : W.card = w := rfl
  let border : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ W) ∪ (W ×ˢ Finset.univ)
  have hborder_card : border.card ≤ 2 * w * N := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, hWcard]
    linarith
  let HLof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    R.filter fun y => N / 10 < (R.filter fun z => op y z = z).card
  let HRof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    R.filter fun x => N / 10 < (R.filter fun z => op z x = z).card
  let F_HL := F.filter fun op => h_thr ≤ (HLof op).card
  let F_HR := F.filter fun op => h_thr ≤ (HRof op).card
  let F' := F.filter fun op => (HLof op).card < h_thr ∧ (HRof op).card < h_thr
  let R1of : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op => R \ (HLof op ∪ HRof op)
  let Pof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    (R1of op).filter fun v => ∃ x ∈ R1of op, ∃ y ∈ R1of op, x ≠ v ∧ y ≠ v ∧ op x y = v
  let Lof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    (R1of op).filter fun v => ∃ y ∈ R1of op, y ≠ v ∧ op v y = v
  let Mof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    (R1of op).filter fun v => ∃ x ∈ R1of op, x ≠ v ∧ op x v = v
  let Eof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    (R1of op).filter fun v => op v v = v
  let F_C1 := F'.filter fun op => c_thr ≤ (Pof op).card
  let F_C2 := F'.filter fun op => c_thr ≤ (Lof op).card
  let F_C3a := F'.filter fun op => ∃ g : Fin N, N / 10 < (rightHit op g R).card
  let F_C3b := F'.filter fun op =>
    c_thr ≤ (Mof op).card ∧ ∀ g : Fin N, (rightHit op g R).card ≤ N / 10
  let Fe : (Fin N → Fin N → Fin N) → Fin N → Finset (Fin N) := fun op e =>
    W.filter fun u => op e u = u
  let F_C4a := F'.filter fun op =>
    c_thr / 2 ≤ ((Eof op).filter fun e => (Fe op e).card ≤ 9 * w / 10).card
  let F_C4b := F'.filter fun op => ∃ e ∈ Eof op, 9 * w / 10 < (Fe op e).card
  -- Step 1: F is covered by the 8 sub-families!
  have hcov : F ⊆ F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a ∪ F_C3b ∪ F_C4a ∪ F_C4b := by
    intro op hop
    simp only [Finset.mem_union]
    by_cases h1 : h_thr ≤ (HLof op).card
    · have : op ∈ F_HL := Finset.mem_filter.mpr ⟨hop, h1⟩; tauto
    by_cases h2 : h_thr ≤ (HRof op).card
    · have : op ∈ F_HR := Finset.mem_filter.mpr ⟨hop, h2⟩; tauto
    have hop' : op ∈ F' := Finset.mem_filter.mpr ⟨hop, Nat.lt_of_not_le h1, Nat.lt_of_not_le h2⟩
    -- Show A₀ = R1 \ (P ∪ L ∪ M ∪ E) is multiplicatively independent!
    let A0 := R1of op \ (Pof op ∪ Lof op ∪ Mof op ∪ Eof op)
    have hind : IsMulIndep op A0 := by
      intro x hx y hy hxy
      have hxR : x ∈ R1of op := (Finset.mem_sdiff.mp hx).1
      have hyR : y ∈ R1of op := (Finset.mem_sdiff.mp hy).1
      rcases Finset.mem_sdiff.mp hxy with ⟨hvR, hvnot⟩
      apply hvnot; simp only [Finset.mem_union]
      by_cases hxv : x = op x y
      · by_cases hyv : y = op x y
        · right; exact Finset.mem_filter.mpr ⟨hvR, by
            have h1 : op (op x y) (op x y) = op x y := by
              nth_rw 1 [← hxv]; nth_rw 1 [← hyv]
            exact h1⟩
        · left; left; right
          exact Finset.mem_filter.mpr ⟨hvR, y, hyR, hyv, by
            have h1 : op (op x y) y = op x y := by nth_rw 1 [← hxv]
            exact h1⟩
      · by_cases hyv : y = op x y
        · left; right
          exact Finset.mem_filter.mpr ⟨hvR, x, hxR, hxv, by
            have h1 : op x (op x y) = op x y := by nth_rw 1 [← hyv]
            exact h1⟩
        · left; left; left
          exact Finset.mem_filter.mpr ⟨hvR, x, hxR, y, hyR, hxv, hyv, rfl⟩
    have hA0 : Dε * A0.card < (Dε - 1) * N :=
      lt_of_le_of_lt (Nat.mul_le_mul_left Dε (card_le_maxIndepCard hind)) (hF op hop).2.2.2
    have hR1 : r - 2 * h_thr ≤ (R1of op).card := by
      have hs := Finset.le_card_sdiff (HLof op ∪ HRof op) R
      have hu := Finset.card_union_le (HLof op) (HRof op)
      dsimp [R1of, r] at *; omega
    have h4 : c_thr ≤ (Pof op).card ∨ c_thr ≤ (Lof op).card ∨
        c_thr ≤ (Mof op).card ∨ c_thr ≤ (Eof op).card := by
      have hs := Finset.le_card_sdiff (Pof op ∪ Lof op ∪ Mof op ∪ Eof op) (R1of op)
      have hu1 := Finset.card_union_le (Pof op ∪ Lof op ∪ Mof op) (Eof op)
      have hu2 := Finset.card_union_le (Pof op ∪ Lof op) (Mof op)
      have hu3 := Finset.card_union_le (Pof op) (Lof op)
      have hr2 : r ≤ 2 * h_thr + (R1of op).card := by
        have := hR1; omega
      have ha2 : (R1of op).card ≤
          (Pof op).card + (Lof op).card + (Mof op).card + (Eof op).card + A0.card := by
        have h1 : (R1of op).card - (Pof op ∪ Lof op ∪ Mof op ∪ Eof op).card ≤ A0.card := hs
        have h2 : (Pof op ∪ Lof op ∪ Mof op ∪ Eof op).card ≤
            (Pof op).card + (Lof op).card + (Mof op).card + (Eof op).card := by
          linarith [hu1, hu2, hu3]
        exact (Nat.le_add_of_sub_le h1).trans (by linarith)
      have hDε : 10 ≤ Dε := by unfold Dε; norm_num
      have hht : 10 * Dε * h_thr ≤ N := Nat.mul_div_le N (10 * Dε)
      have hct : 6 * Dε * c_thr ≤ N := Nat.mul_div_le N (6 * Dε)
      by_contra h
      have hlt : (Pof op).card < c_thr ∧ (Lof op).card < c_thr ∧
          (Mof op).card < c_thr ∧ (Eof op).card < c_thr :=
        ⟨Nat.lt_of_not_le fun a => h (Or.inl a), Nat.lt_of_not_le fun b => h (Or.inr (Or.inl b)),
         Nat.lt_of_not_le fun h3 => h (Or.inr (Or.inr (Or.inl h3))),
         Nat.lt_of_not_le fun h4 => h (Or.inr (Or.inr (Or.inr h4)))⟩
      have hbd : ∀ x, x < c_thr → 6 * Dε * x ≤ N := fun x hx =>
        (Nat.mul_le_mul_left (6 * Dε) hx.le).trans hct
      have hp := hbd _ hlt.1; have hl := hbd _ hlt.2.1
      have hm := hbd _ hlt.2.2.1; have he := hbd _ hlt.2.2.2
      have hsum : 30 * Dε * r ≤ 30 * (2 * (Dε * h_thr)) +
          5 * (6 * Dε * (Pof op).card + 6 * Dε * (Lof op).card +
               6 * Dε * (Mof op).card + 6 * Dε * (Eof op).card) + 30 * (Dε * A0.card) := by
        have := Nat.mul_le_mul_left (30 * Dε) (hr2.trans (Nat.add_le_add_left ha2 _))
        exact this.trans (le_of_eq (by ring))
      have hht' : 10 * (Dε * h_thr) ≤ N := by rwa [mul_assoc] at hht
      have hsub1 : (Dε - 1) * N + N = Dε * N := by
        have hd1 : 1 ≤ Dε := le_trans (by norm_num) hDε
        have h0 := Nat.add_mul (Dε - 1) 1 N
        rw [one_mul, Nat.sub_add_cancel hd1] at h0; exact h0.symm
      have hrw : r + Rᶜ.card = N := by
        have := Finset.card_add_card_compl R; dsimp only [r]; omega
      have hDr : Dε * r + Dε * Rᶜ.card = Dε * N := by rw [← mul_add, hrw]
      have hw' : 10 * (Dε * Rᶜ.card) ≤ N := by have := hw_small; rwa [mul_assoc] at this
      have hmulr : 30 * (Dε * r) = 30 * Dε * r := (mul_assoc 30 Dε r).symm
      linarith
    rcases h4 with hP | hL | hM | hE4
    · have : op ∈ F_C1 := Finset.mem_filter.mpr ⟨hop', hP⟩; tauto
    · have : op ∈ F_C2 := Finset.mem_filter.mpr ⟨hop', hL⟩; tauto
    · by_cases h3a : ∃ g : Fin N, N / 10 < (rightHit op g R).card
      · have : op ∈ F_C3a := Finset.mem_filter.mpr ⟨hop', h3a⟩; tauto
      · push Not at h3a
        have : op ∈ F_C3b := Finset.mem_filter.mpr ⟨hop', hM, h3a⟩; tauto
    · by_cases h4b : ∃ e ∈ Eof op, 9 * w / 10 < (Fe op e).card
      · have : op ∈ F_C4b := Finset.mem_filter.mpr ⟨hop', h4b⟩; tauto
      · push Not at h4b
        have hfilt : (Eof op).filter (fun e => (Fe op e).card ≤ 9 * w / 10) = Eof op :=
          Finset.filter_true_of_mem h4b
        have : op ∈ F_C4a := Finset.mem_filter.mpr ⟨hop', by rw [hfilt]; omega⟩
        tauto
  -- Generic uniqueness helper inside F
  have heqF : ∀ op₁ ∈ F, ∀ op₂ ∈ F, (∀ x ∈ R, ∀ y ∈ R, op₁ x y = op₂ x y) → op₁ = op₂ :=
    fun op₁ h₁ op₂ h₂ => op_eq_of_validSteps_univ (hF op₁ h₁).1 (hF op₂ h₂).1
      (hF op₁ h₁).2.1 (hF op₂ h₂).2.1
  let Pal0 : Fin N × Fin N → Finset (Fin N) := fun p => W ∪ E p.1 ∪ {p.2}
  have hPal0_mem : ∀ op ∈ F, ∀ x ∈ R, ∀ y ∈ R, op x y ∈ Pal0 (x, y) := fun op hop x hx y hy => by
    simpa [Pal0, W, (hF op hop).2.2.1 x] using mem_compl_or_leftHit_or_self op R hx hy
  have hPal0_card : ∀ p : Fin N × Fin N, (Pal0 p).card ≤ B := fun p => by
    have h1 := Finset.card_union_le (W ∪ E p.1) {p.2}
    have h2 := Finset.card_union_le W (E p.1)
    have h3 := hE p.1; rw [Finset.card_singleton] at h1
    dsimp only [Pal0]; change (W ∪ E p.1 ∪ {p.2}).card ≤ w + 3 * K + 1; omega
  -- Bound (HL)
  have hb_HL : F_HL.card ≤ 2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10)) := by
    have hsel : ∀ op ∈ F_HL, ∃ H ⊆ R, H.card = h_thr ∧
        ∀ y ∈ H, N / 10 ≤ (R.filter fun z => op y z = z).card := fun op hop => by
      obtain ⟨H, hHsub, hHc⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hop).2
      exact ⟨H, hHsub.trans (Finset.filter_subset _ _), hHc,
        fun y hy => Nat.le_of_lt (Finset.mem_filter.mp (hHsub hy)).2⟩
    let Hof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
      if h : op ∈ F_HL then (hsel op h).choose else ∅
    rw [mul_assoc]
    refine card_le_mul_of_key F_HL Hof (2 ^ N) _
      ((card_image_subset_le F_HL Finset.univ Hof fun _ _ => Finset.subset_univ _).trans
        (by simp)) fun op₀ hop₀ => ?_
    set H₀ := Hof op₀
    have hH0 : H₀ ⊆ R ∧ H₀.card = h_thr ∧
        ∀ op ∈ F_HL, Hof op = H₀ → ∀ y ∈ H₀, N / 10 ≤ (R.filter fun z => op y z = z).card := by
      have hs0 := (hsel op₀ hop₀).choose_spec
      have heq0 : H₀ = (hsel op₀ hop₀).choose := by simp [H₀, Hof, dif_pos hop₀]
      refine ⟨heq0 ▸ hs0.1, heq0 ▸ hs0.2.1, fun op hop hH => ?_⟩
      have hsp := (hsel op hop).choose_spec
      have : (hsel op hop).choose = H₀ := by simpa [Hof, dif_pos hop] using hH
      exact this ▸ hsp.2.2
    let Fixof : (Fin N → Fin N → Fin N) → ({y // y ∈ H₀} → Finset (Fin N)) := fun op y =>
      R.filter fun z => op y.1 z = z
    let S₁ := F_HL.filter fun op => Hof op = H₀
    refine card_le_mul_of_key S₁ Fixof (2 ^ (h_thr * N)) (B ^ (r ^ 2 - h_thr * (N / 10))) ?_ ?_
    · have : (S₁.image Fixof).card ≤ (2 ^ N) ^ H₀.card := by
        refine (Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_finset,
          Fintype.card_fin, Fintype.card_coe]
      rwa [hH0.2.1, ← pow_mul, mul_comm N h_thr] at this
    · intro op₁ hop₁
      rcases Finset.mem_filter.mp hop₁ with ⟨hop₁F, hHop₁⟩
      let Z : Finset (Fin N × Fin N) := H₀.biUnion fun y =>
        (R.filter fun z => op₁ y z = z).map
          ⟨fun z => (y, z), fun _ _ h => (Prod.mk.inj h).2⟩
      have hZsub : Z ⊆ R ×ˢ R := by
        intro p hp
        simp only [Z, Finset.mem_biUnion, Finset.mem_map] at hp
        rcases hp with ⟨y, hy, z, hz, rfl⟩
        exact Finset.mem_product.mpr ⟨hH0.1 hy, (Finset.mem_filter.mp hz).1⟩
      have hZcard : h_thr * (N / 10) ≤ Z.card := by
        rw [Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 => by
          simp only [Finset.mem_map] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h.symm).1)]
        calc h_thr * (N / 10) = ∑ _y ∈ H₀, (N / 10) := by
              rw [Finset.sum_const, smul_eq_mul, hH0.2.1]
          _ ≤ ∑ y ∈ H₀, ((R.filter fun z => op₁ y z = z).map _).card :=
              Finset.sum_le_sum fun y hy => by
                rw [Finset.card_map]; exact hH0.2.2 op₁ hop₁F hHop₁ y hy
      let I := (R ×ˢ R) \ Z
      refine (card_le_prod_of_palette _ I (fun op p => op p.1 p.2) Pal0 (fun _ => B) ?_ ?_
        (fun p _ => hPal0_card p)).trans ?_
      · intro a ha b hb hag
        rcases Finset.mem_filter.mp ha with ⟨ha1, haFix⟩
        rcases Finset.mem_filter.mp hb with ⟨hb1, hbFix⟩
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
        have hbF : b ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1
        refine heqF a haF b hbF fun x hx y hy => ?_
        by_cases hxy : (x, y) ∈ Z
        · simp only [Z, Finset.mem_biUnion, Finset.mem_map] at hxy
          rcases hxy with ⟨x', hx', y', hy', heqp⟩
          rcases Prod.mk.inj heqp with ⟨rfl, rfl⟩
          have hay : y' ∈ Fixof a ⟨x', hx'⟩ := by rw [congr_fun haFix ⟨x', hx'⟩]; exact hy'
          have hby : y' ∈ Fixof b ⟨x', hx'⟩ := by rw [congr_fun hbFix ⟨x', hx'⟩]; exact hy'
          exact (Finset.mem_filter.mp hay).2.trans (Finset.mem_filter.mp hby).2.symm
        · exact hag (x, y) (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
      · intro a ha p hp
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp ha).1).1).1
        rcases Finset.mem_product.mp (Finset.sdiff_subset hp) with ⟨hx, hy⟩
        exact hPal0_mem a haF p.1 hx p.2 hy
      · rw [Finset.prod_const, Finset.card_sdiff_of_subset hZsub, Finset.card_product, ← sq]
        exact Nat.pow_le_pow_right hBpos (by dsimp [r]; omega)
  -- Bound (HR) (completely symmetric)
  have hb_HR : F_HR.card ≤ 2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10)) := by
    have hsel : ∀ op ∈ F_HR, ∃ H ⊆ R, H.card = h_thr ∧
        ∀ x ∈ H, N / 10 ≤ (R.filter fun z => op z x = z).card := fun op hop => by
      obtain ⟨H, hHsub, hHc⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hop).2
      exact ⟨H, hHsub.trans (Finset.filter_subset _ _), hHc,
        fun x hx => Nat.le_of_lt (Finset.mem_filter.mp (hHsub hx)).2⟩
    let Hof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
      if h : op ∈ F_HR then (hsel op h).choose else ∅
    rw [mul_assoc]
    refine card_le_mul_of_key F_HR Hof (2 ^ N) _
      ((card_image_subset_le F_HR Finset.univ Hof fun _ _ => Finset.subset_univ _).trans
        (by simp)) fun op₀ hop₀ => ?_
    set H₀ := Hof op₀
    have hH0 : H₀ ⊆ R ∧ H₀.card = h_thr ∧
        ∀ op ∈ F_HR, Hof op = H₀ → ∀ x ∈ H₀, N / 10 ≤ (R.filter fun z => op z x = z).card := by
      have hs0 := (hsel op₀ hop₀).choose_spec
      have heq0 : H₀ = (hsel op₀ hop₀).choose := by simp [H₀, Hof, dif_pos hop₀]
      refine ⟨heq0 ▸ hs0.1, heq0 ▸ hs0.2.1, fun op hop hH => ?_⟩
      have hsp := (hsel op hop).choose_spec
      have : (hsel op hop).choose = H₀ := by simpa [Hof, dif_pos hop] using hH
      exact this ▸ hsp.2.2
    let Fixof : (Fin N → Fin N → Fin N) → ({x // x ∈ H₀} → Finset (Fin N)) := fun op x =>
      R.filter fun z => op z x.1 = z
    let S₁ := F_HR.filter fun op => Hof op = H₀
    refine card_le_mul_of_key S₁ Fixof (2 ^ (h_thr * N)) (B ^ (r ^ 2 - h_thr * (N / 10))) ?_ ?_
    · have : (S₁.image Fixof).card ≤ (2 ^ N) ^ H₀.card :=
        (Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
          (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_finset,
            Fintype.card_fin, Fintype.card_coe])
      rwa [hH0.2.1, ← pow_mul, mul_comm N h_thr] at this
    · intro op₁ hop₁
      rcases Finset.mem_filter.mp hop₁ with ⟨hop₁F, hHop₁⟩
      let Z : Finset (Fin N × Fin N) := H₀.biUnion fun x =>
        (R.filter fun z => op₁ z x = z).map
          ⟨fun z => (z, x), fun _ _ h => (Prod.mk.inj h).1⟩
      have hZsub : Z ⊆ R ×ˢ R := by
        intro p hp
        simp only [Z, Finset.mem_biUnion, Finset.mem_map] at hp
        rcases hp with ⟨x, hx, z, hz, rfl⟩
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hz).1, hH0.1 hx⟩
      have hZcard : h_thr * (N / 10) ≤ Z.card := by
        rw [Finset.card_biUnion (fun x₁ _ x₂ _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 => by
          simp only [Finset.mem_map] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h.symm).2)]
        calc h_thr * (N / 10) = ∑ _x ∈ H₀, (N / 10) := by
              rw [Finset.sum_const, smul_eq_mul, hH0.2.1]
          _ ≤ ∑ x ∈ H₀, ((R.filter fun z => op₁ z x = z).map _).card :=
              Finset.sum_le_sum fun x hx => by
                rw [Finset.card_map]; exact hH0.2.2 op₁ hop₁F hHop₁ x hx
      let I := (R ×ˢ R) \ Z
      refine (card_le_prod_of_palette _ I (fun op p => op p.1 p.2) Pal0 (fun _ => B) ?_ ?_
        (fun p _ => hPal0_card p)).trans ?_
      · intro a ha b hb hag
        rcases Finset.mem_filter.mp ha with ⟨ha1, haFix⟩
        rcases Finset.mem_filter.mp hb with ⟨hb1, hbFix⟩
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
        have hbF : b ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1
        refine heqF a haF b hbF fun x hx y hy => ?_
        by_cases hxy : (x, y) ∈ Z
        · simp only [Z, Finset.mem_biUnion, Finset.mem_map] at hxy
          rcases hxy with ⟨y', hy', x', hx', heqp⟩
          rcases Prod.mk.inj heqp with ⟨rfl, rfl⟩
          have hax : x' ∈ Fixof a ⟨y', hy'⟩ := by rw [congr_fun haFix ⟨y', hy'⟩]; exact hx'
          have hbx : x' ∈ Fixof b ⟨y', hy'⟩ := by rw [congr_fun hbFix ⟨y', hy'⟩]; exact hx'
          exact (Finset.mem_filter.mp hax).2.trans (Finset.mem_filter.mp hbx).2.symm
        · exact hag (x, y) (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
      · intro a ha p hp
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp ha).1).1).1
        rcases Finset.mem_product.mp (Finset.sdiff_subset hp) with ⟨hx, hy⟩
        exact hPal0_mem a haF p.1 hx p.2 hy
      · rw [Finset.prod_const, Finset.card_sdiff_of_subset hZsub, Finset.card_product, ← sq]
        exact Nat.pow_le_pow_right hBpos (by dsimp [r]; omega)
  -- Bound (C1): |P| ≥ c_thr, delete k₁ = c_thr / 5 rows of R × R
  have hb_C1 : F_C1.card ≤
      2 ^ N * N ^ (2 * (c_thr / 5)) * N ^ (2 * w * N) * B ^ ((r - c_thr / 5) * r) := by
    set k₁ := c_thr / 5
    have hsel : ∀ op ∈ F_C1, ∃ Z ⊆ R, Z.card = k₁ ∧
        ∀ v ∈ Z, ∃ x ∈ R \ Z, ∃ y ∈ R \ Z, op x y = v := fun op hop => by
      have hcard : 5 * k₁ ≤ (Pof op).card :=
        (Nat.mul_div_le c_thr 5).trans (Finset.mem_filter.mp hop).2
      have hex : ∀ v, (∃ x ∈ R1of op, ∃ y ∈ R1of op, x ≠ v ∧ y ≠ v ∧ op x y = v) →
          ∃ p : Fin N × Fin N, p.1 ∈ R1of op ∧ p.2 ∈ R1of op ∧ p.1 ≠ v ∧ p.2 ≠ v ∧
            op p.1 p.2 = v := fun v ⟨x, hx, y, hy, h1, h2, h3⟩ => ⟨(x, y), hx, hy, h1, h2, h3⟩
      let z0 : Fin N := ⟨0, hN⟩
      let wp : Fin N → Fin N × Fin N := fun v =>
        if h : ∃ x ∈ R1of op, ∃ y ∈ R1of op, x ≠ v ∧ y ≠ v ∧ op x y = v
        then (hex v h).choose else (z0, z0)
      obtain ⟨Z, hZP, hZc, hZind⟩ := exists_indep_two (fun v => (wp v).1) (fun v => (wp v).2)
        k₁ (Pof op) (fun v hv => by
          have h := (Finset.mem_filter.mp hv).2
          simp only [wp, dif_pos h]
          exact ⟨(hex v h).choose_spec.2.2.1, (hex v h).choose_spec.2.2.2.1⟩) hcard
      have hZR : Z ⊆ R := hZP.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      refine ⟨Z, hZR, hZc, fun v hv => ?_⟩
      have h := (Finset.mem_filter.mp (hZP hv)).2
      have hsp := (hex v h).choose_spec
      have hind := hZind v hv
      simp only [wp, dif_pos h] at hind
      exact ⟨(hex v h).choose.1, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hsp.1, hind.1⟩,
        (hex v h).choose.2, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hsp.2.1, hind.2⟩,
        hsp.2.2.2.2⟩
    let Zof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
      if h : op ∈ F_C1 then (hsel op h).choose else ∅
    rw [mul_assoc (2 ^ N), mul_assoc (2 ^ N)]
    refine card_le_mul_of_key F_C1 Zof (2 ^ N) _
      ((card_image_subset_le F_C1 Finset.univ Zof fun _ _ => Finset.subset_univ _).trans
        (by simp)) fun op₀ hop₀ => ?_
    set Z₀ := Zof op₀
    have hZ0 : Z₀ ⊆ R ∧ Z₀.card = k₁ := by
      have hs := (hsel op₀ hop₀).choose_spec
      have heq : Z₀ = (hsel op₀ hop₀).choose := by simp [Z₀, Zof, dif_pos hop₀]
      exact ⟨heq ▸ hs.1, heq ▸ hs.2.1⟩
    let S₁ := F_C1.filter fun op => Zof op = Z₀
    have hwit : ∀ op ∈ S₁, ∀ v : {v // v ∈ Z₀},
        ∃ p : Fin N × Fin N, p.1 ∈ R \ Z₀ ∧ p.2 ∈ R \ Z₀ ∧ op p.1 p.2 = v.1 := by
      intro op hop v
      rcases Finset.mem_filter.mp hop with ⟨hopC, hZeq⟩
      have hs := (hsel op hopC).choose_spec
      have heq : (hsel op hopC).choose = Z₀ := by simpa [Zof, dif_pos hopC] using hZeq
      obtain ⟨x, hx, y, hy, hxy⟩ := hs.2.2 v.1 (heq.symm ▸ v.2)
      exact ⟨(x, y), heq ▸ hx, heq ▸ hy, hxy⟩
    let z0 : Fin N := ⟨0, hN⟩
    let Wof : (Fin N → Fin N → Fin N) → ({v // v ∈ Z₀} → Fin N × Fin N) := fun op v =>
      if h : op ∈ S₁ then (hwit op h v).choose else (z0, z0)
    rw [mul_assoc]
    refine card_le_mul_of_key S₁ Wof (N ^ (2 * k₁)) _ ?_ fun op₁ hop₁ => ?_
    · refine (Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_coe, hZ0.2, two_mul, pow_add, ← mul_pow]
    · let S₂ := S₁.filter fun op => Wof op = Wof op₁
      refine card_le_mul_of_key S₂
        (fun op => fun p : {p // p ∈ border} => op p.1.1 p.1.2)
        (N ^ (2 * w * N)) (B ^ ((r - k₁) * r))
        ((card_image_restrict_fintype_le S₂ border (fun op p => op p.1 p.2)).trans
          (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right hN hborder_card))
        fun op₂ hop₂ => ?_
      let I := (R \ Z₀) ×ˢ R
      refine (card_le_prod_of_palette _ I (fun op p => op p.1 p.2) Pal0 (fun _ => B) ?_ ?_
        (fun p _ => hPal0_card p)).trans ?_
      · intro a ha b hb hag
        rcases Finset.mem_filter.mp ha with ⟨ha2, haBd⟩
        rcases Finset.mem_filter.mp hb with ⟨hb2, hbBd⟩
        rcases Finset.mem_filter.mp ha2 with ⟨ha1, haW⟩
        rcases Finset.mem_filter.mp hb2 with ⟨hb1, hbW⟩
        have haF : a ∈ F :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).1
        have hbF : b ∈ F :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1).1
        have hbd : ∀ p ∈ border, a p.1 p.2 = b p.1 p.2 := fun p hp =>
          congr_fun (haBd.trans hbBd.symm) ⟨p, hp⟩
        have hbase : ∀ x ∈ R \ Z₀, ∀ y ∈ R, a x y = b x y := fun x hx y hy =>
          hag (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
        refine heqF a haF b hbF fun x hx y hy => ?_
        by_cases hxZ : x ∈ Z₀
        · have hwa := (hwit a ha1 ⟨x, hxZ⟩).choose_spec
          have hwb := (hwit b hb1 ⟨x, hxZ⟩).choose_spec
          set p := (hwit a ha1 ⟨x, hxZ⟩).choose
          have hpeq : (hwit b hb1 ⟨x, hxZ⟩).choose = p := by
            have := congr_fun (hbW.trans haW.symm) ⟨x, hxZ⟩
            simp only [Wof, dif_pos ha1, dif_pos hb1] at this; exact this
          rw [hpeq] at hwb
          have hyz : a p.2 y = b p.2 y := hbase p.2 hwa.2.1 y hy
          calc a x y = a (a p.1 p.2) y := by rw [hwa.2.2]
            _ = a p.1 (a p.2 y) := (hF a haF).1 p.1 p.2 y
            _ = a p.1 (b p.2 y) := by rw [hyz]
            _ = b p.1 (b p.2 y) := by
                by_cases hu : b p.2 y ∈ R
                · exact hbase p.1 hwa.1 (b p.2 y) hu
                · exact hbd (p.1, b p.2 y) (Finset.mem_union_left _
                    (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hu⟩))
            _ = b (b p.1 p.2) y := ((hF b hbF).1 p.1 p.2 y).symm
            _ = b x y := by rw [hwb.2.2]
        · exact hbase x (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩) y hy
      · intro a ha p hp
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).1).1
        rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
        exact hPal0_mem a haF p.1 (Finset.sdiff_subset hx) p.2 hy
      · rw [Finset.prod_const, Finset.card_product, Finset.card_sdiff_of_subset hZ0.1, hZ0.2]
  -- Bound (C2): |L| ≥ c_thr, k₂ = c_thr / 3 rows restricted to ≤ N / 10 + 3 * K entries
  have hb_C2 : F_C2.card ≤ 2 ^ N * N ^ (c_thr / 3) * N ^ (2 * w * N) *
      B ^ ((r - c_thr / 3) * r + (c_thr / 3) * (N / 10 + 3 * K)) := by
    set k₂ := c_thr / 3
    have hsel : ∀ op ∈ F_C2, ∃ Z ⊆ R, Z.card = k₂ ∧
        ∀ v ∈ Z, ∃ y ∈ R \ Z, y ∉ HLof op ∧ op v y = v := fun op hop => by
      have hcard : 3 * k₂ ≤ (Lof op).card :=
        (Nat.mul_div_le c_thr 3).trans (Finset.mem_filter.mp hop).2
      let yof : Fin N → Fin N := fun v =>
        if h : ∃ y ∈ R1of op, y ≠ v ∧ op v y = v then h.choose else v
      obtain ⟨Z, hZL, hZc, hZind⟩ := exists_indep_one yof k₂ (Lof op) (fun v hv => by
        have h := (Finset.mem_filter.mp hv).2
        simp only [yof, dif_pos h]; exact h.choose_spec.2.1) hcard
      refine ⟨Z, hZL.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset), hZc,
        fun v hv => ?_⟩
      have h := (Finset.mem_filter.mp (hZL hv)).2
      have hsp := h.choose_spec
      have hind := hZind v hv; simp only [yof, dif_pos h] at hind
      rcases Finset.mem_sdiff.mp hsp.1 with ⟨hyR, hynot⟩
      exact ⟨h.choose, Finset.mem_sdiff.mpr ⟨hyR, hind⟩,
        fun hyH => hynot (Finset.mem_union_left _ hyH), hsp.2.2⟩
    let Zof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
      if h : op ∈ F_C2 then (hsel op h).choose else ∅
    rw [mul_assoc (2 ^ N), mul_assoc (2 ^ N)]
    refine card_le_mul_of_key F_C2 Zof (2 ^ N) _
      ((card_image_subset_le F_C2 Finset.univ Zof fun _ _ => Finset.subset_univ _).trans
        (by simp)) fun op₀ hop₀ => ?_
    set Z₀ := Zof op₀
    have hZ0 : Z₀ ⊆ R ∧ Z₀.card = k₂ := by
      have hs := (hsel op₀ hop₀).choose_spec
      have heq : Z₀ = (hsel op₀ hop₀).choose := by simp [Z₀, Zof, dif_pos hop₀]
      exact ⟨heq ▸ hs.1, heq ▸ hs.2.1⟩
    let S₁ := F_C2.filter fun op => Zof op = Z₀
    have hwit : ∀ op ∈ S₁, ∀ v : {v // v ∈ Z₀},
        ∃ y : Fin N, y ∈ R \ Z₀ ∧ y ∉ HLof op ∧ op v.1 y = v.1 := by
      intro op hop v
      rcases Finset.mem_filter.mp hop with ⟨hopC, hZeq⟩
      have hs := (hsel op hopC).choose_spec
      have heq : (hsel op hopC).choose = Z₀ := by simpa [Zof, dif_pos hopC] using hZeq
      rw [heq] at hs; exact hs.2.2 v.1 v.2
    let z0 : Fin N := ⟨0, hN⟩
    let Yof : (Fin N → Fin N → Fin N) → ({v // v ∈ Z₀} → Fin N) := fun op v =>
      if h : op ∈ S₁ then (hwit op h v).choose else z0
    rw [mul_assoc]
    refine card_le_mul_of_key S₁ Yof (N ^ k₂) _
      ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
        (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, hZ0.2])) fun op₁ hop₁ => ?_
    let S₂ := S₁.filter fun op => Yof op = Yof op₁
    refine card_le_mul_of_key S₂
      (fun op => fun p : {p // p ∈ border} => op p.1.1 p.1.2)
      (N ^ (2 * w * N)) _
      ((card_image_restrict_fintype_le S₂ border (fun op p => op p.1 p.2)).trans
        (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right hN hborder_card))
      fun op₂ hop₂ => ?_
    let S₃ := S₂.filter fun op =>
      (fun p : {p // p ∈ border} => op p.1.1 p.1.2) =
      (fun p : {p // p ∈ border} => op₂ p.1.1 p.1.2)
    -- Next condition on `(R \ Z₀) × R` (gives `B ^ ((r - k₂) * r)`), then on `v × Im(y_v)`!
    rw [pow_add]
    let Ibase := (R \ Z₀) ×ˢ R
    refine (card_le_pow_mul_of_restrict S₃ Ibase (fun op p => op p.1 p.2) Pal0 B
      (B ^ (k₂ * (N / 10 + 3 * K)))
      (fun a ha p hp => by
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).1).1
        rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
        exact hPal0_mem a haF p.1 (Finset.sdiff_subset hx) p.2 hy)
      (fun p _ => hPal0_card p) fun op₃ hop₃ => ?_).trans
      (by rw [Finset.card_product, Finset.card_sdiff_of_subset hZ0.1, hZ0.2])
    -- Now `op y_v z` is fixed (equals `op₃ y_v z`) for all `v ∈ Z₀, z ∈ R`!
    have hop₃_1 : op₃ ∈ S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hop₃).1).1
    have hop₃F : op₃ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hop₃_1).1).1).1
    let Imv : Fin N → Finset (Fin N) := fun v =>
      if hv : v ∈ Z₀ then (R.image (op₃ (Yof op₃ ⟨v, hv⟩))) ∩ R else ∅
    have hImv_card : ∀ v ∈ Z₀, (Imv v).card ≤ N / 10 + 3 * K := by
      intro v hv
      have hsp := (hwit op₃ hop₃_1 ⟨v, hv⟩).choose_spec
      set y := (hwit op₃ hop₃_1 ⟨v, hv⟩).choose
      have hy_eq : Yof op₃ ⟨v, hv⟩ = y := by simp only [Yof, dif_pos hop₃_1]; rfl
      have hsub : Imv v ⊆ (R.filter fun z => op₃ y z = z) ∪ E y := by
        intro u hu
        simp only [Imv, dif_pos hv, hy_eq, Finset.mem_inter, Finset.mem_image] at hu
        rcases hu with ⟨⟨z, hz, rfl⟩, huR⟩
        by_cases hzu : z = op₃ y z
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huR, congr_arg (op₃ y) hzu.symm⟩)
        · refine Finset.mem_union_right _ ?_
          rw [← (hF op₃ hop₃F).2.2.1 y]
          exact Finset.mem_filter.mpr ⟨huR, z, hz, hzu, rfl⟩
      have hfix : (R.filter fun z => op₃ y z = z).card ≤ N / 10 := by
        by_contra hlt; push Not at hlt
        exact hsp.2.1 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hsp.1, hlt⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hfix (hE y)))
    let Iextra : Finset (Fin N × Fin N) := Z₀.biUnion fun v =>
      (Imv v).map ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩
    have hIextra_card : Iextra.card ≤ k₂ * (N / 10 + 3 * K) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ v ∈ Z₀, ((Imv v).map _).card
          ≤ ∑ _v ∈ Z₀, (N / 10 + 3 * K) :=
            Finset.sum_le_sum fun v hv => by rw [Finset.card_map]; exact hImv_card v hv
        _ = k₂ * (N / 10 + 3 * K) := by rw [Finset.sum_const, smul_eq_mul, hZ0.2]
    rw [Finset.filter_congr_decidable (s := S₃)]
    refine (card_le_prod_of_palette _ Iextra (fun (op : Fin N → Fin N →
      Fin N) p => op p.1 p.2) Pal0 (fun _ => B) ?_ ?_
      (fun p _ => hPal0_card p)).trans
      (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hBpos hIextra_card)
    · intro a ha b hb hag
      rcases Finset.mem_filter.mp ha with ⟨ha3, haBase⟩
      rcases Finset.mem_filter.mp hb with ⟨hb3, hbBase⟩
      rcases Finset.mem_filter.mp ha3 with ⟨ha2, haBd⟩
      rcases Finset.mem_filter.mp hb3 with ⟨hb2, hbBd⟩
      rcases Finset.mem_filter.mp ha2 with ⟨ha1, haY⟩
      rcases Finset.mem_filter.mp hb2 with ⟨hb1, hbY⟩
      have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp ha1).1).1).1
      have hbF : b ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hb1).1).1).1
      refine heqF a haF b hbF fun v hv z hz => ?_
      by_cases hvZ : v ∈ Z₀
      · have hY3 : Yof op₃ = Yof op₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hop₃).1).2
        set y := Yof op₃ ⟨v, hvZ⟩
        have hya : (hwit a ha1 ⟨v, hvZ⟩).choose = y := by
          have := congr_fun (haY.trans hY3.symm) ⟨v, hvZ⟩
          simp only [Yof, dif_pos ha1] at this; exact this
        have hyb : (hwit b hb1 ⟨v, hvZ⟩).choose = y := by
          have := congr_fun (hbY.trans hY3.symm) ⟨v, hvZ⟩
          simp only [Yof, dif_pos hb1] at this; exact this
        have hsp3 := (hwit op₃ hop₃_1 ⟨v, hvZ⟩).choose_spec
        have hy3 : (hwit op₃ hop₃_1 ⟨v, hvZ⟩).choose = y := by
          simp only [y, Yof, dif_pos hop₃_1]
        have hyR : y ∈ R \ Z₀ := hy3 ▸ hsp3.1
        have havy : a v y = v := hya ▸ (hwit a ha1 ⟨v, hvZ⟩).choose_spec.2.2
        have hbvy : b v y = v := hyb ▸ (hwit b hb1 ⟨v, hvZ⟩).choose_spec.2.2
        have hayz : a y z = op₃ y z := haBase (y, z) (Finset.mem_product.mpr ⟨hyR, hz⟩)
        have hbyz : b y z = op₃ y z := hbBase (y, z) (Finset.mem_product.mpr ⟨hyR, hz⟩)
        calc a v z = a (a v y) z := by rw [havy]
          _ = a v (a y z) := (hF a haF).1 v y z
          _ = a v (op₃ y z) := by rw [hayz]
          _ = b v (op₃ y z) := by
              by_cases hu : op₃ y z ∈ R
              · refine hag (v, op₃ y z) (Finset.mem_biUnion.mpr ⟨v, hvZ, Finset.mem_map.mpr
                  ⟨op₃ y z, ?_, rfl⟩⟩)
                simp only [Imv, dif_pos hvZ, Finset.mem_inter, Finset.mem_image]
                exact ⟨⟨z, hz, rfl⟩, hu⟩
              · exact congr_fun (haBd.trans hbBd.symm) ⟨(v, op₃ y z), Finset.mem_union_left _
                  (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hu⟩)⟩
          _ = b v (b y z) := by rw [hbyz]
          _ = b (b v y) z := ((hF b hbF).1 v y z).symm
          _ = b v z := by rw [hbvy]
      · have hp : (v, z) ∈ Ibase := Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvZ⟩, hz⟩
        exact (haBase (v, z) hp).trans (hbBase (v, z) hp).symm
    · intro a ha p hp
      have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).1).1).1
      simp only [Iextra, Finset.mem_biUnion, Finset.mem_map] at hp
      rcases hp with ⟨v, hvZ, u, hu, rfl⟩
      have huR : u ∈ R := by simp only [Imv, dif_pos hvZ, Finset.mem_inter] at hu; exact hu.2
      exact hPal0_mem a haF v (hZ0.1 hvZ) u huR
  -- Bound (C3a): ∃ g, |E_R(g, R)| > N / 10, delete k₃ = N / 30 cols of R × R
  have hb_C3a : F_C3a.card ≤ N * 2 ^ N * N ^ N * B ^ (r * (r - N / 30)) := by
    set k₃ := N / 30
    have hsel : ∀ op ∈ F_C3a, ∃ (g : Fin N) (Z : Finset (Fin N)),
        Z ⊆ R ∧ Z.card = k₃ ∧ ∀ z ∈ Z, ∃ y ∈ R \ Z, op y g = z := fun op hop => by
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hop).2
      have hcard : 3 * k₃ ≤ (rightHit op g R).card := by omega
      have yof_ex : ∀ z, (∃ y ∈ R, y ≠ z ∧ op y g = z) → ∃ y, y ∈ R ∧ y ≠ z ∧ op y g = z :=
        fun _ h => h
      have hy_all : ∀ z : Fin N, ∃ y : Fin N,
          z ∈ rightHit op g R → y ∈ R ∧ y ≠ z ∧ op y g = z := fun z => by
        by_cases h : ∃ y ∈ R, y ≠ z ∧ op y g = z
        · rcases h with ⟨y, hy⟩; exact ⟨y, fun _ => hy⟩
        · exact ⟨z, fun hz => absurd (Finset.mem_filter.mp hz).2 h⟩
      choose yof hyof using hy_all
      obtain ⟨Z, hZR', hZc, hZind⟩ :=
        exists_indep_one yof k₃ (rightHit op g R) (fun z hz => (hyof z hz).2.1) hcard
      exact ⟨g, Z, hZR'.trans (Finset.filter_subset _ _), hZc, fun z hz =>
        ⟨yof z, Finset.mem_sdiff.mpr ⟨(hyof z (hZR' hz)).1, hZind z hz⟩,
         (hyof z (hZR' hz)).2.2⟩⟩
    let z0 : Fin N := ⟨0, hN⟩
    let key : (Fin N → Fin N → Fin N) → Fin N × Finset (Fin N) × (Fin N → Fin N) := fun op =>
      if h : op ∈ F_C3a then
        let g := (hsel op h).choose
        (g, (hsel op h).choose_spec.choose, fun a => op a g)
      else (z0, ∅, fun _ => z0)
    refine card_le_mul_of_key F_C3a key (N * 2 ^ N * N ^ N) (B ^ (r * (r - k₃)))
      ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
        (by rw [Finset.card_univ]; simp [Fintype.card_finset, mul_assoc])) fun op₀ hop₀ => ?_
    set g₀ := (hsel op₀ hop₀).choose
    set Z₀ := (hsel op₀ hop₀).choose_spec.choose
    have hZ0 := (hsel op₀ hop₀).choose_spec.choose_spec
    let I := R ×ˢ (R \ Z₀)
    refine (card_le_prod_of_palette _ I (fun op p => op p.1 p.2) Pal0 (fun _ => B) ?_ ?_
      (fun p _ => hPal0_card p)).trans
      (by rw [Finset.prod_const, Finset.card_product,
        Finset.card_sdiff_of_subset hZ0.1, hZ0.2.1])
    · intro a ha b hb hag
      rcases Finset.mem_filter.mp ha with ⟨haC, haK⟩
      rcases Finset.mem_filter.mp hb with ⟨hbC, hbK⟩
      have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp haC).1).1
      have hbF : b ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hbC).1).1
      simp only [key, dif_pos haC, dif_pos hop₀, Prod.mk.injEq] at haK
      simp only [key, dif_pos hbC, dif_pos hop₀, Prod.mk.injEq] at hbK
      have hcol : ∀ u, a u g₀ = b u g₀ := fun u => by
        have h1 := congr_fun haK.2.2 u; have h2 := congr_fun hbK.2.2 u
        simp only [haK.1] at h1; simp only [hbK.1] at h2; exact h1.trans h2.symm
      refine heqF a haF b hbF fun x hx z hz => ?_
      by_cases hzZ : z ∈ Z₀
      · have hspa := (hsel a haC).choose_spec.choose_spec
        obtain ⟨y, hy, hayg⟩ := hspa.2.2 z (haK.2.1.symm ▸ hzZ)
        rw [haK.1] at hayg; rw [haK.2.1] at hy
        have hby : b y g₀ = z := by rw [← hcol y, hayg]
        calc a x z = a x (a y g₀) := by rw [hayg]
          _ = a (a x y) g₀ := ((hF a haF).1 x y g₀).symm
          _ = b (a x y) g₀ := hcol (a x y)
          _ = b (b x y) g₀ := by rw [hag (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)]
          _ = b x (b y g₀) := (hF b hbF).1 x y g₀
          _ = b x z := by rw [hby]
      · exact hag (x, z) (Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hz, hzZ⟩⟩)
    · intro a ha p hp
      have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp ha).1).1).1
      rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      exact hPal0_mem a haF p.1 hx p.2 (Finset.sdiff_subset hy)
  -- Bound (C3b): |M| ≥ c_thr and ∀ g, |rightHit g R| ≤ N / 10
  have hb_C3b : F_C3b.card ≤ 2 ^ N * N ^ (c_thr / 3) * N ^ (2 * w * N) *
      B ^ (r * (r - c_thr / 3) + (c_thr / 3) * (2 * (N / 10))) := by
    set k₂ := c_thr / 3
    have hsel : ∀ op ∈ F_C3b, ∃ Z ⊆ R, Z.card = k₂ ∧
        ∀ v ∈ Z, ∃ x ∈ R \ Z, x ∉ HRof op ∧ op x v = v := fun op hop => by
      have hcard : 3 * k₂ ≤ (Mof op).card :=
        (Nat.mul_div_le c_thr 3).trans (Finset.mem_filter.mp hop).2.1
      let xof : Fin N → Fin N := fun v =>
        if h : ∃ x ∈ R1of op, x ≠ v ∧ op x v = v then h.choose else v
      obtain ⟨Z, hZM, hZc, hZind⟩ := exists_indep_one xof k₂ (Mof op) (fun v hv => by
        have h := (Finset.mem_filter.mp hv).2
        simp only [xof, dif_pos h]; exact h.choose_spec.2.1) hcard
      refine ⟨Z, hZM.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset), hZc,
        fun v hv => ?_⟩
      have h := (Finset.mem_filter.mp (hZM hv)).2
      have hsp := h.choose_spec
      have hind := hZind v hv; simp only [xof, dif_pos h] at hind
      rcases Finset.mem_sdiff.mp hsp.1 with ⟨hxR, hxnot⟩
      exact ⟨h.choose, Finset.mem_sdiff.mpr ⟨hxR, hind⟩,
        fun hxH => hxnot (Finset.mem_union_right _ hxH), hsp.2.2⟩
    let Zof : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
      if h : op ∈ F_C3b then (hsel op h).choose else ∅
    rw [mul_assoc (2 ^ N), mul_assoc (2 ^ N)]
    refine card_le_mul_of_key F_C3b Zof (2 ^ N) _
      ((card_image_subset_le F_C3b Finset.univ Zof fun _ _ => Finset.subset_univ _).trans
        (by simp)) fun op₀ hop₀ => ?_
    set Z₀ := Zof op₀
    have hZ0 : Z₀ ⊆ R ∧ Z₀.card = k₂ := by
      have hs := (hsel op₀ hop₀).choose_spec
      have heq : Z₀ = (hsel op₀ hop₀).choose := by simp [Z₀, Zof, dif_pos hop₀]
      exact ⟨heq ▸ hs.1, heq ▸ hs.2.1⟩
    let S₁ := F_C3b.filter fun op => Zof op = Z₀
    have hwit : ∀ op ∈ S₁, ∀ v : {v // v ∈ Z₀},
        ∃ x : Fin N, x ∈ R \ Z₀ ∧ x ∉ HRof op ∧ op x v.1 = v.1 := by
      intro op hop v
      rcases Finset.mem_filter.mp hop with ⟨hopC, hZeq⟩
      have hs := (hsel op hopC).choose_spec
      have heq : (hsel op hopC).choose = Z₀ := by simpa [Zof, dif_pos hopC] using hZeq
      rw [heq] at hs; exact hs.2.2 v.1 v.2
    let z0 : Fin N := ⟨0, hN⟩
    let Xof : (Fin N → Fin N → Fin N) → ({v // v ∈ Z₀} → Fin N) := fun op v =>
      if h : op ∈ S₁ then (hwit op h v).choose else z0
    rw [mul_assoc]
    refine card_le_mul_of_key S₁ Xof (N ^ k₂) _
      ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
        (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, hZ0.2])) fun op₁ hop₁ => ?_
    let S₂ := S₁.filter fun op => Xof op = Xof op₁
    refine card_le_mul_of_key S₂
      (fun op => fun p : {p // p ∈ border} => op p.1.1 p.1.2)
      (N ^ (2 * w * N)) _
      ((card_image_restrict_fintype_le S₂ border (fun op p => op p.1 p.2)).trans
        (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right hN hborder_card))
      fun op₂ hop₂ => ?_
    let S₃ := S₂.filter fun op =>
      (fun p : {p // p ∈ border} => op p.1.1 p.1.2) =
      (fun p : {p // p ∈ border} => op₂ p.1.1 p.1.2)
    rw [pow_add]
    let Ibase := R ×ˢ (R \ Z₀)
    refine (card_le_pow_mul_of_restrict S₃ Ibase (fun op p => op p.1 p.2) Pal0 B
      (B ^ (k₂ * (2 * (N / 10))))
      (fun a ha p hp => by
        have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).1).1
        rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
        exact hPal0_mem a haF p.1 hx p.2 (Finset.sdiff_subset hy))
      (fun p _ => hPal0_card p) fun op₃ hop₃ => ?_).trans
      (by rw [Finset.card_product, Finset.card_sdiff_of_subset hZ0.1, hZ0.2])
    have hop₃_1 : op₃ ∈ S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hop₃).1).1
    have hop₃C : op₃ ∈ F_C3b := (Finset.mem_filter.mp hop₃_1).1
    let Imv : Fin N → Finset (Fin N) := fun v =>
      if hv : v ∈ Z₀ then (R.image (fun z => op₃ z (Xof op₃ ⟨v, hv⟩))) ∩ R else ∅
    have hImv_card : ∀ v ∈ Z₀, (Imv v).card ≤ 2 * (N / 10) := by
      intro v hv
      have hsp := (hwit op₃ hop₃_1 ⟨v, hv⟩).choose_spec
      set x := (hwit op₃ hop₃_1 ⟨v, hv⟩).choose
      have hx_eq : Xof op₃ ⟨v, hv⟩ = x := by simp only [Xof, dif_pos hop₃_1]; rfl
      have hsub : Imv v ⊆ (R.filter fun z => op₃ z x = z) ∪ rightHit op₃ x R := by
        intro u hu
        simp only [Imv, dif_pos hv, hx_eq, Finset.mem_inter, Finset.mem_image] at hu
        rcases hu with ⟨⟨z, hz, rfl⟩, huR⟩
        by_cases hzu : z = op₃ z x
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huR, ?_⟩)
          exact congr_arg (fun t => op₃ t x) hzu.symm
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huR, z, hz, hzu, rfl⟩)
      have hfix : (R.filter fun z => op₃ z x = z).card ≤ N / 10 := by
        by_contra hlt; push Not at hlt
        exact hsp.2.1 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hsp.1, hlt⟩)
      have hrh : (rightHit op₃ x R).card ≤ N / 10 := (Finset.mem_filter.mp hop₃C).2.2 x
      have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    let Iextra : Finset (Fin N × Fin N) := Z₀.biUnion fun v =>
      (Imv v).map ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩
    have hIextra_card : Iextra.card ≤ k₂ * (2 * (N / 10)) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ v ∈ Z₀, ((Imv v).map _).card
          ≤ ∑ _v ∈ Z₀, 2 * (N / 10) :=
            Finset.sum_le_sum fun v hv => by rw [Finset.card_map]; exact hImv_card v hv
        _ = k₂ * (2 * (N / 10)) := by rw [Finset.sum_const, smul_eq_mul, hZ0.2]
    rw [Finset.filter_congr_decidable (s := S₃)]
    refine (card_le_prod_of_palette _ Iextra (fun (op : Fin N → Fin N →
      Fin N) p => op p.1 p.2) Pal0 (fun _ => B) ?_ ?_
      (fun p _ => hPal0_card p)).trans
      (by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hBpos hIextra_card)
    · intro a ha b hb hag
      rcases Finset.mem_filter.mp ha with ⟨ha3, haBase⟩
      rcases Finset.mem_filter.mp hb with ⟨hb3, hbBase⟩
      rcases Finset.mem_filter.mp ha3 with ⟨ha2, haBd⟩
      rcases Finset.mem_filter.mp hb3 with ⟨hb2, hbBd⟩
      rcases Finset.mem_filter.mp ha2 with ⟨ha1, haX⟩
      rcases Finset.mem_filter.mp hb2 with ⟨hb1, hbX⟩
      have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp ha1).1).1).1
      have hbF : b ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hb1).1).1).1
      refine heqF a haF b hbF fun z hz v hv => ?_
      by_cases hvZ : v ∈ Z₀
      · have hX3 : Xof op₃ = Xof op₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hop₃).1).2
        set x := Xof op₃ ⟨v, hvZ⟩
        have hxa : (hwit a ha1 ⟨v, hvZ⟩).choose = x := by
          have := congr_fun (haX.trans hX3.symm) ⟨v, hvZ⟩
          simp only [Xof, dif_pos ha1] at this; exact this
        have hxb : (hwit b hb1 ⟨v, hvZ⟩).choose = x := by
          have := congr_fun (hbX.trans hX3.symm) ⟨v, hvZ⟩
          simp only [Xof, dif_pos hb1] at this; exact this
        have hx3 : (hwit op₃ hop₃_1 ⟨v, hvZ⟩).choose = x := by
          simp only [x, Xof, dif_pos hop₃_1]
        have hxR : x ∈ R \ Z₀ := hx3 ▸ (hwit op₃ hop₃_1 ⟨v, hvZ⟩).choose_spec.1
        have haxv : a x v = v := hxa ▸ (hwit a ha1 ⟨v, hvZ⟩).choose_spec.2.2
        have hbxv : b x v = v := hxb ▸ (hwit b hb1 ⟨v, hvZ⟩).choose_spec.2.2
        have hazx : a z x = op₃ z x := haBase (z, x) (Finset.mem_product.mpr ⟨hz, hxR⟩)
        have hbzx : b z x = op₃ z x := hbBase (z, x) (Finset.mem_product.mpr ⟨hz, hxR⟩)
        calc a z v = a z (a x v) := by rw [haxv]
          _ = a (a z x) v := ((hF a haF).1 z x v).symm
          _ = a (op₃ z x) v := by rw [hazx]
          _ = b (op₃ z x) v := by
              by_cases hu : op₃ z x ∈ R
              · refine hag (op₃ z x, v) (Finset.mem_biUnion.mpr ⟨v, hvZ, Finset.mem_map.mpr
                  ⟨op₃ z x, ?_, rfl⟩⟩)
                simp only [Imv, dif_pos hvZ, Finset.mem_inter, Finset.mem_image]
                exact ⟨⟨z, hz, rfl⟩, hu⟩
              · exact congr_fun (haBd.trans hbBd.symm) ⟨(op₃ z x, v), Finset.mem_union_right _
                  (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hu, Finset.mem_univ _⟩)⟩
          _ = b (b z x) v := by rw [hbzx]
          _ = b z (b x v) := (hF b hbF).1 z x v
          _ = b z v := by rw [hbxv]
      · have hp : (z, v) ∈ Ibase := Finset.mem_product.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hv, hvZ⟩⟩
        exact (haBase (z, v) hp).trans (hbBase (z, v) hp).symm
    · intro a ha p hp
      have haF : a ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).1).1).1
      simp only [Iextra, Finset.mem_biUnion, Finset.mem_map] at hp
      rcases hp with ⟨v, hvZ, u, hu, rfl⟩
      have huR : u ∈ R := by simp only [Imv, dif_pos hvZ, Finset.mem_inter] at hu; exact hu.2
      exact hPal0_mem a haF u huR v (hZ0.1 hvZ)
  -- Bound (C4a): ≥ c_thr / 2 idempotents with |Fe op e| ≤ 9 w / 10
  have hb_C4a : F_C4a.card ≤ 2 ^ N * 2 ^ ((c_thr / 2) * w) *
      (9 * w / 10 + 3 * K + 1) ^ ((c_thr / 2) * r) * B ^ ((r - c_thr / 2) * r) := by
    have h := card_fiber_largeM_c4a_le F F_C4a R W E Pal0 (c_thr / 2)
      (fun op hop => (hF op hop).1) heqF hPal0_mem (fun _ => rfl)
      (fun p => by simpa only [hWcard] using hPal0_card p) hE
      (fun op hop => (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1)
      (fun op hop => by
        obtain ⟨E', hE'sub, hE'c⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hop).2
        refine ⟨E', hE'sub.trans ((Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans Finset.sdiff_subset)), hE'c, fun e he => ?_⟩
        rcases Finset.mem_filter.mp (hE'sub he) with ⟨heE, hFe⟩
        exact ⟨(Finset.mem_filter.mp heE).2, by simpa only [hWcard] using hFe⟩)
    simpa only [hWcard] using h
  -- Bound (C4b): ∃ e* ∈ E \ H_L with |Fe op e*| > 9 w / 10
  have hb_C4b : F_C4b.card ≤ N * N ^ N * N ^ (w * r) *
      (w - 9 * w / 10 + 3 * K + 2) ^ ((r - N / 10 - 3 * K) * r) *
      B ^ (r ^ 2 - (r - N / 10 - 3 * K) * r) :=
    card_fiber_largeM_c4b_le hN F F_C4b R E Pal0
      (fun op hop => (hF op hop).1)
      heqF hPal0_mem (fun _ => rfl) hPal0_card hE
      (fun op hop => (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1)
      (fun op hop => by
        obtain ⟨e, heE, hFe⟩ := (Finset.mem_filter.mp hop).2
        rcases Finset.mem_filter.mp heE with ⟨heR1, hidem⟩
        have heR : e ∈ R := Finset.sdiff_subset heR1
        refine ⟨e, heR, hidem, ?_, hFe⟩
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp heR1).2
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heR, hlt⟩)))
  -- Combine all 8 bounds!
  have htot := Finset.card_le_card hcov
  have u1 := Finset.card_union_le (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a ∪ F_C3b ∪ F_C4a) F_C4b
  have u2 := Finset.card_union_le (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a ∪ F_C3b) F_C4a
  have u3 := Finset.card_union_le (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2 ∪ F_C3a) F_C3b
  have u4 := Finset.card_union_le (F_HL ∪ F_HR ∪ F_C1 ∪ F_C2) F_C3a
  have u5 := Finset.card_union_le (F_HL ∪ F_HR ∪ F_C1) F_C2
  have u6 := Finset.card_union_le (F_HL ∪ F_HR) F_C1
  have u7 := Finset.card_union_le F_HL F_HR
  omega


/-- Helper: `((a : ℝ) ^ k)` logarithm upper bound when `1 ≤ a`. -/
lemma log_nat_pow_le {a k : ℕ} (ha : 1 ≤ a) :
    Real.log (((a ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log (a : ℝ) := by
  have : 0 < a := ha
  simp [Real.log_pow]

private lemma largeM_term_c2_c3_le {N K w r B c_thr : ℕ} {M : ℝ}
    (hN1 : 1 ≤ N)
    (hL : 100000 * (Dε : ℝ) < Real.log (N : ℝ))
    (hL2N : Real.log (N : ℝ) ^ 2 ≤ (N : ℝ))
    (hB1 : 1 ≤ B) (hlogB_ge : Real.log (N : ℝ) / 2 ≤ Real.log (B : ℝ))
    (hr_ge : 9 / 10 * (N : ℝ) ≤ (r : ℝ)) (hr_le : (r : ℝ) ≤ (N : ℝ))
    (hwNL : 2 * (w : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤ 6 / 5 * (N : ℝ) ^ 2)
    (h3K_le : 3 * (K : ℝ) ≤ (N : ℝ) / 100)
    (hct_ge : (N : ℝ) / (7 * (Dε : ℝ)) ≤ (c_thr : ℝ))
    (hct_le : 6 * (Dε : ℝ) * (c_thr : ℝ) ≤ (N : ℝ))
    (hM_from_r2 : ∀ X : ℝ, 0 < X →
      Real.log X ≤ (r : ℝ) ^ 2 * Real.log (B : ℝ) - 30 * (N : ℝ) ^ 2 / Real.log (N : ℝ) →
      X ≤ Real.exp M) :
    let k₂ := c_thr / 3
    ((2 ^ N * N ^ k₂ * N ^ (2 * w * N) *
      B ^ ((r - k₂) * r + k₂ * (N / 10 + 3 * K)) : ℕ) : ℝ) ≤ Real.exp M ∧
    ((N * 2 ^ N * N ^ N * B ^ (r * (r - N / 30)) : ℕ) : ℝ) ≤ Real.exp M ∧
    ((2 ^ N * N ^ k₂ * N ^ (2 * w * N) *
      B ^ (r * (r - k₂) + k₂ * (2 * (N / 10))) : ℕ) : ℝ) ≤ Real.exp M := by
  intro k₂
  set L := Real.log (N : ℝ)
  have hD1 : (1000 : ℝ) ≤ (Dε : ℝ) := by
    exact_mod_cast (show 1000 ≤ Dε by unfold Dε; norm_num)
  have hDpos : (0 : ℝ) < (Dε : ℝ) := by linarith only [hD1]
  have hL_num : 100000 < L := by nlinarith only [hL, hD1]
  have hLpos : 0 < L := by linarith only [hL_num]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hN_ge_L : 100000 * L ≤ (N : ℝ) := by nlinarith only [hL2N, hL_num]
  have hNL_le : (N : ℝ) * L ≤ 1 / 100 * (N : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (show L ≤ 1 / 100 * (N : ℝ) by
      linarith only [hN_ge_L, hLpos]) hNpos.le
    linarith only [hm, show (N : ℝ) * (1 / 100 * (N : ℝ)) = 1 / 100 * (N : ℝ) ^ 2 by ring]
  have h30L : 30 * (N : ℝ) ^ 2 / L ≤ 1 / 10 * (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ hLpos]
    linarith only [mul_le_mul_of_nonneg_left
      (show (300 : ℝ) ≤ L by linarith only [hL_num]) (sq_nonneg (N : ℝ))]
  have hN10_le : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
    have h : 10 * ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 10
    linarith only [h]
  have hk₂_ge : (N : ℝ) / (25 * (Dε : ℝ)) ≤ (k₂ : ℝ) := by
    have h1 : (c_thr : ℝ) < 3 * ((k₂ : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ c_thr (by norm_num : 0 < 3)
    have h2 : (N : ℝ) ≤ (c_thr : ℝ) * (7 * (Dε : ℝ)) :=
      (div_le_iff₀ (mul_pos (by norm_num) hDpos)).mp hct_ge
    have h3 : 21 * (Dε : ℝ) ≤ 1 / 100 * (N : ℝ) := by nlinarith only [hN_ge_L, hL, hDpos]
    rw [div_le_iff₀ (mul_pos (by norm_num) hDpos)]
    have hm := mul_le_mul_of_nonneg_left h1.le hDpos.le
    nlinarith only [h2, h3, hm, hDpos]
  have hk₂_r : k₂ ≤ r := by
    have hk_ct : (k₂ : ℝ) ≤ (c_thr : ℝ) := by exact_mod_cast Nat.div_le_self c_thr 3
    have hcr : (c_thr : ℝ) ≤ (r : ℝ) := by nlinarith only [hct_le, hr_ge, hD1, hNpos]
    exact_mod_cast hk_ct.trans hcr
  have hov : (N : ℝ) * Real.log 2 + (k₂ : ℝ) * L + 2 * (w : ℝ) * (N : ℝ) * L ≤
      2 * (N : ℝ) ^ 2 := by
    have hkN : (k₂ : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hk₂_r) hr_le
    have h1 : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * L :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog2, hL_num]) hNpos.le
    have h2 : (k₂ : ℝ) * L ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right hkN hLpos.le
    linarith only [h1, h2, hNL_le, hwNL, sq_nonneg (N : ℝ)]
  have hsav_k2 : 3 * (N : ℝ) ^ 2 ≤ (k₂ : ℝ) * ((N : ℝ) / 2) * Real.log (B : ℝ) := by
    have h1 : (N : ℝ) ^ 2 / (50 * (Dε : ℝ)) ≤ (k₂ : ℝ) * ((N : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_right hk₂_ge (show 0 ≤ (N : ℝ) / 2 by positivity)
      exact (le_of_eq (by ring)).trans hm
    have h2 : 3 * (N : ℝ) ^ 2 ≤ ((N : ℝ) ^ 2 / (50 * (Dε : ℝ))) * (L / 2) := by
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos (mul_pos (by norm_num) hDpos) (by norm_num))]
      linarith only [mul_le_mul_of_nonneg_left (show 300 * (Dε : ℝ) ≤ L by
        linarith only [hL, hDpos]) (sq_nonneg (N : ℝ)),
        show (N : ℝ) ^ 2 * (300 * (Dε : ℝ)) = 3 * (N : ℝ) ^ 2 * (50 * (Dε : ℝ) * 2) by ring]
    exact h2.trans (mul_le_mul h1 hlogB_ge (by positivity)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) k₂) (by positivity)))
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := by linarith only [hlogB_ge, hLpos]
  refine ⟨?_, ?_, ?_⟩
  · refine hM_from_r2 _ (by positivity) ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; rw [Nat.cast_sub hk₂_r]
    have hrem : (N : ℝ) / 2 ≤ (r : ℝ) - ((N / 10 : ℕ) : ℝ) - 3 * (K : ℝ) := by
      linarith only [hr_ge, hN10_le, h3K_le]
    have hsav := hsav_k2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg (α := ℝ) k₂)) hlogB_nn)
    have hdef : Real.log (N : ℝ) = L := rfl
    linarith only [hov, hsav, h30L, hdef, sq_nonneg (N : ℝ),
      show (((r : ℝ) - (k₂ : ℝ)) * (r : ℝ) + (k₂ : ℝ) * (((N / 10 : ℕ) : ℝ) + 3 * (K : ℝ))) *
        Real.log (B : ℝ) = (r : ℝ) ^ 2 * Real.log (B : ℝ) -
        (k₂ : ℝ) * ((r : ℝ) - ((N / 10 : ℕ) : ℝ) - 3 * (K : ℝ)) * Real.log (B : ℝ) by ring]
  · refine hM_from_r2 _ (by positivity) ?_
    have h30_ge : (N : ℝ) / 35 ≤ ((N / 30 : ℕ) : ℝ) := by
      have h : (N : ℝ) < 30 * (((N / 30 : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N (by norm_num : 0 < 30)
      linarith only [h, hN_ge_L, hL_num]
    have h30_le : ((N / 30 : ℕ) : ℝ) ≤ (N : ℝ) / 30 := by
      have h : 30 * ((N / 30 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 30
      linarith only [h]
    have h30_r : N / 30 ≤ r := by exact_mod_cast (show ((N / 30 : ℕ) : ℝ) ≤ (r : ℝ) by
      linarith only [h30_le, hr_ge, hNpos])
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; rw [Nat.cast_sub h30_r]
    have h1 : 1 / 40 * (N : ℝ) ^ 2 ≤ (r : ℝ) * ((N / 30 : ℕ) : ℝ) := by
      have hm := mul_le_mul hr_ge h30_ge (by positivity) (by linarith only [hr_ge, hNpos])
      linarith only [hm, sq_nonneg (N : ℝ)]
    have h2 : 3 * (N : ℝ) ^ 2 ≤ (r : ℝ) * ((N / 30 : ℕ) : ℝ) * Real.log (B : ℝ) := by
      have hm := mul_le_mul h1 hlogB_ge (by positivity) (by linarith only [h1, sq_nonneg (N : ℝ)])
      have h3 := mul_le_mul_of_nonneg_left (show (240 : ℝ) ≤ L by linarith only [hL_num])
        (sq_nonneg (N : ℝ))
      linarith only [hm, h3]
    have hdef : Real.log (N : ℝ) = L := rfl
    have hL1 : L ≤ (N : ℝ) * L := le_mul_of_one_le_left hLpos.le (by exact_mod_cast hN1)
    have h2l : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * L :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog2, hL_num]) hNpos.le
    linarith only [h2, hL1, h2l, hNL_le, h30L, hdef, sq_nonneg (N : ℝ),
      show (r : ℝ) * ((r : ℝ) - ((N / 30 : ℕ) : ℝ)) * Real.log (B : ℝ) =
        (r : ℝ) ^ 2 * Real.log (B : ℝ) -
        (r : ℝ) * ((N / 30 : ℕ) : ℝ) * Real.log (B : ℝ) by ring]
  · refine hM_from_r2 _ (by positivity) ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; rw [Nat.cast_sub hk₂_r]
    have hrem : (N : ℝ) / 2 ≤ (r : ℝ) - 2 * ((N / 10 : ℕ) : ℝ) := by
      linarith only [hr_ge, hN10_le]
    have hsav := hsav_k2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg (α := ℝ) k₂)) hlogB_nn)
    have hdef : Real.log (N : ℝ) = L := rfl
    linarith only [hov, hsav, h30L, hdef, sq_nonneg (N : ℝ),
      show ((r : ℝ) * ((r : ℝ) - (k₂ : ℝ)) + (k₂ : ℝ) * (2 * ((N / 10 : ℕ) : ℝ))) *
        Real.log (B : ℝ) = (r : ℝ) ^ 2 * Real.log (B : ℝ) -
        (k₂ : ℝ) * ((r : ℝ) - 2 * ((N / 10 : ℕ) : ℝ)) * Real.log (B : ℝ) by ring]

/-- Main theorem of Section 3: for all sufficiently large `N`, the number of labelled semigroups
on `Fin N` with `maxIndepCard op < (1 - 1 / Dε) * N` is at most `F₀(N)`. -/
private lemma largeM_term_c4_le {N K w r B c_thr : ℕ} {M : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hN1 : 1 ≤ N)
    (hDε_pos : 0 < Dε) (hDε_rpos : (0 : ℝ) < (Dε : ℝ)) (hDε_ge : (1000 : ℝ) ≤ (Dε : ℝ))
    (hL : 100000 * (Dε : ℝ) < Real.log (N : ℝ))
    (hL_num : 10000 ≤ Real.log (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL2_N : 100 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ))
    (hNL5 : Real.log (N : ℝ) ^ 5 < (N : ℝ))
    (hNDε : (1000 : ℝ) * (Dε : ℝ) ≤ (N : ℝ))
    (hBpos : (0 : ℝ) < (B : ℝ)) (hBr : (B : ℝ) = (w : ℝ) + 3 * (K : ℝ) + 1)
    (hwr_r : (w : ℝ) + (r : ℝ) = (N : ℝ))
    (hr_ge : 99 / 100 * (N : ℝ) ≤ (r : ℝ))
    (hw_lo : 2 / 5 * (N : ℝ) / Real.log (N : ℝ) ≤ (w : ℝ))
    (hw_hi : (w : ℝ) ≤ 3 / 5 * (N : ℝ) / Real.log (N : ℝ))
    (h3K1 : 3 * (K : ℝ) + 1 ≤ 4 * (N : ℝ) / Real.log (N : ℝ) ^ 2)
    (h4L : 4 * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ 1 / 100 * (N : ℝ) / Real.log (N : ℝ))
    (hN10_le : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10)
    (h3K_le : 3 * (K : ℝ) ≤ (N : ℝ) / 100)
    (hct_ge : (N : ℝ) / (7 * (Dε : ℝ)) ≤ (c_thr : ℝ))
    (hct_mul : 6 * (Dε : ℝ) * (c_thr : ℝ) ≤ (N : ℝ))
    (hlog2 : Real.log 2 < 1)
    (hM_from_r2 : ∀ X : ℝ, 0 < X →
      Real.log X ≤ (r : ℝ) ^ 2 * Real.log (B : ℝ) - 30 * (N : ℝ) ^ 2 / Real.log (N : ℝ) →
      X ≤ Real.exp M) :
    ((2 ^ N * 2 ^ ((c_thr / 2) * w) * (9 * w / 10 + 3 * K + 1) ^ ((c_thr / 2) * r) *
      B ^ ((r - c_thr / 2) * r) : ℕ) : ℝ) ≤ Real.exp M ∧
    ((N * N ^ N * N ^ (w * r) * (w - 9 * w / 10 + 3 * K + 2) ^ ((r - N / 10 - 3 * K) * r) *
      B ^ (r ^ 2 - (r - N / 10 - 3 * K) * r) : ℕ) : ℝ) ≤ Real.exp M := by
  set L := Real.log (N : ℝ)
  have _ := hN1; have _ := hDε_pos; have _ := hDε_rpos; have _ := hDε_ge
  have _ := hL2_N; have _ := hNL5; have _ := hNDε; have _ := hw_lo
  have _ := h3K1; have _ := h4L; have _ := hlog2
  have h7D : (0 : ℝ) < 7 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h15D : (0 : ℝ) < 15 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h20D : (0 : ℝ) < 20 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h3K_L : 3 * (K : ℝ) + 1 ≤ 1 / 100 * (N : ℝ) / L := h3K1.trans h4L
  -- Bound Term 6 (C4a)
  have ht6 : ((2 ^ N * 2 ^ ((c_thr / 2) * w) *
      (9 * w / 10 + 3 * K + 1) ^ ((c_thr / 2) * r) *
      B ^ ((r - c_thr / 2) * r) : ℕ) : ℝ) ≤ Real.exp M := by
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero (fun h => by simp [h] at hBpos)
    have hp6 : (0 : ℝ) < ((2 ^ N * 2 ^ ((c_thr / 2) * w) *
        (9 * w / 10 + 3 * K + 1) ^ ((c_thr / 2) * r) *
        B ^ ((r - c_thr / 2) * r) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)))
        (Nat.pow_pos (by omega))) (Nat.pow_pos hB1))
    refine hM_from_r2 _ hp6 ?_
    set k₄ := c_thr / 2
    have hk₄_ge : (N : ℝ) / (15 * (Dε : ℝ)) ≤ (k₄ : ℝ) := by
      have hc : (c_thr : ℝ) < 2 * ((k₄ : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ c_thr (by norm_num : 0 < 2)
      rw [div_le_iff₀ h15D]
      have h0 := (div_le_iff₀ h7D).mp hct_ge; nlinarith only [hc, h0, hNDε, hDε_rpos]
    have hk₄_r : k₄ ≤ r := by
      have : (k₄ : ℝ) ≤ (r : ℝ) := by
        have hk : (k₄ : ℝ) ≤ (c_thr : ℝ) := by exact_mod_cast Nat.div_le_self c_thr 2
        nlinarith only [hk, hct_mul, hr_ge, hDε_ge, hNpos]
      exact_mod_cast this
    set Bs := 9 * w / 10 + 3 * K + 1
    have hBs_pos : (0 : ℝ) < (Bs : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_diff : Real.log (Bs : ℝ) - Real.log (B : ℝ) ≤ -(1 / 20) := by
      rw [← Real.log_div hBs_pos.ne' hBpos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hBs_pos hBpos)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hBpos]
      have hw9 : ((9 * w / 10 : ℕ) : ℝ) ≤ 9 / 10 * (w : ℝ) := by
        have h9 : 10 * ((9 * w / 10 : ℕ) : ℝ) ≤ 9 * (w : ℝ) := by
          exact_mod_cast Nat.mul_div_le (9 * w) 10
        linarith only [h9]
      have hBs_r : (Bs : ℝ) = ((9 * w / 10 : ℕ) : ℝ) + 3 * (K : ℝ) + 1 := by
        simp [Bs, add_assoc]
      have hKw : 3 * (K : ℝ) + 1 ≤ 1 / 10 * (w : ℝ) := by
        have a1 := h3K_L; have a2 := hw_lo
        rw [mul_div_assoc] at a1 a2
        linarith only [a1, a2, show (0 : ℝ) ≤ (N : ℝ) / L from div_nonneg hNpos.le hLpos.le]
      linarith only [hw9, hBs_r, hBr, hKw]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub hk₄_r]
    have hkr : (N : ℝ) ^ 2 / (20 * (Dε : ℝ)) ≤ (k₄ : ℝ) * (r : ℝ) := by
      rw [div_le_iff₀ h20D]
      have h0 := (div_le_iff₀ h15D).mp hk₄_ge
      nlinarith only [h0, hr_ge, hNpos, hDε_rpos]
    have hsav : (k₄ : ℝ) * (r : ℝ) * (Real.log (Bs : ℝ) - Real.log (B : ℝ)) ≤
        -(N : ℝ) ^ 2 / (400 * (Dε : ℝ)) := by
      calc (k₄ : ℝ) * (r : ℝ) * (Real.log (Bs : ℝ) - Real.log (B : ℝ))
          ≤ (k₄ : ℝ) * (r : ℝ) * (-(1 / 20)) :=
            mul_le_mul_of_nonneg_left hlog_diff (by positivity)
        _ ≤ ((N : ℝ) ^ 2 / (20 * (Dε : ℝ))) * (-(1 / 20)) := by linarith only [hkr]
        _ = -(N : ℝ) ^ 2 / (400 * (Dε : ℝ)) := by ring
    have hov : (N : ℝ) * Real.log 2 + (k₄ : ℝ) * (w : ℝ) * Real.log 2 ≤
        (N : ℝ) ^ 2 / L := by
      have hk₄_N : (k₄ : ℝ) ≤ (N : ℝ) :=
        le_trans (Nat.cast_le.mpr hk₄_r) (by linarith only [hwr_r, Nat.cast_nonneg (α := ℝ) w])
      have hkw : (k₄ : ℝ) * (w : ℝ) ≤ 3 / 5 * (N : ℝ) ^ 2 / L := by
        calc (k₄ : ℝ) * (w : ℝ) ≤ (N : ℝ) * (3 / 5 * (N : ℝ) / L) :=
              mul_le_mul hk₄_N hw_hi (Nat.cast_nonneg (α := ℝ) _) (by positivity)
          _ = 3 / 5 * (N : ℝ) ^ 2 / L := by ring
      have hN_sm : (N : ℝ) ≤ 1 / 5 * (N : ℝ) ^ 2 / L := by
        rw [le_div_iff₀ hLpos]
        have t : 5 * L ≤ (N : ℝ) := by nlinarith only [hL2_N, hL_num]
        nlinarith only [mul_le_mul_of_nonneg_left t hNpos.le]
      have hl2p : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      have c1 : (N : ℝ) * Real.log 2 ≤ (N : ℝ) := by nlinarith only [hlog2, hNpos]
      have c2 : (k₄ : ℝ) * (w : ℝ) * Real.log 2 ≤ (k₄ : ℝ) * (w : ℝ) := by
        nlinarith only [hlog2, show (0 : ℝ) ≤ (k₄ : ℝ) * (w : ℝ) by positivity]
      have c3 : 1 / 5 * (N : ℝ) ^ 2 / L + 3 / 5 * (N : ℝ) ^ 2 / L ≤ (N : ℝ) ^ 2 / L := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / L := by positivity
        linarith only [this, show 1 / 5 * (N : ℝ) ^ 2 / L + 3 / 5 * (N : ℝ) ^ 2 / L =
          4 / 5 * ((N : ℝ) ^ 2 / L) by ring]
      have _ := hl2p; linarith only [c1, c2, hN_sm, hkw, c3]
    have hgap31 : 31 * ((N : ℝ) ^ 2 / L) ≤ (N : ℝ) ^ 2 / (400 * (Dε : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hLpos (mul_pos (by norm_num) hDε_rpos)]
      have t : 12400 * (Dε : ℝ) ≤ L := by linarith only [hL, hDε_rpos]
      have m := mul_le_mul_of_nonneg_left t (sq_nonneg (N : ℝ))
      linarith only [m, show 31 * (N : ℝ) ^ 2 * (400 * (Dε : ℝ)) =
        (N : ℝ) ^ 2 * (12400 * (Dε : ℝ)) by ring]
    linarith only [hsav, hov, hgap31,
      show 30 * (N : ℝ) ^ 2 / L = 30 * ((N : ℝ) ^ 2 / L) by ring,
      show (k₄ : ℝ) * (r : ℝ) * Real.log (Bs : ℝ) +
        ((r : ℝ) - (k₄ : ℝ)) * (r : ℝ) * Real.log (B : ℝ) =
        (r : ℝ) ^ 2 * Real.log (B : ℝ) +
        (k₄ : ℝ) * (r : ℝ) * (Real.log (Bs : ℝ) - Real.log (B : ℝ)) by ring,
      show -(N : ℝ) ^ 2 / (400 * (Dε : ℝ)) = -((N : ℝ) ^ 2 / (400 * (Dε : ℝ))) by ring]
  -- Bound Term 7 (C4b)
  have ht7 : ((N * N ^ N * N ^ (w * r) *
      (w - 9 * w / 10 + 3 * K + 2) ^ ((r - N / 10 - 3 * K) * r) *
      B ^ (r ^ 2 - (r - N / 10 - 3 * K) * r) : ℕ) : ℝ) ≤ Real.exp M := by
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero (fun h => by simp [h] at hBpos)
    have hp7 : (0 : ℝ) < ((N * N ^ N * N ^ (w * r) *
        (w - 9 * w / 10 + 3 * K + 2) ^ ((r - N / 10 - 3 * K) * r) *
        B ^ (r ^ 2 - (r - N / 10 - 3 * K) * r) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN1
        (Nat.pow_pos hN1)) (Nat.pow_pos hN1)) (Nat.pow_pos (by omega))) (Nat.pow_pos hB1))
    refine hM_from_r2 _ hp7 ?_
    set t₀ := r - N / 10 - 3 * K
    have ht₀_le : t₀ ≤ r := by omega
    have ht₀_sub : t₀ * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r ht₀_le
    have hsub1 : N / 10 + 3 * K ≤ r := by
      have : ((N / 10 : ℕ) : ℝ) + 3 * (K : ℝ) ≤ (r : ℝ) := by
        linarith only [hN10_le, h3K_le, hr_ge, hNpos]
      exact_mod_cast this
    have ht₀_ge : 4 / 5 * (N : ℝ) ≤ (t₀ : ℝ) := by
      have he : (t₀ : ℝ) = (r : ℝ) - ((N / 10 : ℕ) : ℝ) - 3 * (K : ℝ) := by
        rw [show t₀ = r - (N / 10 + 3 * K) by omega, Nat.cast_sub hsub1]; push_cast; ring
      linarith only [he, hN10_le, h3K_le, hr_ge, hNpos]
    set Bsm := w - 9 * w / 10 + 3 * K + 2
    have hBsm_pos : (0 : ℝ) < (Bsm : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat_sm : (Bsm : ℝ) / (B : ℝ) ≤ 1 / 5 := by
      rw [div_le_iff₀ hBpos]
      have h9w_le : 9 * w / 10 ≤ w := by omega
      have h9w_ge : 9 / 10 * (w : ℝ) - 1 ≤ ((9 * w / 10 : ℕ) : ℝ) := by
        have h9 : (9 : ℝ) * (w : ℝ) < 10 * (((9 * w / 10 : ℕ) : ℝ) + 1) := by
          exact_mod_cast Nat.lt_mul_div_succ (9 * w) (by norm_num : 0 < 10)
        linarith only [h9]
      have hBsm_r : (Bsm : ℝ) = (w : ℝ) - ((9 * w / 10 : ℕ) : ℝ) + 3 * (K : ℝ) + 2 := by
        simp [Bsm, Nat.cast_sub h9w_le, add_assoc]
      have h2_small : (3 : ℝ) ≤ 1 / 100 * (N : ℝ) / L := by
        rw [le_div_iff₀ hLpos]; nlinarith only [hL2_N, hL_num]
      have hwl := hw_lo; have h3k := h3K_L; have h2s := h2_small
      rw [mul_div_assoc] at hwl h3k h2s
      linarith only [h9w_ge, hBsm_r, hBr, hwl, h3k, h2s, Nat.cast_nonneg (α := ℝ) K,
        show (0 : ℝ) ≤ (N : ℝ) / L by positivity]
    have hlog5 : (3 / 2 : ℝ) ≤ Real.log 5 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        simp only [← Real.exp_add]; norm_num
      have ep1 := Real.exp_pos 1
      have ep2 := Real.exp_pos (3 / 2)
      have h25 : Real.exp (3 / 2) * Real.exp (3 / 2) < 25 := by nlinarith only [he1, he3, ep1]
      nlinarith only [h25, ep2]
    have hlog_diff : Real.log (Bsm : ℝ) - Real.log (B : ℝ) ≤ -(3 / 2) := by
      rw [← Real.log_div hBsm_pos.ne' hBpos.ne']
      refine (Real.log_le_log (div_pos hBsm_pos hBpos) hrat_sm).trans ?_
      rw [one_div, Real.log_inv]; linarith only [hlog5]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub ht₀_sub]; push_cast
    have htr : 7 / 10 * (N : ℝ) ^ 2 ≤ (t₀ : ℝ) * (r : ℝ) := by
      have hm := mul_le_mul ht₀_ge hr_ge (by positivity) (by positivity)
      linarith only [hm, sq_nonneg (N : ℝ),
        show 4 / 5 * (N : ℝ) * (99 / 100 * (N : ℝ)) = 99 / 125 * (N : ℝ) ^ 2 by ring]
    have hsav : (t₀ : ℝ) * (r : ℝ) * (Real.log (Bsm : ℝ) - Real.log (B : ℝ)) ≤
        -(1 : ℝ) * (N : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog_diff (show 0 ≤ (t₀ : ℝ) * (r : ℝ) by positivity)
      linarith only [hm, htr, sq_nonneg (N : ℝ)]
    have hwrL : (w : ℝ) * (r : ℝ) * L ≤ 3 / 5 * (N : ℝ) ^ 2 := by
      have hr_N : (r : ℝ) ≤ (N : ℝ) := by linarith only [hwr_r, Nat.cast_nonneg (α := ℝ) w]
      have hwL : (w : ℝ) * L ≤ 3 / 5 * (N : ℝ) := (le_div_iff₀ hLpos).mp hw_hi
      have m1 := mul_le_mul_of_nonneg_right hr_N (mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hLpos.le)
      have m2 := mul_le_mul_of_nonneg_right hwL hNpos.le
      linarith only [m1, m2, show (r : ℝ) * ((w : ℝ) * L) = (w : ℝ) * (r : ℝ) * L by ring,
        show (N : ℝ) * ((w : ℝ) * L) = (w : ℝ) * L * (N : ℝ) by ring,
        show 3 / 5 * (N : ℝ) * (N : ℝ) = 3 / 5 * (N : ℝ) ^ 2 by ring]
    have h30L : 30 * (N : ℝ) ^ 2 / L ≤ 1 / 10 * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hLpos]
      have m := mul_le_mul_of_nonneg_left hL_num (sq_nonneg (N : ℝ))
      linarith only [m, sq_nonneg (N : ℝ),
        show 1 / 10 * (N : ℝ) ^ 2 * L = 1 / 10 * ((N : ℝ) ^ 2 * L) by ring]
    have hNL : L + (N : ℝ) * L ≤ 1 / 10 * (N : ℝ) ^ 2 := by
      have t1 : 20 * L ≤ (N : ℝ) := by nlinarith only [hL2_N, hL_num]
      have t2 := mul_le_mul_of_nonneg_left t1 hNpos.le
      have t3 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [t1, hL_num]
      have t4 := mul_le_mul_of_nonneg_right t3 hLpos.le
      linarith only [t2, t4, show (N : ℝ) * (20 * L) = 20 * ((N : ℝ) * L) by ring,
        show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    have hLdef : Real.log (N : ℝ) = L := rfl
    simp only [hLdef]
    linarith only [hsav, hwrL, h30L, hNL, sq_nonneg (N : ℝ),
      show (t₀ : ℝ) * (r : ℝ) * Real.log (Bsm : ℝ) +
        ((r : ℝ) ^ 2 - (t₀ : ℝ) * (r : ℝ)) * Real.log (B : ℝ) =
        (r : ℝ) ^ 2 * Real.log (B : ℝ) +
        (t₀ : ℝ) * (r : ℝ) * (Real.log (Bsm : ℝ) - Real.log (B : ℝ)) by ring]
  exact ⟨ht6, ht7⟩

private lemma largeM_term_hl_c1_le {N w r B h_thr c_thr : ℕ} {M : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ))
    (hDε_pos : 0 < Dε) (hDε_rpos : (0 : ℝ) < (Dε : ℝ)) (hDε_ge : (1000 : ℝ) ≤ (Dε : ℝ))
    (hL : 100000 * (Dε : ℝ) < Real.log (N : ℝ))
    (hL_num : 10000 ≤ Real.log (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL2_N : 100 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ))
    (hNDε : (1000 : ℝ) * (Dε : ℝ) ≤ (N : ℝ))
    (hBpos : (0 : ℝ) < (B : ℝ))
    (hlogB_ge : Real.log (N : ℝ) / 2 ≤ Real.log (B : ℝ))
    (hwr_r : (w : ℝ) + (r : ℝ) = (N : ℝ))
    (hr_ge : 99 / 100 * (N : ℝ) ≤ (r : ℝ))
    (hw_hi : (w : ℝ) ≤ 3 / 5 * (N : ℝ) / Real.log (N : ℝ))
    (hN10_le : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10)
    (hN10_ge : (N : ℝ) / 12 ≤ ((N / 10 : ℕ) : ℝ))
    (hht_ge : (N : ℝ) / (11 * (Dε : ℝ)) ≤ (h_thr : ℝ))
    (hht_le : (h_thr : ℝ) ≤ (N : ℝ) / (10 * (Dε : ℝ)))
    (hct_ge : (N : ℝ) / (7 * (Dε : ℝ)) ≤ (c_thr : ℝ))
    (hct_mul : 6 * (Dε : ℝ) * (c_thr : ℝ) ≤ (N : ℝ))
    (hlog2 : Real.log 2 < 1)
    (hM_from_r2 : ∀ X : ℝ, 0 < X →
      Real.log X ≤ (r : ℝ) ^ 2 * Real.log (B : ℝ) - 30 * (N : ℝ) ^ 2 / Real.log (N : ℝ) →
      X ≤ Real.exp M) :
    ((2 * (2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10))) : ℕ) : ℝ) ≤ Real.exp M ∧
    ((2 ^ N * N ^ (2 * (c_thr / 5)) * N ^ (2 * w * N) *
      B ^ ((r - c_thr / 5) * r) : ℕ) : ℝ) ≤ Real.exp M := by
  set L := Real.log (N : ℝ)
  have _ := hDε_pos
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero (fun h => by simp [h] at hBpos)
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by simp [h] at hNpos)
  have h7D : (0 : ℝ) < 7 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h40D : (0 : ℝ) < 40 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h50D : (0 : ℝ) < 50 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h132D : (0 : ℝ) < 132 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h300D : (0 : ℝ) < 300 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
  have h30L : 30 * (N : ℝ) ^ 2 / L ≤ (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ hLpos]
    have m := mul_le_mul_of_nonneg_left hL_num (sq_nonneg (N : ℝ))
    linarith only [m, sq_nonneg (N : ℝ)]
  have h10L_N : 10 * L ≤ (N : ℝ) := by nlinarith only [hL2_N, hL_num]
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := by linarith only [hlogB_ge, hLpos]
  have hl2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  -- Bound Term 1 (HL/HR)
  have ht1 : ((2 * (2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10))) : ℕ) : ℝ) ≤
      Real.exp M := by
    have hp1 : (0 : ℝ) <
        ((2 * (2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10))) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos
        (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))) (Nat.pow_pos hB1)))
    refine hM_from_r2 _ hp1 ?_
    have hht_10 : (h_thr : ℝ) ≤ (N : ℝ) / 10 := hht_le.trans
      (div_le_div_of_nonneg_left hNpos.le (by norm_num) (by linarith only [hDε_ge]))
    have hsub_le : h_thr * (N / 10) ≤ r ^ 2 := by
      have hm := mul_le_mul hht_10 hN10_le (Nat.cast_nonneg (α := ℝ) _) (by positivity)
      have hr2 := mul_le_mul hr_ge hr_ge (by positivity) (Nat.cast_nonneg (α := ℝ) r)
      exact_mod_cast (show (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 by
        linarith only [hm, hr2, sq_nonneg (N : ℝ),
          show (N : ℝ) / 10 * ((N : ℝ) / 10) = 1 / 100 * (N : ℝ) ^ 2 by ring,
          show 99 / 100 * (N : ℝ) * (99 / 100 * (N : ℝ)) =
            9801 / 10000 * (N : ℝ) ^ 2 by ring,
          show (r : ℝ) * (r : ℝ) = (r : ℝ) ^ 2 by ring])
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub hsub_le]; push_cast
    have hsav : (N : ℝ) ^ 2 * L / (300 * (Dε : ℝ)) ≤
        (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ) * Real.log (B : ℝ) := by
      have h1 : (N : ℝ) ^ 2 / (132 * (Dε : ℝ)) ≤ (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ) := by
        calc (N : ℝ) ^ 2 / (132 * (Dε : ℝ))
            = ((N : ℝ) / (11 * (Dε : ℝ))) * ((N : ℝ) / 12) := by ring
          _ ≤ (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ) :=
              mul_le_mul hht_ge hN10_ge (by positivity) (Nat.cast_nonneg (α := ℝ) _)
      calc (N : ℝ) ^ 2 * L / (300 * (Dε : ℝ))
          ≤ ((N : ℝ) ^ 2 / (132 * (Dε : ℝ))) * (L / 2) := by
            rw [div_mul_div_comm, div_le_div_iff₀ h300D (mul_pos h132D (by norm_num))]
            have m := mul_le_mul_of_nonneg_left hDε_rpos.le
              (mul_nonneg (sq_nonneg (N : ℝ)) hLpos.le)
            linarith only [m,
              show (N : ℝ) ^ 2 * L * (132 * (Dε : ℝ) * 2) =
                264 * ((Dε : ℝ) * ((N : ℝ) ^ 2 * L)) by ring,
              show (N : ℝ) ^ 2 * L * (300 * (Dε : ℝ)) =
                300 * ((Dε : ℝ) * ((N : ℝ) ^ 2 * L)) by ring]
        _ ≤ (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ) * Real.log (B : ℝ) :=
            mul_le_mul h1 hlogB_ge (by positivity) (by positivity)
    have hov : Real.log 2 + (N : ℝ) * Real.log 2 + (h_thr : ℝ) * (N : ℝ) * Real.log 2 ≤
        (N : ℝ) ^ 2 := by
      have c1 : Real.log 2 + (N : ℝ) * Real.log 2 ≤ 1 / 2 * (N : ℝ) ^ 2 := by
        have t1 : (10 : ℝ) ≤ (N : ℝ) := by linarith only [h10L_N, hL_num]
        have t2 := mul_le_mul_of_nonneg_left t1 hNpos.le
        nlinarith only [hlog2, hl2_nn, t1, t2]
      have c2 : (h_thr : ℝ) * (N : ℝ) * Real.log 2 ≤ 1 / 10 * (N : ℝ) ^ 2 := by
        have m1 := mul_le_mul_of_nonneg_right hht_10 hNpos.le
        have m2 : (h_thr : ℝ) * (N : ℝ) * Real.log 2 ≤ (h_thr : ℝ) * (N : ℝ) := by
          nlinarith only [hlog2, show (0 : ℝ) ≤ (h_thr : ℝ) * (N : ℝ) by positivity]
        linarith only [m1, m2, show (N : ℝ) / 10 * (N : ℝ) = 1 / 10 * (N : ℝ) ^ 2 by ring]
      linarith only [c1, c2, sq_nonneg (N : ℝ)]
    have h2sav : 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * L / (300 * (Dε : ℝ)) := by
      rw [le_div_iff₀ h300D]
      have t : 600 * (Dε : ℝ) ≤ L := by linarith only [hL, hDε_rpos]
      have m := mul_le_mul_of_nonneg_left t (sq_nonneg (N : ℝ))
      linarith only [m,
        show 2 * (N : ℝ) ^ 2 * (300 * (Dε : ℝ)) = (N : ℝ) ^ 2 * (600 * (Dε : ℝ)) by ring]
    have _ := hlogB_nn
    linarith only [hsav, hov, h2sav, h30L,
      show ((r : ℝ) ^ 2 - (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ)) * Real.log (B : ℝ) =
        (r : ℝ) ^ 2 * Real.log (B : ℝ) -
        (h_thr : ℝ) * ((N / 10 : ℕ) : ℝ) * Real.log (B : ℝ) by ring]
  -- Bound Term 2 (C1)
  have ht2 : ((2 ^ N * N ^ (2 * (c_thr / 5)) * N ^ (2 * w * N) *
      B ^ ((r - c_thr / 5) * r) : ℕ) : ℝ) ≤ Real.exp M := by
    have hp2 : (0 : ℝ) < ((2 ^ N * N ^ (2 * (c_thr / 5)) * N ^ (2 * w * N) *
        B ^ ((r - c_thr / 5) * r) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.pow_pos (by norm_num)) (Nat.pow_pos hN1)) (Nat.pow_pos hN1)) (Nat.pow_pos hB1))
    refine hM_from_r2 _ hp2 ?_
    set k₁ := c_thr / 5
    have hk₁_ge : (N : ℝ) / (40 * (Dε : ℝ)) ≤ (k₁ : ℝ) := by
      have hc : (c_thr : ℝ) < 5 * ((k₁ : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ c_thr (by norm_num : 0 < 5)
      rw [div_le_iff₀ h40D]
      have h0 := (div_le_iff₀ h7D).mp hct_ge; nlinarith only [hc, h0, hNDε, hDε_rpos]
    have hk₁_r : k₁ ≤ r := by
      have : (k₁ : ℝ) ≤ (r : ℝ) := by
        have hk : (k₁ : ℝ) ≤ (c_thr : ℝ) := by exact_mod_cast Nat.div_le_self c_thr 5
        nlinarith only [hk, hct_mul, hr_ge, hDε_ge, hNpos]
      exact_mod_cast this
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]; push_cast; rw [Nat.cast_sub hk₁_r]
    have hLdef : Real.log (N : ℝ) = L := rfl
    simp only [hLdef]
    have hov : (N : ℝ) * Real.log 2 + 2 * (k₁ : ℝ) * L + 2 * (w : ℝ) * (N : ℝ) * L ≤
        2 * (N : ℝ) ^ 2 := by
      have hk₁_N : (k₁ : ℝ) ≤ (N : ℝ) :=
        le_trans (Nat.cast_le.mpr hk₁_r) (by linarith only [hwr_r, Nat.cast_nonneg (α := ℝ) w])
      have c1 : (N : ℝ) * Real.log 2 ≤ 1 / 10 * (N : ℝ) ^ 2 := by
        have t1 : (10 : ℝ) ≤ (N : ℝ) := by linarith only [h10L_N, hL_num]
        have t2 := mul_le_mul_of_nonneg_left t1 hNpos.le
        nlinarith only [hlog2, t2]
      have c2 : 2 * (k₁ : ℝ) * L ≤ 1 / 5 * (N : ℝ) ^ 2 := by
        have m1 := mul_le_mul_of_nonneg_right hk₁_N hLpos.le
        have m2 := mul_le_mul_of_nonneg_left h10L_N hNpos.le
        linarith only [m1, m2, show (N : ℝ) * (10 * L) = 10 * ((N : ℝ) * L) by ring,
          show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
      have c3 : 2 * (w : ℝ) * (N : ℝ) * L ≤ 6 / 5 * (N : ℝ) ^ 2 := by
        have hwL : (w : ℝ) * L ≤ 3 / 5 * (N : ℝ) := (le_div_iff₀ hLpos).mp hw_hi
        have m := mul_le_mul_of_nonneg_right hwL hNpos.le
        linarith only [m, show (w : ℝ) * L * (N : ℝ) = (w : ℝ) * (N : ℝ) * L by ring,
          show 3 / 5 * (N : ℝ) * (N : ℝ) = 3 / 5 * (N : ℝ) ^ 2 by ring]
      linarith only [c1, c2, c3, sq_nonneg (N : ℝ)]
    have hsav : 3 * (N : ℝ) ^ 2 ≤ (k₁ : ℝ) * (r : ℝ) * Real.log (B : ℝ) := by
      have h1 : (N : ℝ) ^ 2 / (50 * (Dε : ℝ)) ≤ (k₁ : ℝ) * (r : ℝ) := by
        rw [div_le_iff₀ h50D]
        have h0 := (div_le_iff₀ h40D).mp hk₁_ge
        nlinarith only [h0, hr_ge, hNpos, hDε_rpos]
      have h2 : 3 * (N : ℝ) ^ 2 ≤ ((N : ℝ) ^ 2 / (50 * (Dε : ℝ))) * (L / 2) := by
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos h50D (by norm_num))]
        have t : 300 * (Dε : ℝ) ≤ L := by linarith only [hL, hDε_rpos]
        have m := mul_le_mul_of_nonneg_left t (sq_nonneg (N : ℝ))
        linarith only [m,
          show 3 * (N : ℝ) ^ 2 * (50 * (Dε : ℝ) * 2) =
            (N : ℝ) ^ 2 * (300 * (Dε : ℝ)) by ring]
      exact h2.trans (mul_le_mul h1 hlogB_ge (by positivity) (by positivity))
    linarith only [hov, hsav, h30L,
      show ((r : ℝ) - (k₁ : ℝ)) * (r : ℝ) * Real.log (B : ℝ) =
        (r : ℝ) ^ 2 * Real.log (B : ℝ) - (k₁ : ℝ) * (r : ℝ) * Real.log (B : ℝ) by ring]
  exact ⟨ht1, ht2⟩

theorem eventually_card_largeM_le_F0 : ∀ᶠ N : ℕ in atTop,
    letI := Classical.decPred fun op : Fin N → Fin N → Fin N =>
      Dε * maxIndepCard op < (Dε - 1) * N
    (((allSemigroups N).filter fun op => Dε * maxIndepCard op < (Dε - 1) * N).card : ℝ) ≤
      Real.exp (-2 * (N : ℝ) * Real.log (N : ℝ)) * (F0 N : ℝ) := by
  have hDε_pos : 0 < Dε := by unfold Dε; positivity
  have hDε_rpos : (0 : ℝ) < (Dε : ℝ) := Nat.cast_pos.mpr hDε_pos
  filter_upwards [eventually_log_F0_ge, eventually_phi_gaps,
    tendsto_log_nat.eventually_gt_atTop (100000 * (Dε : ℝ)),
    tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40000)),
    (tendsto_pow_log_div_nat 5).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hF0_ge haps hL hrat hL5
  classical
  dsimp only at hF0_ge haps hL hrat hL5 ⊢
  rcases haps with ⟨hgap_lo, _, hgap_hi, _⟩
  set L := Real.log (N : ℝ)
  have hDε_ge : (1000 : ℝ) ≤ (Dε : ℝ) := by
    have : 10 ^ 3 ≤ Dε := by unfold Dε; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact_mod_cast this
  have hL_num : 10000 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [L] at hL_num; linarith
    · exact Nat.cast_pos.mpr h
  have hNL5 : L ^ 5 < (N : ℝ) := by simpa using (div_lt_iff₀ hNpos).mp hL5
  have hL2_N : 100 * L ^ 2 ≤ (N : ℝ) := by
    have hL2 : (100 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_num]
    have hL3 : (100 : ℝ) ≤ L ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right hL2 hLpos.le, hL_num,
        show L ^ 2 * L = L ^ 3 by ring]
    have hm : 100 * L ^ 2 ≤ L ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_right hL3 (sq_nonneg L)
    linarith only [hm, hNL5, show L ^ 3 * L ^ 2 = L ^ 5 by ring]
  have hN_ge : 1000 ≤ N := Nat.cast_le.mp (show (1000 : ℝ) ≤ (N : ℝ) by
    nlinarith only [hL2_N, hL_num])
  have hN1 : 1 ≤ N := by omega
  set K : ℕ := Nat.floor ((N : ℝ) / L ^ 2)
  have hK_le : (K : ℝ) ≤ (N : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
  have hK_gt : (N : ℝ) / L ^ 2 - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have h1_2L2 : (1 : ℝ) ≤ (N : ℝ) / (2 * L ^ 2) :=
    (one_le_div (by positivity)).mpr (by linarith only [hL2_N, sq_nonneg L])
  have hK_ge : (N : ℝ) / (2 * L ^ 2) ≤ (K : ℝ) := by
    have heq : (N : ℝ) / L ^ 2 - (N : ℝ) / (2 * L ^ 2) = (N : ℝ) / (2 * L ^ 2) := by
      field_simp; ring
    linarith only [hK_gt, h1_2L2, heq]
  have hK_pos : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (h1_2L2.trans hK_ge))
  have hK_small : 30 * K ≤ N := by
    have h1 : (K : ℝ) * L ^ 2 ≤ (N : ℝ) := (le_div_iff₀ (sq_pos_of_pos hLpos)).mp hK_le
    have h2 : (30 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_num]
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K)
    exact_mod_cast (show (30 : ℝ) * (K : ℝ) ≤ (N : ℝ) by
      linarith only [h1, h3, show (K : ℝ) * 30 = 30 * (K : ℝ) by ring])
  have h3K1 : 3 * (K : ℝ) + 1 ≤ 4 * (N : ℝ) / L ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / L ^ 2 :=
      (one_le_div (by positivity)).mpr (by linarith only [hL2_N, sq_nonneg L])
    have h2 : 3 * ((N : ℝ) / L ^ 2) + (N : ℝ) / L ^ 2 = 4 * (N : ℝ) / L ^ 2 := by ring
    linarith only [hK_le, h1, h2]
  rw [Finset.filter_congr_decidable]
  set S := (allSemigroups N).filter fun op => Dε * maxIndepCard op < (Dε - 1) * N
  -- Bound each fixed `(steps, R, E)` fiber by `M_fib` satisfying
  -- `log M_fib ≤ log (F0 N) - 20 * N^2 / L`.
  have hfiber_real : ∀ (steps : List (CompStep N)) (R : Finset (Fin N))
      (E : Fin N → Finset (Fin N)),
      (∀ x, (E x).card ≤ 3 * K) →
      let F := S.filter fun op => ValidSteps op K Finset.univ steps R ∧
        ∀ x, leftHit op x R = E x
      (F.card : ℝ) ≤ Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
    intro steps R E hE F
    by_cases hFne : F.card = 0
    · rw [hFne, Nat.cast_zero]; exact (Real.exp_pos _).le
    have hF_prop : ∀ op ∈ F, Assoc op ∧ ValidSteps op K Finset.univ steps R ∧
        (∀ x, leftHit op x R = E x) ∧ Dε * maxIndepCard op < (Dε - 1) * N := by
      intro op hop
      rcases Finset.mem_filter.mp hop with ⟨hopS, hv, hleft⟩
      rcases Finset.mem_filter.mp hopS with ⟨hopA, hmax⟩
      exact ⟨(Finset.mem_filter.mp hopA).2, hv, hleft, hmax⟩
    set w := Rᶜ.card
    set r := R.card
    have hwr : w + r = N := by dsimp [w, r]; simp [Finset.card_compl_add_card]
    have hwr_r : (w : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hwr
    set B := w + 3 * K + 1
    have hB1 : 1 ≤ B := by omega
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    have hBr : (B : ℝ) = (w : ℝ) + 3 * (K : ℝ) + 1 := by simp [B, add_assoc]
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
    -- Helper comparing `r^2 * log B` with `phi N B` when `B < N`.
    have hr2_phi : B < N → (r : ℝ) ^ 2 * Real.log (B : ℝ) ≤
        phi N B + 8 * (N : ℝ) ^ 2 / L := by
      intro hBN
      have hlogB_le : Real.log (B : ℝ) ≤ L :=
        Real.log_le_log hBpos (by exact_mod_cast hBN.le)
      have hsub : (r : ℝ) ≤ ((N - B : ℕ) : ℝ) + (3 * (K : ℝ) + 1) := by
        rw [Nat.cast_sub hBN.le]; linarith only [hwr_r, hBr]
      have hnb_le : ((N - B : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_sub hBN.le]; linarith only [hBpos]
      have hr_le : (r : ℝ) ≤ (N : ℝ) := by linarith only [hwr_r, Nat.cast_nonneg (α := ℝ) w]
      have hdiff : (r : ℝ) ^ 2 - ((N - B : ℕ) : ℝ) ^ 2 ≤ 2 * (N : ℝ) * (3 * (K : ℝ) + 1) := by
        have h1 : (r : ℝ) - ((N - B : ℕ) : ℝ) ≤ 3 * (K : ℝ) + 1 := by linarith only [hsub]
        have h2 : (r : ℝ) + ((N - B : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hr_le, hnb_le]
        have hnn : 0 ≤ (r : ℝ) + ((N - B : ℕ) : ℝ) := by positivity
        rcases le_or_gt ((r : ℝ) - ((N - B : ℕ) : ℝ)) 0 with hn | hp
        · have hle : (r : ℝ) ^ 2 - ((N - B : ℕ) : ℝ) ^ 2 ≤ 0 := by
            linarith only [mul_nonpos_of_nonneg_of_nonpos hnn hn,
              show ((r : ℝ) + ((N - B : ℕ) : ℝ)) * ((r : ℝ) - ((N - B : ℕ) : ℝ)) =
                (r : ℝ) ^ 2 - ((N - B : ℕ) : ℝ) ^ 2 by ring]
          exact hle.trans (by positivity)
        · calc (r : ℝ) ^ 2 - ((N - B : ℕ) : ℝ) ^ 2
              = ((r : ℝ) + ((N - B : ℕ) : ℝ)) * ((r : ℝ) - ((N - B : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (N : ℝ)) * (3 * (K : ℝ) + 1) := mul_le_mul h2 h1 hp.le (by positivity)
      have h2 : (3 : ℝ) * (K : ℝ) + 1 ≤ 4 * (N : ℝ) / L ^ 2 := h3K1
      have h3 : 2 * (N : ℝ) * (3 * (K : ℝ) + 1) ≤ 2 * (N : ℝ) * (4 * (N : ℝ) / L ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have herr : 2 * (N : ℝ) * (3 * (K : ℝ) + 1) * Real.log (B : ℝ) ≤
          8 * (N : ℝ) ^ 2 / L :=
        (mul_le_mul h3 hlogB_le hlogB_nn (by positivity)).trans
          (le_of_eq (by field_simp; ring))
      dsimp [phi]
      have hm := mul_le_mul_of_nonneg_right hdiff hlogB_nn
      linarith only [hm, herr,
        show ((r : ℝ) ^ 2 - ((N - B : ℕ) : ℝ) ^ 2) * Real.log (B : ℝ) =
          (r : ℝ) ^ 2 * Real.log (B : ℝ) - ((N - B : ℕ) : ℝ) ^ 2 * Real.log (B : ℝ) by ring]
    have hlog_basic : ((F.card : ℝ) > 0) →
        (Real.log (F.card : ℝ) ≤ Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) →
        (F.card : ℝ) ≤ Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) :=
      fun hpos hle => (Real.log_le_iff_le_exp hpos).mp hle
    have hFc_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hFne)
    refine hlog_basic hFc_pos ?_
    have hbasic_log : Real.log (F.card : ℝ) ≤ (r : ℝ) ^ 2 * Real.log (B : ℝ) := by
      have hb : (F.card : ℝ) ≤ ((B ^ (r ^ 2) : ℕ) : ℝ) := Nat.cast_le.mpr
        (card_fiber_basic_le F steps R E (fun op hop => ⟨(hF_prop op hop).1,
          (hF_prop op hop).2.1, (hF_prop op hop).2.2.1⟩) hE)
      exact (Real.log_le_log hFc_pos hb).trans (by rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow])
    have h28L : 28 * (N : ℝ) ^ 2 / L ≤ 1 / 300 * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hLpos, mul_assoc, mul_comm ((N : ℝ) ^ 2) L, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL_num]) (sq_nonneg (N : ℝ))
    rcases lt_or_ge (B : ℝ) (9 / 20 * (N : ℝ) / L) with hBlo | hBge
    · -- Regime 1: `B < 0.45 N / L`
      have hBN : B < N := by
        have h1 : 9 / 20 * (N : ℝ) / L ≤ (N : ℝ) := by
          rw [div_le_iff₀ hLpos]
          linarith only [hNpos, mul_le_mul_of_nonneg_left
            (show (1 : ℝ) ≤ L by linarith only [hL_num]) hNpos.le]
        exact Nat.cast_lt.mp (lt_of_lt_of_le hBlo h1)
      have h1 := hr2_phi hBN; have h2 := hgap_lo B hB1 hBlo
      rw [mul_div_assoc] at h1 h28L ⊢
      linarith only [hbasic_log, h1, h2, h28L]
    rcases lt_or_ge (11 / 20 * (N : ℝ) / L) (B : ℝ) with hBhi | hBmid
    · -- Regime 2: `B > 0.55 N / L`
      rcases lt_or_ge B N with hBN | hBN
      · have h1 := hr2_phi hBN; have h2 := hgap_hi B hBhi hBN
        rw [mul_div_assoc] at h1 h28L ⊢
        linarith only [hbasic_log, h1, h2, h28L]
      · -- `B ≥ N`, hence `r ≤ 3 K + 1 ≤ N / 3`
        have hK3 : 4 * (N : ℝ) / L ^ 2 ≤ (N : ℝ) / 3 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num)]
          have hL2 : (12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_num]
          linarith only [mul_le_mul_of_nonneg_left hL2 hNpos.le]
        have hr_small : (r : ℝ) ≤ (N : ℝ) / 3 := by
          have hNB : (N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBN
          linarith only [hNB, hBr, hwr_r, h3K1, hK3]
        have hB2N : (B : ℝ) ≤ 2 * (N : ℝ) := by
          have hwN : (w : ℝ) ≤ (N : ℝ) := by linarith only [hwr_r, Nat.cast_nonneg (α := ℝ) r]
          linarith only [hBr, hwN, h3K1, hK3, hNpos]
        have hlogB2 : Real.log (B : ℝ) ≤ 2 * L := by
          refine (Real.log_le_log hBpos hB2N).trans ?_
          rw [Real.log_mul (by norm_num) hNpos.ne']
          have hdef : Real.log (N : ℝ) = L := rfl
          rw [hdef]; linarith only [Real.log_two_lt_d9, hL_num]
        have hr2B : (r : ℝ) ^ 2 * Real.log (B : ℝ) ≤ 2 / 9 * (N : ℝ) ^ 2 * L := by
          have h1 : (r : ℝ) ^ 2 ≤ ((N : ℝ) / 3) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hr_small 2
          have hm := mul_le_mul h1 hlogB2 hlogB_nn (by positivity)
          linarith only [hm,
            show ((N : ℝ) / 3) ^ 2 * (2 * L) = 2 / 9 * (N : ℝ) ^ 2 * L by ring]
        have hF0_half : 1 / 2 * (N : ℝ) ^ 2 * L ≤ Real.log (F0 N : ℝ) := by
          have h1 : Real.log (2 * L) < 1 / 40000 * L := (div_lt_iff₀ hLpos).mp hrat
          have h2 : 4 * Real.log (2 * L) / L < 4 / 40000 := by
            rw [mul_div_assoc]; linarith only [hrat]
          have hc : 1 / 2 * L ≤ L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L := by
            linarith only [h1, h2, hL_num]
          linarith only [hF0_ge, mul_le_mul_of_nonneg_left hc (sq_nonneg (N : ℝ)),
            show (N : ℝ) ^ 2 * (1 / 2 * L) = 1 / 2 * (N : ℝ) ^ 2 * L by ring]
        have hgapN : 20 * (N : ℝ) ^ 2 / L ≤ 1 / 4 * (N : ℝ) ^ 2 * L := by
          have h1 : 20 * (N : ℝ) ^ 2 / L ≤ (N : ℝ) ^ 2 := by
            rw [div_le_iff₀ hLpos]
            linarith only [mul_le_mul_of_nonneg_left
              (show (20 : ℝ) ≤ L by linarith only [hL_num]) (sq_nonneg (N : ℝ))]
          have h2 : (N : ℝ) ^ 2 * 4 ≤ (N : ℝ) ^ 2 * L :=
            mul_le_mul_of_nonneg_left (by linarith only [hL_num]) (sq_nonneg (N : ℝ))
          linarith only [h1, h2, sq_nonneg (N : ℝ)]
        have hN2L : 0 ≤ (N : ℝ) ^ 2 * L := by positivity
        linarith only [hbasic_log, hr2B, hF0_half, hgapN, hN2L]
    · -- Regime 3 (Middle Window): `0.45 N / L ≤ B ≤ 0.55 N / L`!
      have hBN : B < N := Nat.cast_lt.mp (lt_of_le_of_lt hBmid (by
        rw [div_lt_iff₀ hLpos]
        linarith only [hNpos, mul_le_mul_of_nonneg_left
          (show (1 : ℝ) ≤ L by linarith only [hL_num]) hNpos.le]))
      have hr2_F0 : (r : ℝ) ^ 2 * Real.log (B : ℝ) ≤
          Real.log (F0 N : ℝ) + 8 * (N : ℝ) ^ 2 / L :=
        (hr2_phi hBN).trans (add_le_add_left (phi_le_log_F0 hB1 hBN) _)
      have h4L : 4 * (N : ℝ) / L ^ 2 ≤ 1 / 100 * (N : ℝ) / L := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]
        have hm := mul_le_mul_of_nonneg_left (show (400 : ℝ) ≤ L by linarith only [hL_num])
          (mul_nonneg hNpos.le hLpos.le)
        linarith only [hm,
          show 400 * ((N : ℝ) * L) = 400 * (N : ℝ) * L by ring,
          show L * ((N : ℝ) * L) = (N : ℝ) * L ^ 2 by ring]
      have hw_lo : 2 / 5 * (N : ℝ) / L ≤ (w : ℝ) := by
        have h3K_L : 3 * (K : ℝ) + 1 ≤ 1 / 100 * ((N : ℝ) / L) := by
          simpa only [mul_div_assoc] using h3K1.trans h4L
        have hb : 9 / 20 * ((N : ℝ) / L) ≤ (B : ℝ) := by rwa [mul_div_assoc] at hBge
        rw [mul_div_assoc]
        linarith only [hb, hBr, h3K_L, show (0 : ℝ) ≤ (N : ℝ) / L by positivity]
      have hw_hi : (w : ℝ) ≤ 3 / 5 * (N : ℝ) / L := by
        have hb := hBmid
        rw [mul_div_assoc] at hb ⊢
        linarith only [hb, hBr, Nat.cast_nonneg (α := ℝ) K,
          show (0 : ℝ) ≤ (N : ℝ) / L by positivity]
      have hw_small : 10 * Dε * w ≤ N := by
        have h1 : (w : ℝ) * L ≤ 3 / 5 * (N : ℝ) := (le_div_iff₀ hLpos).mp hw_hi
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 * (Dε : ℝ) by positivity)
        have h3 := mul_le_mul_of_nonneg_right
          (show 6 * (Dε : ℝ) ≤ L by linarith only [hL, hDε_rpos]) hNpos.le
        have h4 : (10 * (Dε : ℝ) * (w : ℝ)) * L ≤ (N : ℝ) * L := by
          linarith only [h2, h3,
            show 10 * (Dε : ℝ) * ((w : ℝ) * L) = (10 * (Dε : ℝ) * (w : ℝ)) * L by ring,
            show 10 * (Dε : ℝ) * (3 / 5 * (N : ℝ)) = 6 * (Dε : ℝ) * (N : ℝ) by ring,
            show L * (N : ℝ) = (N : ℝ) * L by ring]
        exact_mod_cast (mul_le_mul_iff_left₀ hLpos).mp h4
      have hr_ge : 99 / 100 * (N : ℝ) ≤ (r : ℝ) := by
        have hw1 : (w : ℝ) ≤ 1 / 100 * (N : ℝ) := hw_hi.trans (by
          rw [div_le_iff₀ hLpos]
          linarith only [mul_le_mul_of_nonneg_left
            (show (60 : ℝ) ≤ L by linarith only [hL_num]) hNpos.le])
        linarith only [hwr_r, hw1]
      have hlogB_le : Real.log (B : ℝ) ≤ L :=
        Real.log_le_log hBpos (by exact_mod_cast hBN.le)
      have hlogB_ge : L / 2 ≤ Real.log (B : ℝ) := by
        have hBsq : (N : ℝ) ≤ (B : ℝ) ^ 2 := by
          have h1 : (N : ℝ) / (3 * L) ≤ (B : ℝ) := le_trans (by
            rw [div_le_div_iff₀ (by positivity) hLpos]
            have hnl : 0 ≤ (N : ℝ) * L := by positivity
            linarith only [hnl, show 9 / 20 * (N : ℝ) * (3 * L) = 27 / 20 * ((N : ℝ) * L) by ring])
            hBge
          have h2 : 9 * L ^ 2 ≤ (N : ℝ) := by linarith only [hL2_N, sq_nonneg L]
          calc (N : ℝ) ≤ ((N : ℝ) / (3 * L)) ^ 2 := by
                rw [div_pow, le_div_iff₀ (by positivity)]
                linarith only [mul_le_mul_of_nonneg_left h2 hNpos.le,
                  show (3 * L) ^ 2 = 9 * L ^ 2 by ring,
                  show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
            _ ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have := Real.log_le_log hNpos hBsq
        rw [Real.log_pow] at this; push_cast at this; linarith
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hmid := card_fiber_largeM_middle_le F steps R E hN1 hF_prop hE hw_small hK_small
      dsimp only at hmid
      set h_thr := N / (10 * Dε)
      set c_thr := N / (6 * Dε)
      have hNDε : (1000 : ℝ) * (Dε : ℝ) ≤ (N : ℝ) := by
        have t1 : (1000 : ℝ) * (Dε : ℝ) ≤ L := by linarith only [hL, hDε_rpos]
        have t2 : L ≤ L ^ 2 := by nlinarith only [hL_num]
        linarith only [t1, t2, hL2_N, sq_nonneg L]
      have hht_ge : (N : ℝ) / (11 * (Dε : ℝ)) ≤ (h_thr : ℝ) := by
        have h10p : (0 : ℝ) < 10 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
        have h110p : (0 : ℝ) < 110 * (Dε : ℝ) := mul_pos (by norm_num) hDε_rpos
        have t0 : (N : ℝ) / (10 * (Dε : ℝ)) - 1 ≤ (h_thr : ℝ) := by
          have h := Nat.lt_mul_div_succ N (Nat.mul_pos (by norm_num : 0 < 10) hDε_pos)
          have hr : (N : ℝ) < 10 * (Dε : ℝ) * ((h_thr : ℝ) + 1) := by exact_mod_cast h
          rw [sub_le_iff_le_add, div_le_iff₀ h10p]
          linarith only [hr, show ((h_thr : ℝ) + 1) * (10 * (Dε : ℝ)) =
            10 * (Dε : ℝ) * ((h_thr : ℝ) + 1) by ring]
        have h1 : (1 : ℝ) ≤ (N : ℝ) / (110 * (Dε : ℝ)) :=
          (one_le_div h110p).mpr (by linarith only [hNDε, hDε_rpos])
        have hDne : (Dε : ℝ) ≠ 0 := hDε_rpos.ne'
        have heq : (N : ℝ) / (10 * (Dε : ℝ)) - (N : ℝ) / (110 * (Dε : ℝ)) =
            (N : ℝ) / (11 * (Dε : ℝ)) := by field_simp; ring
        linarith only [t0, h1, heq]
      have hht_le : (h_thr : ℝ) ≤ (N : ℝ) / (10 * (Dε : ℝ)) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hDε_rpos)]
        have hm : 10 * (Dε : ℝ) * (h_thr : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.mul_div_le N (10 * Dε)
        linarith only [hm, show (h_thr : ℝ) * (10 * (Dε : ℝ)) =
          10 * (Dε : ℝ) * (h_thr : ℝ) by ring]
      have hct_ge : (N : ℝ) / (7 * (Dε : ℝ)) ≤ (c_thr : ℝ) := by
        have h := Nat.lt_mul_div_succ N (Nat.mul_pos (by norm_num : 0 < 6) hDε_pos)
        have hr : (N : ℝ) < 6 * (Dε : ℝ) * ((c_thr : ℝ) + 1) := by exact_mod_cast h
        rw [div_le_iff₀ (mul_pos (by norm_num) hDε_rpos)]
        nlinarith only [hr, hNDε, hDε_rpos]
      have hN10_le' : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
        have h : 10 * ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 10
        linarith only [h]
      have hN10_ge' : (N : ℝ) / 12 ≤ ((N / 10 : ℕ) : ℝ) := by
        have h : (N : ℝ) < 10 * (((N / 10 : ℕ) : ℝ) + 1) := by
          exact_mod_cast Nat.lt_mul_div_succ N (by norm_num : 0 < 10)
        nlinarith only [h, hL2_N, hL_num]
      have h3K_le' : 3 * (K : ℝ) ≤ (N : ℝ) / 100 := by
        have h1 : 4 * (N : ℝ) / L ^ 2 ≤ (N : ℝ) / 100 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) (by norm_num)]
          have h2 : (400 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_num]
          linarith only [mul_le_mul_of_nonneg_left h2 hNpos.le]
        linarith only [h3K1, h1]
      have hct_mul' : 6 * (Dε : ℝ) * (c_thr : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.mul_div_le N (6 * Dε)
      -- Target per-term log bound: each of the 7 summands is ≤ `exp (M)` where
      -- `M := log (F0 N) - 20 * N^2 / L - 3` (since `7 * exp M ≤ exp (M + 3)`!).
      set M := Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L - 3
      have hM_from_r2 : ∀ x : ℝ, 0 < x →
          Real.log x ≤ (r : ℝ) ^ 2 * Real.log (B : ℝ) - 30 * (N : ℝ) ^ 2 / L →
          x ≤ Real.exp M := fun x hx hle => by
        rw [← Real.log_le_iff_le_exp hx]
        have h3le : 3 ≤ 2 * (N : ℝ) ^ 2 / L := by
          rw [le_div_iff₀ hLpos]
          have t1 : 3 * L ≤ (N : ℝ) := by nlinarith only [hL2_N, hL_num]
          have t2 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [t1, hL_num]
          have t3 := mul_le_mul t1 t2 (by positivity) hNpos.le
          linarith only [t3, hLpos, show 3 * L * 1 = 3 * L by ring,
            show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
        have _ := hlogB_le
        linarith only [hle, hr2_F0, h3le, show (0 : ℝ) ≤ (N : ℝ) ^ 2 / L by positivity,
          show 8 * (N : ℝ) ^ 2 / L = 8 * ((N : ℝ) ^ 2 / L) by ring,
          show 20 * (N : ℝ) ^ 2 / L = 20 * ((N : ℝ) ^ 2 / L) by ring,
          show 30 * (N : ℝ) ^ 2 / L = 30 * ((N : ℝ) ^ 2 / L) by ring,
          show 2 * (N : ℝ) ^ 2 / L = 2 * ((N : ℝ) ^ 2 / L) by ring]
      obtain ⟨ht1, ht2⟩ := largeM_term_hl_c1_le hNpos hDε_pos hDε_rpos hDε_ge hL hL_num hLpos
        hL2_N hNDε hBpos hlogB_ge hwr_r hr_ge hw_hi hN10_le' hN10_ge' hht_ge hht_le hct_ge
        hct_mul' hlog2 hM_from_r2
      -- Bound Terms 3, 4, 5 (C2, C3a, C3b) via helper
      obtain ⟨ht3, ht4, ht5⟩ := largeM_term_c2_c3_le (w := w) hN1 hL
        (by linarith only [hL2_N, sq_nonneg L]) hB1 hlogB_ge
        (by linarith only [hr_ge, hNpos])
        (by linarith only [hwr_r, Nat.cast_nonneg (α := ℝ) w])
        (by
          have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hLpos).mp hw_hi) hNpos.le
          change 2 * (w : ℝ) * (N : ℝ) * L ≤ 6 / 5 * (N : ℝ) ^ 2
          linarith only [h2,
            show 2 * (w : ℝ) * (N : ℝ) * L = 2 * ((w : ℝ) * L * (N : ℝ)) by ring,
            show 3 / 5 * (N : ℝ) * (N : ℝ) = 3 / 5 * (N : ℝ) ^ 2 by ring])
        h3K_le' hct_ge hct_mul' hM_from_r2
      obtain ⟨ht6, ht7⟩ := largeM_term_c4_le hNpos hN1 hDε_pos hDε_rpos hDε_ge hL hL_num hLpos
        hL2_N hNL5 hNDε hBpos hBr hwr_r hr_ge hw_lo hw_hi h3K1 h4L hN10_le' h3K_le' hct_ge
        hct_mul' hlog2 hM_from_r2
      -- Sum the 7 terms: `F.card ≤ 7 * exp M ≤ exp (M + 3)`!
      have hcast : (F.card : ℝ) ≤ 7 * Real.exp M := by
        have hmid' : F.card ≤
            2 * (2 ^ N * 2 ^ (h_thr * N) * B ^ (r ^ 2 - h_thr * (N / 10))) +
            2 ^ N * N ^ (2 * (c_thr / 5)) * N ^ (2 * w * N) * B ^ ((r - c_thr / 5) * r) +
            2 ^ N * N ^ (c_thr / 3) * N ^ (2 * w * N) *
              B ^ ((r - c_thr / 3) * r + (c_thr / 3) * (N / 10 + 3 * K)) +
            N * 2 ^ N * N ^ N * B ^ (r * (r - N / 30)) +
            2 ^ N * N ^ (c_thr / 3) * N ^ (2 * w * N) *
              B ^ (r * (r - c_thr / 3) + (c_thr / 3) * (2 * (N / 10))) +
            2 ^ N * 2 ^ ((c_thr / 2) * w) * (9 * w / 10 + 3 * K + 1) ^ ((c_thr / 2) * r) *
              B ^ ((r - c_thr / 2) * r) +
            N * N ^ N * N ^ (w * r) *
              (w - 9 * w / 10 + 3 * K + 2) ^ ((r - N / 10 - 3 * K) * r) *
              B ^ (r ^ 2 - (r - N / 10 - 3 * K) * r) := hmid
        refine (Nat.cast_le.mpr hmid').trans ?_
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]
        exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add ht1 ht2) ht3) ht4) ht5) ht6) ht7).trans (le_of_eq (by ring))
      have h7 : (7 : ℝ) ≤ Real.exp 3 := by
        have he := Real.exp_one_gt_d9
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        have ep := Real.exp_pos (1 : ℝ)
        nlinarith only [he, h3, ep]
      have hexp : (F.card : ℝ) ≤ Real.exp (M + 3) := by
        rw [Real.exp_add]
        exact hcast.trans (by
          simpa only [mul_comm (Real.exp M)] using
            mul_le_mul_of_nonneg_right h7 (Real.exp_pos M).le)
      have hlogF := (Real.log_le_iff_le_exp hFc_pos).mpr hexp
      dsimp only [M] at hlogF; linarith only [hlogF]
  -- Sum over step length `t ∈ range (N / K + 1)`, step list `v`, end set `R`, and `E_x` family!
  have hex_steps : ∀ op ∈ S, ∃ (steps : List (CompStep N)) (R : Finset (Fin N)),
      ValidSteps op K Finset.univ steps R ∧ steps.length ≤ N / K := by
    intro op _
    obtain ⟨steps, R, hv, _, hlen⟩ := exists_validSteps op hK_pos Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hlen
    exact ⟨steps, R, hv, (Nat.le_div_iff_mul_le hK_pos).mpr (Nat.le.intro hlen)⟩
  let stepsOf : (Fin N → Fin N → Fin N) → List (CompStep N) := fun op =>
    if h : op ∈ S then (hex_steps op h).choose else []
  let ROf : (Fin N → Fin N → Fin N) → Finset (Fin N) := fun op =>
    if h : op ∈ S then (hex_steps op h).choose_spec.choose else ∅
  have hS_part : S.card ≤ ∑ t ∈ Finset.range (N / K + 1),
      (S.filter fun op => (stepsOf op).length = t).card := by
    refine (Finset.card_le_card (t := (Finset.range (N / K + 1)).biUnion
      fun t => S.filter fun op => (stepsOf op).length = t) ?_).trans Finset.card_biUnion_le
    intro op hop
    refine Finset.mem_biUnion.mpr ⟨(stepsOf op).length, Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨hop, rfl⟩⟩
    simp only [stepsOf, dif_pos hop]
    exact Nat.lt_succ_of_le (hex_steps op hop).choose_spec.choose_spec.2
  have hterm : ∀ t ∈ Finset.range (N / K + 1),
      (((S.filter fun op => (stepsOf op).length = t).card : ℕ) : ℝ) ≤
        ((N * 2 ^ N * N ^ (2 * N)) ^ t : ℝ) * (2 : ℝ) ^ N *
        ((N + 1 : ℝ) ^ (3 * K * N)) *
        Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
    intro t _
    set St := S.filter fun op => (stepsOf op).length = t
    let vecOf : (Fin N → Fin N → Fin N) → (Fin t → CompStep N) := fun op i =>
      if h : i.1 < (stepsOf op).length then (stepsOf op)[i.1]
      else (⟨0, hN1⟩, ∅, fun _ => ⟨0, hN1⟩, fun _ => ⟨0, hN1⟩)
    -- Condition on `(vecOf op, ROf op)` then on `E = fun x => leftHit op x R₀`!
    have hkey1 : (St.image fun op => (vecOf op, ROf op)).card ≤
        (N * 2 ^ N * N ^ (2 * N)) ^ t * 2 ^ N := by
      refine (Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right (2 ^ N) (card_compSteps_len_le N t)
    have hfib1 : ∀ op₀ ∈ St,
        (((St.filter fun op => (vecOf op, ROf op) = (vecOf op₀, ROf op₀)).card : ℕ) : ℝ) ≤
          ((N + 1 : ℝ) ^ (3 * K * N)) *
          Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
      intro op₀ hop₀
      set S₁ := St.filter fun op => (vecOf op, ROf op) = (vecOf op₀, ROf op₀)
      set s₀ := stepsOf op₀
      set R₀ := ROf op₀
      have hS₁_valid : ∀ op ∈ S₁, ValidSteps op K Finset.univ s₀ R₀ := by
        intro op hop
        rcases Finset.mem_filter.mp hop with ⟨hopSt, heq⟩
        rcases Finset.mem_filter.mp hopSt with ⟨hopS, hlen⟩
        have hlen₀ : (stepsOf op₀).length = t := (Finset.mem_filter.mp hop₀).2
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hv_eq, hR⟩
        have hs : stepsOf op = s₀ := List.ext_getElem (hlen.trans hlen₀.symm) fun i hi1 hi2 => by
          have hc := congr_fun hv_eq ⟨i, hlen ▸ hi1⟩
          dsimp only [vecOf] at hc
          have hi2' : i < (stepsOf op₀).length := hi2
          rw [dif_pos hi1, dif_pos hi2'] at hc; exact hc
        have hv := (hex_steps op hopS).choose_spec.choose_spec.1
        have hs' : (hex_steps op hopS).choose = s₀ := by
          dsimp only [stepsOf] at hs; rwa [dif_pos hopS] at hs
        have hR' : (hex_steps op hopS).choose_spec.choose = R₀ := by
          dsimp only [ROf] at hR; rwa [dif_pos hopS] at hR
        rwa [← hs', ← hR']
      have hsmall : ∀ op ∈ S₁, ∀ x : Fin N, (leftHit op x R₀).card ≤ 3 * K := by
        intro op hop x
        have h := hS₁_valid op hop
        have hterm_step : ∀ {Rinit : Finset (Fin N)} {st : List (CompStep N)},
            ValidSteps op K Rinit st R₀ → (leftHit op x R₀).card ≤ 3 * K := by
          intro Rinit st hv
          induction st generalizing Rinit with
          | nil => exact hv.1 ▸ (hv.2 x).le
          | cons hd tl ih =>
            rcases hd with ⟨g, Z, row, col⟩
            exact ih hv.2.2.2.2.2
        exact hterm_step h
      have hE_img : (S₁.image fun op => fun x : Fin N => leftHit op x R₀).card ≤
          (N + 1) ^ (3 * K * N) := card_leftHit_family_le S₁ R₀ K hsmall
      rw [Finset.card_eq_sum_card_image (fun op => fun x : Fin N => leftHit op x R₀) S₁,
        Nat.cast_sum]
      calc ∑ E ∈ S₁.image (fun op => fun x : Fin N => leftHit op x R₀),
            (((S₁.filter fun op => (fun x => leftHit op x R₀) = E).card : ℕ) : ℝ)
          ≤ ∑ _E ∈ S₁.image (fun op => fun x : Fin N => leftHit op x R₀),
            Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
              refine Finset.sum_le_sum fun E hE => ?_
              rcases Finset.mem_image.mp hE with ⟨op₁, hop₁, rfl⟩
              refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun op hop => ?_))
                (hfiber_real s₀ R₀ (fun x => leftHit op₁ x R₀) (hsmall op₁ hop₁))
              rcases Finset.mem_filter.mp hop with ⟨hop1, hEeq⟩
              exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hop1).1).1,
                  hS₁_valid op hop1, fun x => congr_fun hEeq x⟩
        _ = ((S₁.image fun op => fun x : Fin N => leftHit op x R₀).card : ℝ) *
            Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N + 1 : ℝ) ^ (3 * K * N)) *
            Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact_mod_cast hE_img
    rw [Finset.card_eq_sum_card_image (fun op => (vecOf op, ROf op)) St, Nat.cast_sum]
    calc ∑ k ∈ St.image (fun op => (vecOf op, ROf op)),
          (((St.filter fun op => (vecOf op, ROf op) = k).card : ℕ) : ℝ)
        ≤ ∑ _k ∈ St.image (fun op => (vecOf op, ROf op)),
          ((N + 1 : ℝ) ^ (3 * K * N)) *
          Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rcases Finset.mem_image.mp hk with ⟨op₀, hop₀, rfl⟩
            exact hfib1 op₀ hop₀
      _ = ((St.image fun op => (vecOf op, ROf op)).card : ℝ) *
          (((N + 1 : ℝ) ^ (3 * K * N)) *
          Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N * 2 ^ N * N ^ (2 * N)) ^ t : ℝ) * (2 : ℝ) ^ N) *
          (((N + 1 : ℝ) ^ (3 * K * N)) *
          Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hkey1
      _ = _ := by ring
  -- Combine over `t ≤ N / K` and conclude `S.card ≤ F0 N`!
  have ht_max : ((N / K : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
    have h1 : (K : ℝ) * ((N / K : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N K
    have h2 : ((N : ℝ) / (2 * L ^ 2)) * ((N / K : ℕ) : ℝ) ≤ (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg (α := ℝ) _)) h1
    rw [div_mul_eq_mul_div] at h2
    have h3 := (div_le_iff₀ (show (0 : ℝ) < 2 * L ^ 2 by positivity)).mp h2
    exact (mul_le_mul_iff_right₀ hNpos).mp (by
      linarith only [h3, show (N : ℝ) * (2 * L ^ 2) = 2 * L ^ 2 * (N : ℝ) by ring])
  have hoverhead : ((N / K + 1 : ℕ) : ℝ) *
      (((N : ℝ) * (2 : ℝ) ^ N * (N : ℝ) ^ (2 * N)) ^ (N / K) * (2 : ℝ) ^ N *
        ((N + 1 : ℝ) ^ (3 * K * N))) ≤ Real.exp (19 * (N : ℝ) ^ 2 / L) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hlogN1 : Real.log ((N : ℝ) + 1) ≤ L + 1 := by
      refine (Real.log_le_log (by positivity)
        (show (N : ℝ) + 1 ≤ 2 * (N : ℝ) by linarith only [hN1r])).trans ?_
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have hd : Real.log (N : ℝ) = L := rfl
      linarith only [hd, hlog2]
    have h1 : Real.log (((N / K : ℕ) : ℝ) + 1) ≤ L :=
      Real.log_le_log (by positivity) (by nlinarith only [ht_max, hL2_N, hL_num])
    have h2l : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * L :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog2, hL_num]) hNpos.le
    have h2 : ((N / K : ℕ) : ℝ) * (L + (N : ℝ) * Real.log 2 + 2 * (N : ℝ) * L) ≤
        8 * (N : ℝ) * L ^ 3 := by
      have hL1 : L ≤ (N : ℝ) * L := le_mul_of_one_le_left hLpos.le hN1r
      have hbase : L + (N : ℝ) * Real.log 2 + 2 * (N : ℝ) * L ≤ 4 * (N : ℝ) * L := by
        linarith only [hL1, h2l]
      exact (mul_le_mul ht_max hbase (by positivity) (by positivity)).trans (le_of_eq (by ring))
    have hL4N : L ^ 4 ≤ (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith only [hL_num])
        (show 0 ≤ L ^ 4 by positivity)
      linarith only [hm, hNL5, show L ^ 4 * L = L ^ 5 by ring]
    have h3 : 8 * (N : ℝ) * L ^ 3 ≤ 8 * (N : ℝ) ^ 2 / L := by
      rw [le_div_iff₀ hLpos]
      linarith only [mul_le_mul_of_nonneg_left hL4N hNpos.le,
        show 8 * (N : ℝ) * L ^ 3 * L = 8 * ((N : ℝ) * L ^ 4) by ring,
        show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    have h4 : 3 * (K : ℝ) * (N : ℝ) * Real.log ((N : ℝ) + 1) ≤ 6 * (N : ℝ) ^ 2 / L := by
      have hlp : L + 1 ≤ 2 * L := by linarith only [hL_num]
      calc 3 * (K : ℝ) * (N : ℝ) * Real.log ((N : ℝ) + 1)
          ≤ 3 * ((N : ℝ) / L ^ 2) * (N : ℝ) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hNpos.le)
              (hlogN1.trans hlp) (Real.log_nonneg (by linarith only [hN1r])) (by positivity)
        _ = 6 * (N : ℝ) ^ 2 / L := by field_simp; ring
    have h5 : L + (N : ℝ) * Real.log 2 ≤ (N : ℝ) ^ 2 / L := by
      rw [le_div_iff₀ hLpos]
      have hL1 : L ≤ (N : ℝ) * L := le_mul_of_one_le_left hLpos.le hN1r
      have hm := mul_le_mul_of_nonneg_left (show 2 * L ^ 2 ≤ (N : ℝ) by
        linarith only [hL2_N, sq_nonneg L]) hNpos.le
      linarith only [mul_le_mul_of_nonneg_right (add_le_add hL1 h2l) hLpos.le, hm,
        show ((N : ℝ) * L + (N : ℝ) * L) * L = (N : ℝ) * (2 * L ^ 2) by ring,
        show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    have hd : Real.log (N : ℝ) = L := rfl
    have hN2L : 0 ≤ (N : ℝ) ^ 2 / L := by positivity
    rw [mul_div_assoc] at h3 h4 ⊢
    linarith only [h1, h2, h3, h4, h5, hd, hN2L]
  have hbase_ge1 : (1 : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ N * (N : ℝ) ^ (2 * N) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN1) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by exact_mod_cast hN1))
  have hsum : (S.card : ℝ) ≤ ((N / K + 1 : ℕ) : ℝ) *
      (((N : ℝ) * (2 : ℝ) ^ N * (N : ℝ) ^ (2 * N)) ^ (N / K) * (2 : ℝ) ^ N *
        ((N + 1 : ℝ) ^ (3 * K * N))) *
      Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
    refine le_trans (Nat.cast_le.mpr hS_part) ?_
    rw [Nat.cast_sum]
    calc ∑ t ∈ Finset.range (N / K + 1),
          (((S.filter fun op => (stepsOf op).length = t).card : ℕ) : ℝ)
        ≤ ∑ _t ∈ Finset.range (N / K + 1),
          (((N : ℝ) * (2 : ℝ) ^ N * (N : ℝ) ^ (2 * N)) ^ (N / K) * (2 : ℝ) ^ N *
            ((N + 1 : ℝ) ^ (3 * K * N))) *
          Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by
            refine Finset.sum_le_sum fun t ht => (hterm t ht).trans ?_
            have htle : t ≤ N / K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            have hpow : ((N : ℝ) * (2 : ℝ) ^ N * (N : ℝ) ^ (2 * N)) ^ t ≤
                ((N : ℝ) * (2 : ℝ) ^ N * (N : ℝ) ^ (2 * N)) ^ (N / K) :=
              pow_le_pow_right₀ hbase_ge1 htle
            have hnn : 0 ≤ (2 : ℝ) ^ N * ((N + 1 : ℝ) ^ (3 * K * N)) *
                Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) := by positivity
            have := mul_le_mul_of_nonneg_right hpow hnn
            simpa only [mul_assoc] using this
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hF0_pos : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos (by omega))
  have h2NL_gap : 2 * (N : ℝ) * L ≤ (N : ℝ) ^ 2 / L := by
    rw [le_div_iff₀ hLpos]
    have hm := mul_le_mul_of_nonneg_left hL2_N hNpos.le
    linarith only [hm, mul_nonneg hNpos.le (sq_nonneg L),
      show 2 * (N : ℝ) * L * L = 2 * ((N : ℝ) * L ^ 2) by ring,
      show (N : ℝ) * (20 * L ^ 2) = 20 * ((N : ℝ) * L ^ 2) by ring,
      show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  calc (S.card : ℝ)
      ≤ Real.exp (19 * (N : ℝ) ^ 2 / L) *
          Real.exp (Real.log (F0 N : ℝ) - 20 * (N : ℝ) ^ 2 / L) :=
        hsum.trans (mul_le_mul_of_nonneg_right hoverhead (Real.exp_pos _).le)
    _ = Real.exp (-(N : ℝ) ^ 2 / L) * Real.exp (Real.log (F0 N : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-2 * (N : ℝ) * L) * (F0 N : ℝ) := by
        rw [Real.exp_log hF0_pos]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hF0_pos.le
        rw [neg_div]; linarith only [h2NL_gap]

end LargeM

/-! ### Section 4: Small-`m` labelled semigroups (`|A_max| ≥ (1 - ε) N`) and `L(N)` upper bound -/

section SmallM

/-- Fixed compression threshold `Mth = 2 ^ 150` (`log Mth > 103`, `800 * Mth < Dε = 10 ^ 50`). -/
@[irreducible] def Mth : ℕ := 2 ^ 150

lemma Mth_pos : 0 < Mth := by unfold Mth; positivity

lemma hundred_three_le_log_Mth : (103 : ℝ) ≤ Real.log (Mth : ℝ) := by
  have : (Mth : ℝ) = (2 : ℝ) ^ (150 : ℕ) := by unfold Mth; norm_num
  rw [this, Real.log_pow]
  have h2 : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  norm_num; linarith

lemma sixty_le_log_Mth : (60 : ℝ) ≤ Real.log (Mth : ℝ) := by
  linarith only [hundred_three_le_log_Mth]

lemma eight_hundred_mul_Mth_le_Dε : (800 : ℝ) * (Mth : ℝ) ≤ (Dε : ℝ) := by
  have h1 : (2 : ℝ) ^ (10 : ℕ) = 1024 := by norm_num
  have h2 : (Mth : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (15 : ℕ) := by unfold Mth; ring
  have h3 : (Dε : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by unfold Dε; norm_num
  rw [h2, h1, h3]; norm_num

lemma million_le_Dε : (1000000 : ℝ) ≤ (Dε : ℝ) := by
  have h1 : (2 : ℝ) ^ (10 : ℕ) = 1024 := by norm_num
  have h2 : (Mth : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (15 : ℕ) := by unfold Mth; ring
  have h3 : (10000 : ℝ) ≤ (Mth : ℝ) := by rw [h2, h1]; norm_num
  linarith [eight_hundred_mul_Mth_le_Dε]

lemma Dε_pos' : 0 < Dε := by unfold Dε; positivity

lemma thousand_le_Dε : (1000 : ℝ) ≤ (Dε : ℝ) := by linarith [million_le_Dε]

/-- Opposite (transposed) binary operation `flipOp op a b = op b a`. -/
def flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) : Fin N → Fin N → Fin N := fun a b => op b a

lemma flipOp_involutive {N : ℕ} (op : Fin N → Fin N → Fin N) : flipOp (flipOp op) = op := rfl

lemma flipOp_injective (N : ℕ) : Function.Injective (@flipOp N) :=
  Function.Involutive.injective flipOp_involutive

lemma assoc_flipOp {N : ℕ} {op : Fin N → Fin N → Fin N} (h : Assoc op) : Assoc (flipOp op) :=
  fun a b c => (h c b a).symm

lemma isMulIndep_flipOp {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)} :
    IsMulIndep (flipOp op) A ↔ IsMulIndep op A :=
  ⟨fun h x hx y hy => h y hy x hx, fun h x hx y hy => h y hy x hx⟩

lemma maxIndepCard_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) :
    maxIndepCard (flipOp op) = maxIndepCard op := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hc⟩ := exists_maxIndep (flipOp op)
    rw [← hc]; exact card_le_maxIndepCard (isMulIndep_flipOp.mp hA)
  · obtain ⟨A, hA, hc⟩ := exists_maxIndep op
    rw [← hc]; exact card_le_maxIndepCard (isMulIndep_flipOp.mpr hA)

/-! #### Canonical decomposition of `Aᶜ = B₀ ⊔ B₁` and the 14-term swap inequality -/

def coreB0 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (A ×ˢ A).image fun p => op p.1 p.2

def remB1 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  Aᶜ \ coreB0 op A

def setR1 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (remB1 op A).filter fun v => ∃ u ∈ remB1 op A, ∃ x ∈ A, op u x = v

def setC1 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  setR1 (flipOp op) A

def setWL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  A.filter fun y => ∃ u ∈ remB1 op A, ∃ x ∈ A, x ≠ y ∧ op u x = y

def setWR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  setWL (flipOp op) A

def setB1c {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  remB1 op A \ (setR1 op A ∪ setC1 op A)

def setR2p {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (setB1c op A).filter fun v =>
    ∃ u₁ ∈ setB1c op A, ∃ u₂ ∈ setB1c op A, u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v

def setW2 {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (A \ setWL op A).filter fun y => ∃ u₁ ∈ setB1c op A, ∃ u₂ ∈ setB1c op A, op u₁ u₂ = y

def setIdL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (setB1c op A).filter fun u => A.card / 3 ≤ (A.filter fun x => op u x = x).card

def setIdR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  setIdL (flipOp op) A

def setLowL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (setB1c op A \ setIdL op A).filter fun u =>
    A.card / 3 ≤ (A.filter fun x => op u x ∈ setR1 op A ∪ setWL op A).card

def setLowR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  setLowL (flipOp op) A

def setB1d {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  setB1c op A \ (setIdL op A ∪ setIdR op A ∪ setLowL op A ∪ setLowR op A)

def setSL {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (A \ setWL op A).filter fun x => ∃ u ∈ setB1d op A, op u x = x

def setSR {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  setSL (flipOp op) A

def setR2s {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (setB1d op A \ setR2p op A).filter fun v => ∃ u₂ ∈ setB1d op A, u₂ ≠ v ∧ op v u₂ = v

def setEl {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (setB1d op A \ (setR2p op A ∪ setR2s op A)).filter fun v => ∃ u₁ ∈ setB1d op A, op u₁ v = v

def gParam {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : ℕ :=
  (setR1 op A).card + (setC1 op A).card + (setR2p op A).card +
  (setWL op A).card + (setWR op A).card + (setW2 op A).card

lemma coreB0_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    coreB0 (flipOp op) A = coreB0 op A := by
  ext v; simp only [coreB0, flipOp, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨b, a, ⟨hb, ha⟩, h⟩,
    fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨b, a, ⟨hb, ha⟩, h⟩⟩

lemma remB1_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    remB1 (flipOp op) A = remB1 op A := by simp [remB1, coreB0_flipOp]

lemma setB1c_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    setB1c (flipOp op) A = setB1c op A := by
  simp [setB1c, setC1, flipOp_involutive, remB1_flipOp, Finset.union_comm]

lemma setR2p_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    setR2p (flipOp op) A = setR2p op A := by
  ext v; simp only [setR2p, setB1c_flipOp, Finset.mem_filter, flipOp]
  exact ⟨fun ⟨hv, u₁, h1, u₂, h2, n1, n2, he⟩ => ⟨hv, u₂, h2, u₁, h1, n2, n1, he⟩,
    fun ⟨hv, u₁, h1, u₂, h2, n1, n2, he⟩ => ⟨hv, u₂, h2, u₁, h1, n2, n1, he⟩⟩

lemma setB1d_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    setB1d (flipOp op) A = setB1d op A := by
  ext u
  simp only [setB1d, setB1c_flipOp, setIdR, setLowR, flipOp_involutive,
    Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma gParam_flipOp_le {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    gParam (flipOp op) A ≤ 2 * gParam op A := by
  have hw2 : setW2 (flipOp op) A ⊆ setWL op A ∪ setW2 op A := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyA, u₁, h1, u₂, h2, heq⟩
    rw [setB1c_flipOp] at h1 h2
    by_cases hL : y ∈ setWL op A
    · exact Finset.mem_union_left _ hL
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyA).1, hL⟩,
          u₂, h2, u₁, h1, heq⟩)
  have hc := (Finset.card_le_card hw2).trans (Finset.card_union_le _ _)
  simp only [gParam, setC1, setWR, flipOp_involutive, setR2p_flipOp] at hc ⊢
  omega

lemma coreB0_subset_compl {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (hA : IsMulIndep op A) : coreB0 op A ⊆ Aᶜ := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, hxy, rfl⟩
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  exact Finset.mem_compl.mpr (hA x hx y hy)

lemma card_partition_smallM {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (hA : IsMulIndep op A) :
    A.card + (coreB0 op A).card + (remB1 op A).card = N := by
  have hsub := coreB0_subset_compl hA
  have h1 : (remB1 op A).card + (coreB0 op A).card = Aᶜ.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have h2 : Aᶜ.card + A.card = N := by simp [Finset.card_compl_add_card]
  omega

lemma mem_b1_mul_A {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
    {u x : Fin N} (hu : u ∈ remB1 op A) (hx : x ∈ A) :
    op u x = x ∨ op u x ∈ coreB0 op A ∪ setR1 op A ∪ setWL op A := by
  by_cases heq : op u x = x
  · exact Or.inl heq
  · right
    by_cases hA : op u x ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, u, hu, x, hx, Ne.symm heq, rfl⟩)
    · by_cases hB0 : op u x ∈ coreB0 op A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB0)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hA, hB0⟩,
            u, hu, x, hx, rfl⟩))

lemma mem_b1c_mul_b1c {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
    {u₁ u₂ : Fin N} (h₁ : u₁ ∈ setB1c op A) (h₂ : u₂ ∈ setB1c op A) :
    op u₁ u₂ = u₁ ∨ op u₁ u₂ = u₂ ∨
      op u₁ u₂ ∈ coreB0 op A ∪ setR1 op A ∪ setC1 op A ∪ setR2p op A ∪
        setWL op A ∪ setW2 op A := by
  by_cases he1 : op u₁ u₂ = u₁
  · exact Or.inl he1
  by_cases he2 : op u₁ u₂ = u₂
  · exact Or.inr (Or.inl he2)
  refine Or.inr (Or.inr ?_)
  by_cases hA : op u₁ u₂ ∈ A
  · by_cases hWL : op u₁ u₂ ∈ setWL op A
    · simp only [Finset.mem_union]; tauto
    · have : op u₁ u₂ ∈ setW2 op A := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hA, hWL⟩, u₁, h₁, u₂, h₂, rfl⟩
      simp only [Finset.mem_union]; tauto
  · by_cases hB0 : op u₁ u₂ ∈ coreB0 op A
    · simp only [Finset.mem_union]; tauto
    · have hB1 : op u₁ u₂ ∈ remB1 op A := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hA, hB0⟩
      by_cases hRC : op u₁ u₂ ∈ setR1 op A ∪ setC1 op A
      · rcases Finset.mem_union.mp hRC with h | h <;> (simp only [Finset.mem_union]; tauto)
      · have hBc : op u₁ u₂ ∈ setB1c op A := Finset.mem_sdiff.mpr ⟨hB1, hRC⟩
        have : op u₁ u₂ ∈ setR2p op A := Finset.mem_filter.mpr
          ⟨hBc, u₁, h₁, u₂, h₂, Ne.symm he1, Ne.symm he2, rfl⟩
        simp only [Finset.mem_union]; tauto

/-- Every `u ∈ setB1d op A` sends more than `A.card / 3` elements of `A` into `coreB0 op A`. -/
lemma card_toB0_ge {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (_ha3 : 3 ≤ A.card) {u : Fin N} (hu : u ∈ setB1d op A) :
    A.card / 3 ≤ (A.filter fun x => op u x ∈ coreB0 op A).card := by
  rcases Finset.mem_sdiff.mp hu with ⟨huBc, hunot⟩
  simp only [Finset.mem_union, not_or] at hunot
  rcases hunot with ⟨⟨⟨hnId, _⟩, hnLow⟩, _⟩
  have hlt1 : (A.filter fun x => op u x = x).card < A.card / 3 := by
    by_contra hge; push Not at hge; exact hnId (Finset.mem_filter.mpr ⟨huBc, hge⟩)
  have hlt2 : (A.filter fun x => op u x ∈ setR1 op A ∪ setWL op A).card < A.card / 3 := by
    by_contra hge; push Not at hge
    exact hnLow (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huBc, hnId⟩, hge⟩)
  have hcov : A ⊆ (A.filter fun x => op u x = x) ∪
      (A.filter fun x => op u x ∈ setR1 op A ∪ setWL op A) ∪
      (A.filter fun x => op u x ∈ coreB0 op A) := by
    intro x hx
    rcases mem_b1_mul_A op A (Finset.sdiff_subset huBc) hx with heq | hmem
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, heq⟩))
    · simp only [Finset.mem_union] at hmem ⊢
      rcases hmem with (h0 | hr1) | hwl
      · right; exact Finset.mem_filter.mpr ⟨hx, h0⟩
      · left; right; exact Finset.mem_filter.mpr ⟨hx, Or.inl hr1⟩
      · left; right; exact Finset.mem_filter.mpr ⟨hx, Or.inr hwl⟩
  have hc := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- The 14-term maximum-independent-set swap inequality on `B₁ = Aᶜ \ B₀`. -/
lemma card_remB1_le_sum14 {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (hind : IsMulIndep op A) (hmax : A.card = maxIndepCard op) :
    (remB1 op A).card ≤
      (setR1 op A).card + (setC1 op A).card + (setIdL op A).card + (setIdR op A).card +
      (setLowL op A).card + (setLowR op A).card + (setR2p op A).card + (setR2s op A).card +
      (setEl op A).card + (setWL op A).card + (setWR op A).card + (setW2 op A).card +
      (setSL op A).card + (setSR op A).card := by
  let Adrop := setWL op A ∪ setWR op A ∪ setW2 op A ∪ setSL op A ∪ setSR op A
  let Akeep := A \ Adrop
  let Badd := setB1d op A \ (setR2p op A ∪ setR2s op A ∪ setEl op A)
  have hnew : IsMulIndep op (Akeep ∪ Badd) := by
    intro x hx y hy hxy
    have hxy_split := Finset.mem_union.mp hxy
    rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
    · have h0 : op x y ∈ coreB0 op A := Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hxA).1,
          (Finset.mem_sdiff.mp hyA).1⟩, rfl⟩
      rcases hxy_split with h1 | h2
      · exact hind _ (Finset.mem_sdiff.mp hxA).1 _ (Finset.mem_sdiff.mp hyA).1
          (Finset.mem_sdiff.mp h1).1
      · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (Finset.sdiff_subset
          (Finset.sdiff_subset h2)))).2 h0
    · have hx0 : x ∈ A := (Finset.mem_sdiff.mp hxA).1
      have hxnot : x ∉ Adrop := (Finset.mem_sdiff.mp hxA).2
      have hyBd : y ∈ setB1d op A := (Finset.mem_sdiff.mp hyB).1
      have hyB1 : y ∈ remB1 op A := Finset.sdiff_subset (Finset.sdiff_subset hyBd)
      rcases hxy_split with h1 | h2
      · rcases Finset.mem_sdiff.mp h1 with ⟨hzA, hznot⟩
        by_cases heq : op x y = x
        · have hxWR : x ∉ setWR op A :=
          fun h => hxnot (by simp only [Adrop, Finset.mem_union]; tauto)
          have hSR : x ∈ setSR op A := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hx0, hxWR⟩, y, (setB1d_flipOp op A).symm ▸ hyBd, heq⟩
          exact hxnot (by simp only [Adrop, Finset.mem_union]; tauto)
        · have hWR : op x y ∈ setWR op A := Finset.mem_filter.mpr
            ⟨hzA, y, (remB1_flipOp op A).symm ▸ hyB1, x, hx0, fun h => heq h.symm, rfl⟩
          exact hznot (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hWR))))
      · have hzBc : op x y ∈ setB1c op A := Finset.sdiff_subset (Finset.sdiff_subset h2)
        have hC1 : op x y ∈ setC1 op A :=
          Finset.mem_filter.mpr ⟨(remB1_flipOp op A).symm ▸ Finset.sdiff_subset hzBc,
            y, (remB1_flipOp op A).symm ▸ hyB1, x, hx0, rfl⟩
        exact (Finset.mem_sdiff.mp hzBc).2 (Finset.mem_union_right _ hC1)
    · have hy0 : y ∈ A := (Finset.mem_sdiff.mp hyA).1
      have hynot : y ∉ Adrop := (Finset.mem_sdiff.mp hyA).2
      have hxBd : x ∈ setB1d op A := (Finset.mem_sdiff.mp hxB).1
      have hxB1 : x ∈ remB1 op A := Finset.sdiff_subset (Finset.sdiff_subset hxBd)
      rcases hxy_split with h1 | h2
      · rcases Finset.mem_sdiff.mp h1 with ⟨hzA, hznot⟩
        by_cases heq : op x y = y
        · have hyWL : y ∉ setWL op A :=
          fun h => hynot (by simp only [Adrop, Finset.mem_union]; tauto)
          have hSL : y ∈ setSL op A := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hy0, hyWL⟩, x, hxBd, heq⟩
          exact hynot (by simp only [Adrop, Finset.mem_union]; tauto)
        · have hWL : op x y ∈ setWL op A :=
            Finset.mem_filter.mpr ⟨hzA, x, hxB1, y, hy0, fun h => heq h.symm, rfl⟩
          exact hznot (by simp only [Adrop, Finset.mem_union]; tauto)
      · have hzBc : op x y ∈ setB1c op A := Finset.sdiff_subset (Finset.sdiff_subset h2)
        have hR1 : op x y ∈ setR1 op A :=
          Finset.mem_filter.mpr ⟨Finset.sdiff_subset hzBc, x, hxB1, y, hy0, rfl⟩
        exact (Finset.mem_sdiff.mp hzBc).2 (Finset.mem_union_left _ hR1)
    · have hxBd : x ∈ setB1d op A := (Finset.mem_sdiff.mp hxB).1
      have hyBd : y ∈ setB1d op A := (Finset.mem_sdiff.mp hyB).1
      have hxBc : x ∈ setB1c op A := Finset.sdiff_subset hxBd
      have hyBc : y ∈ setB1c op A := Finset.sdiff_subset hyBd
      rcases hxy_split with h1 | h2
      · rcases Finset.mem_sdiff.mp h1 with ⟨hzA, hznot⟩
        by_cases hWL : op x y ∈ setWL op A
        · exact hznot (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hWL))))
        · have hW2 : op x y ∈ setW2 op A := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hzA, hWL⟩, x, hxBc, y, hyBc, rfl⟩
          exact hznot (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hW2)))
      · rcases Finset.mem_sdiff.mp h2 with ⟨hzBd, hznot⟩
        simp only [Finset.mem_union, not_or] at hznot
        rcases hznot with ⟨⟨hnP, hnS⟩, hnE⟩
        by_cases hyz : y = op x y
        · have hnr : op x y ∉ setR2p op A ∪ setR2s op A := fun hu =>
            (Finset.mem_union.mp hu).elim hnP hnS
          have hid : op x (op x y) = op x y := congr_arg (op x) hyz.symm
          exact hnE (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzBd, hnr⟩, x, hxBd, hid⟩)
        · by_cases hxz : x = op x y
          · exact hnS (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzBd, hnP⟩,
              y, hyBd, hyz, congr_arg (fun t => op t y) hxz.symm⟩)
          · exact hnP (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hzBd,
              x, hxBc, y, hyBc, hxz, hyz, rfl⟩)
  have hdisj : Disjoint Akeep Badd := Finset.disjoint_left.mpr fun z hzA hzB =>
    Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.sdiff_subset (Finset.sdiff_subset
      (Finset.sdiff_subset hzB)))).1 (Finset.sdiff_subset hzA)
  have hle : Akeep.card + Badd.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hmax]; exact card_le_maxIndepCard hnew
  have hsA := Finset.le_card_sdiff Adrop A
  have huA : Adrop.card ≤ (setWL op A).card + (setWR op A).card + (setW2 op A).card +
      (setSL op A).card + (setSR op A).card := by
    have h1 := Finset.card_union_le (setWL op A ∪ setWR op A ∪ setW2 op A ∪ setSL op A) (setSR op A)
    have h2 := Finset.card_union_le (setWL op A ∪ setWR op A ∪ setW2 op A) (setSL op A)
    have h3 := Finset.card_union_le (setWL op A ∪ setWR op A) (setW2 op A)
    have h4 := Finset.card_union_le (setWL op A) (setWR op A)
    dsimp only [Adrop]; omega
  have hs1 := Finset.le_card_sdiff (setR1 op A ∪ setC1 op A) (remB1 op A)
  have hu1 := Finset.card_union_le (setR1 op A) (setC1 op A)
  have hs2 := Finset.le_card_sdiff
    (setIdL op A ∪ setIdR op A ∪ setLowL op A ∪ setLowR op A) (setB1c op A)
  have hu2 : (setIdL op A ∪ setIdR op A ∪ setLowL op A ∪ setLowR op A).card ≤
      (setIdL op A).card + (setIdR op A).card + (setLowL op A).card + (setLowR op A).card := by
    have a1 := Finset.card_union_le (setIdL op A ∪ setIdR op A ∪ setLowL op A) (setLowR op A)
    have a2 := Finset.card_union_le (setIdL op A ∪ setIdR op A) (setLowL op A)
    have a3 := Finset.card_union_le (setIdL op A) (setIdR op A)
    omega
  have hs3 := Finset.le_card_sdiff (setR2p op A ∪ setR2s op A ∪ setEl op A) (setB1d op A)
  have hu3 : (setR2p op A ∪ setR2s op A ∪ setEl op A).card ≤
      (setR2p op A).card + (setR2s op A).card + (setEl op A).card := by
    have a1 := Finset.card_union_le (setR2p op A ∪ setR2s op A) (setEl op A)
    have a2 := Finset.card_union_le (setR2p op A) (setR2s op A)
    omega
  change (setB1c op A).card ≥ _ at hs1
  change (setB1d op A).card ≥ _ at hs2
  change Badd.card ≥ _ at hs3
  change Akeep.card ≥ _ at hsA
  omega

/-! #### Equivalence-class separator and Stage-2 `B₀` frame -/

/-- Greedy separating subset: if `f b|_A` takes `c ≥ 1` distinct values on `B`, some `S ⊆ A` of
cardinality `≤ c - 1` separates all distinct restrictions `f b|_A` (`b ∈ B`). -/
lemma exists_sep_subset {α β γ : Type*} [DecidableEq γ]
    (B : Finset β) (A : Finset α) (f : β → α → γ) (hB : B.Nonempty) :
    let c := (B.image fun b (x : {x // x ∈ A}) => f b x.1).card
    ∃ S ⊆ A, S.card ≤ c - 1 ∧ c ≤ (B.image fun b (x : {x // x ∈ S}) => f b x.1).card ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∀ x ∈ S, f b₁ x = f b₂ x) → ∀ x ∈ A, f b₁ x = f b₂ x := by
  classical
  intro c
  let cnt : Finset α → ℕ := fun S => (B.image fun b (x : {x // x ∈ S}) => f b x.1).card
  have hcnt_le : ∀ S ⊆ A, cnt S ≤ c := fun S hSA => by
    let proj : ({x // x ∈ A} → γ) → ({x // x ∈ S} → γ) := fun g x => g ⟨x.1, hSA x.2⟩
    have : B.image (fun b (x : {x // x ∈ S}) => f b x.1) =
        (B.image fun b (x : {x // x ∈ A}) => f b x.1).image proj := by
      rw [Finset.image_image]; rfl
    dsimp only [cnt]; rw [this]; exact Finset.card_image_le
  have hstep : ∀ (rem : ℕ) (S : Finset α), S ⊆ A → S.card + 1 ≤ cnt S → c - cnt S ≤ rem →
      ∃ T ⊆ A, T.card ≤ c - 1 ∧ c ≤ cnt T ∧
        ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∀ x ∈ T, f b₁ x = f b₂ x) → ∀ x ∈ A, f b₁ x = f b₂ x := by
    intro rem
    induction rem with
    | zero =>
      intro S hSA hSc hrem
      by_cases hsep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∀ x ∈ S, f b₁ x = f b₂ x) → ∀ x ∈ A, f b₁ x = f b₂ x
      · have := hcnt_le S hSA; exact ⟨S, hSA, by omega, by omega, hsep⟩
      · push Not at hsep
        rcases hsep with ⟨b₁, hb₁, b₂, hb₂, hag, x, hxA, hne⟩
        exfalso
        have hlt : cnt S < c := by
          let proj : ({u // u ∈ A} → γ) → ({u // u ∈ S} → γ) := fun g u => g ⟨u.1, hSA u.2⟩
          set IA := B.image fun b (u : {u // u ∈ A}) => f b u.1
          have himg : B.image (fun b (u : {u // u ∈ S}) => f b u.1) = IA.image proj := by
            rw [Finset.image_image]; rfl
          dsimp only [cnt]; rw [himg]
          refine Nat.lt_of_not_ge fun hge => ?_
          have hinj := Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le hge)
          have heq := hinj (Finset.mem_image_of_mem _ hb₁) (Finset.mem_image_of_mem _ hb₂)
            (funext fun u => hag u.1 u.2)
          exact hne (congr_fun heq ⟨x, hxA⟩)
        omega
    | succ rem ih =>
      intro S hSA hSc hrem
      by_cases hsep : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∀ x ∈ S, f b₁ x = f b₂ x) → ∀ x ∈ A, f b₁ x = f b₂ x
      · have hge : c ≤ cnt S := by
          set IS := B.image fun b (u : {u // u ∈ S}) => f b u.1
          have hpick : ∀ g ∈ IS, ∃ b ∈ B, (fun u : {u // u ∈ S} => f b u.1) = g :=
            fun g hg => Finset.mem_image.mp hg
          let lift : ({u // u ∈ S} → γ) → ({u // u ∈ A} → γ) := fun g u =>
            if hg : g ∈ IS then f (hpick g hg).choose u.1 else f hB.choose u.1
          have hsub : (B.image fun b (u : {u // u ∈ A}) => f b u.1) ⊆ IS.image lift := by
            intro h hh
            rcases Finset.mem_image.mp hh with ⟨b, hb, rfl⟩
            have hg : (fun u : {u // u ∈ S} => f b u.1) ∈ IS := Finset.mem_image_of_mem _ hb
            refine Finset.mem_image.mpr ⟨_, hg, funext fun u => ?_⟩
            simp only [lift, dif_pos hg]
            have hsp := (hpick _ hg).choose_spec
            exact hsep _ hsp.1 b hb (fun s hs => congr_fun hsp.2 ⟨s, hs⟩) u.1 u.2
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hle := hcnt_le S hSA
        exact ⟨S, hSA, by omega, hge, hsep⟩
      · push Not at hsep
        rcases hsep with ⟨b₁, hb₁, b₂, hb₂, hag, x, hxA, hne⟩
        have hxnot : x ∉ S := fun hxS => hne (hag x hxS)
        let S' := insert x S
        have hS'A : S' ⊆ A := Finset.insert_subset hxA hSA
        have hlt : cnt S < cnt S' := by
          let proj : ({u // u ∈ S'} → γ) → ({u // u ∈ S} → γ) := fun g u =>
            g ⟨u.1, Finset.mem_insert_of_mem u.2⟩
          set IS' := B.image fun b (u : {u // u ∈ S'}) => f b u.1
          have himg : B.image (fun b (u : {u // u ∈ S}) => f b u.1) = IS'.image proj := by
            rw [Finset.image_image]; rfl
          dsimp only [cnt]; rw [himg]
          refine Nat.lt_of_not_ge fun hge => ?_
          have hinj := Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le hge)
          have heq := hinj (Finset.mem_image_of_mem _ hb₁) (Finset.mem_image_of_mem _ hb₂)
            (funext fun u => hag u.1 u.2)
          exact hne (congr_fun heq ⟨x, Finset.mem_insert_self x S⟩)
        refine ih S' hS'A (by rw [Finset.card_insert_of_notMem hxnot]; omega) (by omega)
  have h0 : cnt ∅ = 1 := by
    rcases hB with ⟨b₀, hb₀⟩
    refine le_antisymm ?_ (Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hb₀⟩)
    have hsub : (B.image fun b (u : {u // u ∈ (∅ : Finset α)}) => f b u.1) ⊆
        {fun u => f b₀ u.1} := fun g hg => by
      rcases Finset.mem_image.mp hg with ⟨b, _, rfl⟩
      exact Finset.mem_singleton.mpr (funext fun u => absurd u.2 (Finset.notMem_empty _))
    exact (Finset.card_le_card hsub).trans (by simp)
  exact hstep c ∅ (Finset.empty_subset A) (by simp [h0]) (by omega)

/-- Maximum excess class count `d(op, A) = max(k, ℓ) ≤ m₁ - 1` on `B₀ = A * A`. -/
noncomputable def dParam {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) : ℕ :=
  let cL := ((coreB0 op A).image fun b (x : {x // x ∈ A}) => op x.1 b).card
  let cR := ((coreB0 op A).image fun b (x : {x // x ∈ A}) => op b x.1).card
  max cL cR - 1

lemma dParam_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    dParam (flipOp op) A = dParam op A := by
  simp only [dParam, coreB0_flipOp, flipOp, max_comm]

lemma dParam_lt_coreB0 {N : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (hA : A.Nonempty) : dParam op A < (coreB0 op A).card := by
  rcases hA with ⟨x₀, hx₀⟩
  have hB : 1 ≤ (coreB0 op A).card := Finset.card_pos.mpr
    ⟨op x₀ x₀, Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩, rfl⟩⟩
  have h1 : ((coreB0 op A).image fun b (x : {x // x ∈ A}) => op x.1 b).card ≤ (coreB0 op A).card :=
    Finset.card_image_le
  have h2 : ((coreB0 op A).image fun b (x : {x // x ∈ A}) => op b x.1).card ≤ (coreB0 op A).card :=
    Finset.card_image_le
  have hmax : max ((coreB0 op A).image fun b (x : {x // x ∈ A}) => op x.1 b).card
      ((coreB0 op A).image fun b (x : {x // x ∈ A}) => op b x.1).card ≤ (coreB0 op A).card :=
    max_le h1 h2
  dsimp [dParam]; omega

/-- Type of Stage-2 frames for a given excess parameter `d`. -/
abbrev ClassFrame (N d : ℕ) :=
  Finset (Fin N) × Finset (Fin N) ×
  (Fin (d + 1) → Fin N) × (Fin (d + 1) → Fin N) × (Fin (d + 1) → Fin N) ×
  (Fin (d + 1) → Fin N) × (Fin (d + 1) → Fin N) × (Fin (d + 1) → Fin N)

/-- Validity predicate for a Stage-2 `ClassFrame` on `(op, A, d)`. -/
def ValidFrame {N d : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
    (fr : ClassFrame N d) : Prop :=
  let (SL, SR, yL, zL, bL, yR, zR, bR) := fr
  let B₀ := coreB0 op A
  SL ⊆ A ∧ SL.card ≤ d ∧ SR ⊆ A ∧ SR.card ≤ d ∧
  (∀ i, yL i ∈ A ∧ zL i ∈ A ∧ bL i = op (yL i) (zL i) ∧ bL i ∈ B₀) ∧
  (∀ i, yR i ∈ A ∧ zR i ∈ A ∧ bR i = op (yR i) (zR i) ∧ bR i ∈ B₀) ∧
  (∀ b ∈ B₀, ∃ i, ∀ s ∈ SL, op s b = op s (bL i)) ∧
  (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, (∀ s ∈ SL, op s b₁ = op s b₂) → ∀ x ∈ A, op x b₁ = op x b₂) ∧
  (∀ b ∈ B₀, ∃ i, ∀ s ∈ SR, op b s = op (bR i) s) ∧
  (∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, (∀ s ∈ SR, op b₁ s = op b₂ s) → ∀ x ∈ A, op b₁ x = op b₂ x) ∧
  (d + 1 ≤ (B₀.image fun b (s : {s // s ∈ SL}) => op s.1 b).card ∨
   d + 1 ≤ (B₀.image fun b (s : {s // s ∈ SR}) => op b s.1).card)

lemma exists_validFrame {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N))
    (hA : A.Nonempty) : ∃ fr : ClassFrame N (dParam op A), ValidFrame op A fr := by
  classical
  set B₀ := coreB0 op A
  set d := dParam op A
  rcases hA with ⟨x₀, hx₀⟩
  have hB : B₀.Nonempty :=
    ⟨op x₀ x₀, Finset.mem_image.mpr ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hx₀, hx₀⟩, rfl⟩⟩
  set cL := (B₀.image fun b (x : {x // x ∈ A}) => op x.1 b).card
  set cR := (B₀.image fun b (x : {x // x ∈ A}) => op b x.1).card
  have hcL_pos : 1 ≤ cL := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hB.choose_spec⟩
  have hcR_pos : 1 ≤ cR := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hB.choose_spec⟩
  have hd_eq : d + 1 = max cL cR := by change max cL cR - 1 + 1 = max cL cR; omega
  obtain ⟨SL, hSLA, hSLc, hSLimg, hSLsep⟩ := exists_sep_subset B₀ A (fun b x => op x b) hB
  obtain ⟨SR, hSRA, hSRc, hSRimg, hSRsep⟩ := exists_sep_subset B₀ A (fun b x => op b x) hB
  -- Build witness vectors `(yL, zL, bL)` covering all `cL ≤ d + 1` left classes!
  have hmk : ∀ (f : Fin N → Fin N → Fin N) (S : Finset (Fin N)),
      (B₀.image fun b (s : {s // s ∈ S}) => f b s.1).card ≤ d + 1 →
      ∃ y z bv : Fin (d + 1) → Fin N,
        (∀ i, y i ∈ A ∧ z i ∈ A ∧ bv i = op (y i) (z i) ∧ bv i ∈ B₀) ∧
        (∀ b ∈ B₀, ∃ i, ∀ s ∈ S, f b s = f (bv i) s) := by
    intro f S hle
    set IS := B₀.image fun b (s : {s // s ∈ S}) => f b s.1
    let il := IS.toList
    have hlen : il.length ≤ d + 1 := by simpa [il] using hle
    have hrep : ∀ g ∈ IS, ∃ p : Fin N × Fin N, p.1 ∈ A ∧ p.2 ∈ A ∧
        (fun s : {s // s ∈ S} => f (op p.1 p.2) s.1) = g := fun g hg => by
      rcases Finset.mem_image.mp hg with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      exact ⟨(u, v), hu, hv, rfl⟩
    let pOf : Fin (d + 1) → Fin N × Fin N := fun i =>
      if hi : i.1 < il.length then
        (hrep il[i.1] (Finset.mem_toList.mp (List.getElem_mem hi))).choose
      else (x₀, x₀)
    refine ⟨fun i => (pOf i).1, fun i => (pOf i).2, fun i => op (pOf i).1 (pOf i).2,
      fun i => ?_, fun b hb => ?_⟩
    · have h12 : (pOf i).1 ∈ A ∧ (pOf i).2 ∈ A := by
        dsimp [pOf]; split_ifs with hi
        · have hs := (hrep il[i.1] (Finset.mem_toList.mp (List.getElem_mem hi))).choose_spec
          exact ⟨hs.1, hs.2.1⟩
        · exact ⟨hx₀, hx₀⟩
      exact ⟨h12.1, h12.2, rfl,
        Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr ⟨h12.1, h12.2⟩, rfl⟩⟩
    · have hg : (fun s : {s // s ∈ S} => f b s.1) ∈ il :=
        Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hb)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hg
      refine ⟨⟨idx, by omega⟩, fun s hs => ?_⟩
      dsimp [pOf]; rw [dif_pos hidx]
      have hsp := (hrep il[idx] (Finset.mem_toList.mp (List.getElem_mem hidx))).choose_spec
      exact (congr_fun (hsp.2.2.trans hget) ⟨s, hs⟩).symm
  have hSL_le : (B₀.image fun b (s : {s // s ∈ SL}) => op s.1 b).card ≤ cL := by
    let proj : ({x // x ∈ A} → Fin N) → ({s // s ∈ SL} → Fin N) := fun g s => g ⟨s.1, hSLA s.2⟩
    have : (B₀.image fun b (s : {s // s ∈ SL}) => op s.1 b) =
        (B₀.image fun b (x : {x // x ∈ A}) => op x.1 b).image proj := by
      rw [Finset.image_image]; rfl
    rw [this]; exact Finset.card_image_le
  have hSR_le : (B₀.image fun b (s : {s // s ∈ SR}) => op b s.1).card ≤ cR := by
    let proj : ({x // x ∈ A} → Fin N) → ({s // s ∈ SR} → Fin N) := fun g s => g ⟨s.1, hSRA s.2⟩
    have : (B₀.image fun b (s : {s // s ∈ SR}) => op b s.1) =
        (B₀.image fun b (x : {x // x ∈ A}) => op b x.1).image proj := by
      rw [Finset.image_image]; rfl
    rw [this]; exact Finset.card_image_le
  have hcL_le : cL ≤ d + 1 := by rw [hd_eq]; exact le_max_left cL cR
  have hcR_le : cR ≤ d + 1 := by rw [hd_eq]; exact le_max_right cL cR
  obtain ⟨yL, zL, bL, hbL, hcovL⟩ := hmk (fun b x => op x b) SL (by omega)
  obtain ⟨yR, zR, bR, hbR, hcovR⟩ := hmk (fun b x => op b x) SR (by omega)
  refine ⟨(SL, SR, yL, zL, bL, yR, zR, bR), hSLA, by omega, hSRA, by omega,
    hbL, hbR, hcovL, hSLsep, hcovR, hSRsep, ?_⟩
  have hleL : cL ≤ (B₀.image fun b (s : {s // s ∈ SL}) => op s.1 b).card := hSLimg
  have hleR : cR ≤ (B₀.image fun b (s : {s // s ∈ SR}) => op b s.1).card := hSRimg
  change d + 1 ≤ (B₀.image fun b (s : {s // s ∈ SL}) => op s.1 b).card ∨
    d + 1 ≤ (B₀.image fun b (s : {s // s ∈ SR}) => op b s.1).card
  rcases le_total cR cL with h | h
  · left; have : max cL cR = cL := max_eq_left h; omega
  · right; have : max cL cR = cR := max_eq_right h; omega

def frameBdrR {N d : ℕ} (fr : ClassFrame N d) : Finset (Fin N) :=
  fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.2.1

def frameBdrC {N d : ℕ} (fr : ClassFrame N d) : Finset (Fin N) :=
  Finset.univ.image fr.2.2.1 ∪ fr.2.1

def frameBdr {N d : ℕ} (A : Finset (Fin N)) (fr : ClassFrame N d) : Finset (Fin N × Fin N) :=
  (frameBdrR fr ×ˢ A) ∪ (A ×ˢ frameBdrC fr)

def frameSide {N d : ℕ} (B₀ : Finset (Fin N)) (fr : ClassFrame N d) : Finset (Fin N × Fin N) :=
  ((fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.1) ×ˢ B₀) ∪
  (B₀ ×ˢ (Finset.univ.image fr.2.2.2.1 ∪ fr.2.1))

lemma card_frameBdrR_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    {fr : ClassFrame N d} (h : ValidFrame op A fr) : (frameBdrR fr).card ≤ 2 * d + 1 := by
  have h1 := Finset.card_union_le fr.1 (Finset.univ.image fr.2.2.2.2.2.2.1)
  have h2 : (Finset.univ.image fr.2.2.2.2.2.2.1).card ≤ d + 1 :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h3 := h.2.1; dsimp [frameBdrR]; omega

lemma card_frameBdrC_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    {fr : ClassFrame N d} (h : ValidFrame op A fr) : (frameBdrC fr).card ≤ 2 * d + 1 := by
  have h1 := Finset.card_union_le (Finset.univ.image fr.2.2.1) fr.2.1
  have h2 : (Finset.univ.image fr.2.2.1).card ≤ d + 1 :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h3 : fr.2.1.card ≤ d := h.2.2.2.1; dsimp [frameBdrC]; omega

lemma card_frameSide_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    {fr : ClassFrame N d} (h : ValidFrame op A fr) :
    (frameSide (coreB0 op A) fr).card ≤ 2 * (coreB0 op A).card * (2 * d + 1) := by
  set B₀ := coreB0 op A
  have hu := Finset.card_union_le
    ((fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.1) ×ˢ B₀)
    (B₀ ×ˢ (Finset.univ.image fr.2.2.2.1 ∪ fr.2.1))
  rw [Finset.card_product, Finset.card_product] at hu
  have h1 : (fr.1 ∪ Finset.univ.image fr.2.2.2.2.2.1).card ≤ 2 * d + 1 := by
    have := Finset.card_union_le fr.1 (Finset.univ.image fr.2.2.2.2.2.1)
    have : (Finset.univ.image fr.2.2.2.2.2.1).card ≤ d + 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have := h.2.1; omega
  have h2 : (Finset.univ.image fr.2.2.2.1 ∪ fr.2.1).card ≤ 2 * d + 1 := by
    have := Finset.card_union_le (Finset.univ.image fr.2.2.2.1) fr.2.1
    have : (Finset.univ.image fr.2.2.2.1).card ≤ d + 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have : fr.2.1.card ≤ d := h.2.2.2.1; omega
  have hm1 := Nat.mul_le_mul_right B₀.card h1
  have hm2 := Nat.mul_le_mul_left B₀.card h2
  dsimp only [frameSide]; linarith

/-- Stage-2 recovery of `A × B₀`, `B₀ × A`, and the `(m₁ - d)`-bounded `B₀`-cell for `A × A`. -/
lemma ab0_eq_and_cell {N d : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {A B₀ : Finset (Fin N)}
    {fr : ClassFrame N d}
    (ha₁ : Assoc op₁) (ha₂ : Assoc op₂)
    (hB₁ : coreB0 op₁ A = B₀) (hB₂ : coreB0 op₂ A = B₀)
    (hfr₁ : ValidFrame op₁ A fr) (hfr₂ : ValidFrame op₂ A fr)
    (hside : ∀ p ∈ frameSide B₀ fr, op₁ p.1 p.2 = op₂ p.1 p.2)
    (hbdr : ∀ p ∈ frameBdr A fr, op₁ p.1 p.2 = op₂ p.1 p.2) :
    (∀ x ∈ A, ∀ b ∈ B₀, op₁ x b = op₂ x b) ∧
    (∀ b ∈ B₀, ∀ x ∈ A, op₁ b x = op₂ b x) ∧
    (∀ y ∈ A, ∀ z ∈ A, op₁ y z ∈ B₀.filter fun b =>
      (∀ s ∈ fr.1, op₂ s b = op₂ (op₂ s y) z) ∧
      (∀ s ∈ fr.2.1, op₂ b s = op₂ y (op₂ z s))) ∧
    (∀ y ∈ A, ∀ z ∈ A, (B₀.filter fun b =>
      (∀ s ∈ fr.1, op₂ s b = op₂ (op₂ s y) z) ∧
      (∀ s ∈ fr.2.1, op₂ b s = op₂ y (op₂ z s))).card ≤ B₀.card - d) := by
  rcases fr with ⟨SL, SR, yL, zL, bL, yR, zR, bR⟩
  rcases hfr₁ with ⟨hSLA, _, hSRA, _, hbL₁, hbR₁, hcovL₁, hsepL₁, hcovR₁, hsepR₁, _⟩
  rcases hfr₂ with ⟨_, _, _, _, hbL₂, hbR₂, _, hsepL₂, _, hsepR₂, hcard₂⟩
  have hAB : ∀ x ∈ A, ∀ b ∈ B₀, op₁ x b = op₂ x b := by
    intro x hx b hb
    obtain ⟨i, hi⟩ := hcovL₁ b (hB₁.symm ▸ hb)
    have hbi : bL i ∈ B₀ := hB₁ ▸ (hbL₁ i).2.2.2
    have hi₂ : ∀ s ∈ SL, op₂ s b = op₂ s (bL i) := fun s hs => by
      have h1 := hside (s, b) (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_union_left _ hs, hb⟩))
      have h2 := hside (s, bL i) (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_union_left _ hs, hbi⟩))
      rw [← h1, ← h2, hi s hs]
    have hxy : op₁ x (yL i) = op₂ x (yL i) := hbdr (x, yL i) (Finset.mem_union_right _
      (Finset.mem_product.mpr ⟨hx, Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i))⟩))
    have hxyB : op₂ x (yL i) ∈ B₀ := hB₂ ▸ Finset.mem_image.mpr
      ⟨(x, yL i), Finset.mem_product.mpr ⟨hx, (hbL₁ i).1⟩, rfl⟩
    calc op₁ x b = op₁ x (bL i) := hsepL₁ b (hB₁.symm ▸ hb) (bL i) (hbL₁ i).2.2.2 hi x hx
      _ = op₁ (op₁ x (yL i)) (zL i) := by rw [(hbL₁ i).2.2.1, ← ha₁]
      _ = op₁ (op₂ x (yL i)) (zL i) := by rw [hxy]
      _ = op₂ (op₂ x (yL i)) (zL i) := hside (op₂ x (yL i), zL i) (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨hxyB, Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
      _ = op₂ x (bL i) := by rw [ha₂, ← (hbL₂ i).2.2.1]
      _ = op₂ x b := (hsepL₂ b (hB₂.symm ▸ hb) (bL i) (hbL₂ i).2.2.2 hi₂ x hx).symm
  have hBA : ∀ b ∈ B₀, ∀ x ∈ A, op₁ b x = op₂ b x := by
    intro b hb x hx
    obtain ⟨i, hi⟩ := hcovR₁ b (hB₁.symm ▸ hb)
    have hbi : bR i ∈ B₀ := hB₁ ▸ (hbR₁ i).2.2.2
    have hi₂ : ∀ s ∈ SR, op₂ b s = op₂ (bR i) s := fun s hs => by
      have h1 := hside (b, s) (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨hb, Finset.mem_union_right _ hs⟩))
      have h2 := hside (bR i, s) (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨hbi, Finset.mem_union_right _ hs⟩))
      rw [← h1, ← h2, hi s hs]
    have hzx : op₁ (zR i) x = op₂ (zR i) x := hbdr (zR i, x) (Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hx⟩))
    have hzxB : op₂ (zR i) x ∈ B₀ := hB₂ ▸ Finset.mem_image.mpr
      ⟨(zR i, x), Finset.mem_product.mpr ⟨(hbR₁ i).2.1, hx⟩, rfl⟩
    calc op₁ b x = op₁ (bR i) x := hsepR₁ b (hB₁.symm ▸ hb) (bR i) (hbR₁ i).2.2.2 hi x hx
      _ = op₁ (yR i) (op₁ (zR i) x) := by rw [(hbR₁ i).2.2.1, ha₁]
      _ = op₁ (yR i) (op₂ (zR i) x) := by rw [hzx]
      _ = op₂ (yR i) (op₂ (zR i) x) := hside (yR i, op₂ (zR i) x) (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hzxB⟩))
      _ = op₂ (bR i) x := by rw [← ha₂, ← (hbR₂ i).2.2.1]
      _ = op₂ b x := (hsepR₂ b (hB₂.symm ▸ hb) (bR i) (hbR₂ i).2.2.2 hi₂ x hx).symm
  refine ⟨hAB, hBA, fun y hy z hz => ?_, fun y _ z _ => ?_⟩
  · have hyzB : op₁ y z ∈ B₀ := hB₁ ▸ Finset.mem_image.mpr
      ⟨(y, z), Finset.mem_product.mpr ⟨hy, hz⟩, rfl⟩
    refine Finset.mem_filter.mpr ⟨hyzB, fun s hs => ?_, fun s hs => ?_⟩
    · have hsy : op₁ s y = op₂ s y := hbdr (s, y) (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_union_left _ hs, hy⟩))
      have hsyB : op₂ s y ∈ B₀ := hB₂ ▸ Finset.mem_image.mpr
        ⟨(s, y), Finset.mem_product.mpr ⟨hSLA hs, hy⟩, rfl⟩
      rw [← hAB s (hSLA hs) (op₁ y z) hyzB, ← ha₁, hsy, hBA _ hsyB z hz]
    · have hzs : op₁ z s = op₂ z s := hbdr (z, s) (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨hz, Finset.mem_union_right _ hs⟩))
      have hzsB : op₂ z s ∈ B₀ := hB₂ ▸ Finset.mem_image.mpr
        ⟨(z, s), Finset.mem_product.mpr ⟨hz, hSRA hs⟩, rfl⟩
      rw [← hBA (op₁ y z) hyzB s (hSRA hs), ha₁, hzs, hAB y hy _ hzsB]
  · rw [hB₂] at hcard₂
    rcases hcard₂ with hcL | hcR
    · refine (Finset.card_le_card (t := B₀.filter fun b =>
          (fun s : {s // s ∈ SL} => op₂ s.1 b) = fun s => op₂ (op₂ s.1 y) z) fun b hb => ?_).trans
        (card_fiber_le_of_card_image B₀ _ d hcL _)
      rcases Finset.mem_filter.mp hb with ⟨hbB, h1, _⟩
      exact Finset.mem_filter.mpr ⟨hbB, funext fun s => h1 s.1 s.2⟩
    · refine (Finset.card_le_card (t := B₀.filter fun b =>
          (fun s : {s // s ∈ SR} => op₂ b s.1) = fun s => op₂ y (op₂ z s.1)) fun b hb => ?_).trans
        (card_fiber_le_of_card_image B₀ _ d hcR _)
      rcases Finset.mem_filter.mp hb with ⟨hbB, _, h2⟩
      exact Finset.mem_filter.mpr ⟨hbB, funext fun s => h2 s.1 s.2⟩

/-- Full table uniqueness from `B₁×B₀`, `B₀×B₁`, `B₁×B₁`, `(B₁\R₁)×A`, `A×(B₁\C₁)`, `A×B₀`, `B₀×A`,
`A×A`, and shared `(R₁, C₁)` witnesses. -/
lemma op_eq_of_smallM_blocks {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N}
    {A B₀ R₁ C₁ : Finset (Fin N)}
    (ha₁ : Assoc op₁) (ha₂ : Assoc op₂)
    (hB₁ : coreB0 op₁ A = B₀) (hB₂ : coreB0 op₂ A = B₀)
    (hB1B0 : ∀ u ∈ Aᶜ \ B₀, ∀ b ∈ B₀, op₁ u b = op₂ u b)
    (hB0B1 : ∀ b ∈ B₀, ∀ u ∈ Aᶜ \ B₀, op₁ b u = op₂ b u)
    (hB1B1 : ∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, op₁ u v = op₂ u v)
    (hB1A : ∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ x ∈ A, op₁ u x = op₂ u x)
    (hAB1 : ∀ x ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, op₁ x u = op₂ x u)
    (hwR1 : ∀ v ∈ R₁, ∃ u ∈ Aᶜ \ B₀, ∃ x ∈ A, op₁ u x = v ∧ op₂ u x = v)
    (hwC1 : ∀ v ∈ C₁, ∃ u ∈ Aᶜ \ B₀, ∃ x ∈ A, op₁ x u = v ∧ op₂ x u = v)
    (hAB0 : ∀ x ∈ A, ∀ b ∈ B₀, op₁ x b = op₂ x b)
    (hBA0 : ∀ b ∈ B₀, ∀ x ∈ A, op₁ b x = op₂ b x)
    (hAA : ∀ x ∈ A, ∀ y ∈ A, op₁ x y = op₂ x y) : op₁ = op₂ := by
  have hB1A_all : ∀ u ∈ Aᶜ \ B₀, ∀ z ∈ A, op₁ u z = op₂ u z := fun u hu z hz => by
    by_cases hR : u ∈ R₁
    · obtain ⟨w, hw, x, hx, h1, h2⟩ := hwR1 u hR
      have hxz : op₁ x z = op₂ x z := hAA x hx z hz
      have hxzB : op₂ x z ∈ B₀ := hB₂ ▸ Finset.mem_image.mpr
        ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩, rfl⟩
      calc op₁ u z = op₁ (op₁ w x) z := by rw [h1]
        _ = op₁ w (op₁ x z) := ha₁ w x z
        _ = op₂ w (op₂ x z) := by rw [hxz, hB1B0 w hw _ hxzB]
        _ = op₂ u z := by rw [← ha₂, h2]
    · exact hB1A u (Finset.mem_sdiff.mpr ⟨hu, hR⟩) z hz
  have hAB1_all : ∀ z ∈ A, ∀ u ∈ Aᶜ \ B₀, op₁ z u = op₂ z u := fun z hz u hu => by
    by_cases hC : u ∈ C₁
    · obtain ⟨w, hw, x, hx, h1, h2⟩ := hwC1 u hC
      have hzx : op₁ z x = op₂ z x := hAA z hz x hx
      have hzxB : op₂ z x ∈ B₀ := hB₂ ▸ Finset.mem_image.mpr
        ⟨(z, x), Finset.mem_product.mpr ⟨hz, hx⟩, rfl⟩
      calc op₁ z u = op₁ z (op₁ x w) := by rw [h1]
        _ = op₁ (op₁ z x) w := (ha₁ z x w).symm
        _ = op₂ (op₂ z x) w := by rw [hzx, hB0B1 _ hzxB w hw]
        _ = op₂ z u := by rw [ha₂, h2]
    · exact hAB1 z hz u (Finset.mem_sdiff.mpr ⟨hu, hC⟩)
  have hB0B0 : ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, op₁ b₁ b₂ = op₂ b₁ b₂ := fun b₁ hb₁ b₂ hb₂ => by
    rcases Finset.mem_image.mp (hB₁.symm ▸ hb₁) with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hxy_eq : op₁ x y = op₂ x y := hAA x hx y hy
    have hyb : op₁ y b₂ = op₂ y b₂ := hAB0 y hy b₂ hb₂
    have hA_all : ∀ w : Fin N, op₁ x w = op₂ x w := fun w => by
      by_cases hwA : w ∈ A
      · exact hAA x hx w hwA
      · by_cases hwB : w ∈ B₀
        · exact hAB0 x hx w hwB
        · exact hAB1_all x hx w (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwA, hwB⟩)
    calc op₁ (op₁ x y) b₂ = op₁ x (op₁ y b₂) := ha₁ x y b₂
      _ = op₂ x (op₂ y b₂) := by rw [hyb, hA_all]
      _ = op₂ (op₁ x y) b₂ := by rw [← ha₂, ← hxy_eq]
  funext u v
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exact hAA u huA v hvA
  · by_cases hvB : v ∈ B₀
    · exact hAB0 u huA v hvB
    · exact hAB1_all u huA v (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvA, hvB⟩)
  · by_cases huB : u ∈ B₀
    · exact hBA0 u huB v hvA
    · exact hB1A_all u (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huA, huB⟩) v hvA
  · by_cases huB : u ∈ B₀ <;> by_cases hvB : v ∈ B₀
    · exact hB0B0 u huB v hvB
    · exact hB0B1 u huB v (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvA, hvB⟩)
    · exact hB1B0 u (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huA, huB⟩) v hvB
    · exact hB1B1 u (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huA, huB⟩)
        v (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvA, hvB⟩)

/-! #### Shared Stage-0 + Stage-2 conditioning and the 7 fiber bounds `(F0)–(F6)` -/

/-- Encodings stripping self-loops on `(B₁ \ R₁) × A`, `A × (B₁ \ C₁)`, and `B₁c × B₁c`. -/
def encL {N : ℕ} (op : Fin N → Fin N → Fin N) (p : Fin N × Fin N) : Option (Fin N) :=
  if op p.1 p.2 = p.2 then none else some (op p.1 p.2)

def encR {N : ℕ} (op : Fin N → Fin N → Fin N) (p : Fin N × Fin N) : Option (Fin N) :=
  if op p.1 p.2 = p.1 then none else some (op p.1 p.2)

def encB {N : ℕ} (op : Fin N → Fin N → Fin N) (p : Fin N × Fin N) : Fin N ⊕ Bool :=
  if op p.1 p.2 = p.1 then Sum.inr true
  else if op p.1 p.2 = p.2 then Sum.inr false
  else Sum.inl (op p.1 p.2)

lemma eq_of_encL {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {p : Fin N × Fin N}
    (h : encL op₁ p = encL op₂ p) : op₁ p.1 p.2 = op₂ p.1 p.2 := by
  dsimp only [encL] at h
  by_cases h1 : op₁ p.1 p.2 = p.2 <;> by_cases h2 : op₂ p.1 p.2 = p.2 <;>
    simp only [h1, h2, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
  · exact h1.trans h2.symm
  · exact h

lemma eq_of_encR {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {p : Fin N × Fin N}
    (h : encR op₁ p = encR op₂ p) : op₁ p.1 p.2 = op₂ p.1 p.2 := by
  dsimp only [encR] at h
  by_cases h1 : op₁ p.1 p.2 = p.1 <;> by_cases h2 : op₂ p.1 p.2 = p.1 <;>
    simp only [h1, h2, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
  · exact h1.trans h2.symm
  · exact h

lemma eq_of_encB {N : ℕ} {op₁ op₂ : Fin N → Fin N → Fin N} {p : Fin N × Fin N}
    (h : encB op₁ p = encB op₂ p) : op₁ p.1 p.2 = op₂ p.1 p.2 := by
  dsimp [encB] at h
  split_ifs at h with h1 h2 h3 h4 h2 h3 <;> try (cases h; done)
  · exact h1.trans h2.symm
  · exact h4.trans h3.symm
  · exact Sum.inl.inj h

/-- Parameter tuple `(m₁, q, r₁, c₁, r₂p, wL, wR, w₂, d)` for a small-`m` semigroup `(op, A)`. -/
structure SmallParams where
  m₁ : ℕ
  q : ℕ
  r₁ : ℕ
  c₁ : ℕ
  r₂p : ℕ
  wL : ℕ
  wR : ℕ
  w₂ : ℕ
  d : ℕ
  deriving DecidableEq

def SmallParams.g (P : SmallParams) : ℕ := P.r₁ + P.c₁ + P.r₂p + P.wL + P.wR + P.w₂

noncomputable def paramsOf {N : ℕ} (op : Fin N → Fin N → Fin N) (A : Finset (Fin N)) :
    SmallParams :=
  ⟨(coreB0 op A).card, (remB1 op A).card, (setR1 op A).card, (setC1 op A).card,
   (setR2p op A).card, (setWL op A).card, (setWR op A).card, (setW2 op A).card, dParam op A⟩

/-- A common-stage fiber: all operations in `F` are associative with independent `A` (of size `a`)
and share `(A, B₀, R₁, C₁, R₂p, WL, WR, W₂)`, `ClassFrame fr`, `(R₁, C₁)` witnesses, and agree on
`B₁×B₀`, `B₀×B₁`, `B₁×B₁`, `A×(B₁\C₁)`, and `frameSide B₀ fr`. -/
structure IsCommonFiber {N : ℕ} (P : SmallParams) (F : Finset (Fin N → Fin N → Fin N))
    (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d) : Prop where
  cards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
    R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧
    A.card = N - P.m₁ - P.q
  subs : R₁ ⊆ Aᶜ \ B₀ ∧ C₁ ⊆ Aᶜ \ B₀ ∧ R₂p ⊆ (Aᶜ \ B₀) \ (R₁ ∪ C₁) ∧
    WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL
  mem : ∀ op ∈ F, Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧
    setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧
    setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr
  agree : ∀ a ∈ F, ∀ b ∈ F,
    (∀ u ∈ Aᶜ \ B₀, ∀ v ∈ B₀, a u v = b u v) ∧
    (∀ v ∈ B₀, ∀ u ∈ Aᶜ \ B₀, a v u = b v u) ∧
    (∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, a u v = b u v) ∧
    (∀ x ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, a x u = b x u) ∧
    (∀ p ∈ frameSide B₀ fr, a p.1 p.2 = b p.1 p.2)
  uniq : ∀ a ∈ F, ∀ b ∈ F,
    (∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ x ∈ A, a u x = b u x) →
    (∀ p ∈ frameBdr A fr, a p.1 p.2 = b p.1 p.2) →
    (∀ x ∈ A, ∀ y ∈ A, a x y = b x y) → a = b

/-- Common Stage-0 + Stage-2 reduction: multiplies any universal bound `M` on `IsCommonFiber P F`
by the Stage-0 + Stage-2 factor `commonMul N P`. -/
def commonMul (N : ℕ) (P : SmallParams) : ℕ :=
  let a := N - P.m₁ - P.q
  2 ^ (10 * N) *
  N ^ (2 * (P.r₁ + P.c₁) + 6 * (P.d + 1) + 2 * P.q * P.m₁ +
       2 * P.q * (P.r₁ + P.c₁) + 2 * P.m₁ * (2 * P.d + 1)) *
  (P.m₁ + P.g + 2) ^ (P.q ^ 2) *
  (P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * a)

private lemma card_setsKey_type (N d : ℕ) :
    Fintype.card (Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N) ×
      Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × ClassFrame N d) =
      2 ^ (10 * N) * N ^ (6 * (d + 1)) := by
  have hcf : Fintype.card (ClassFrame N d) = 2 ^ (2 * N) * N ^ (6 * (d + 1)) := by
    simp only [ClassFrame, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_fun]
    rw [show 2 * N = N + N by ring,
      show 6 * (d + 1) = (d + 1) + ((d + 1) + ((d + 1) +
        ((d + 1) + ((d + 1) + (d + 1))))) by ring]
    simp only [pow_add, mul_assoc]
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, hcf]
  rw [show 10 * N = N + (N + (N + (N + (N + (N + (N + (N + 2 * N))))))) by ring]
  simp only [pow_add, mul_assoc]

private lemma card_Iraw_le {N d : ℕ} {op : Fin N → Fin N → Fin N} {A : Finset (Fin N)}
    (B₀ B₁ R₁ C₁ : Finset (Fin N)) (fr : ClassFrame N d)
    (hvf : ValidFrame op A fr) (hB : coreB0 op A = B₀) :
    (((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪
      ((B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁)))) ∪ frameSide B₀ fr).card) ≤
      2 * B₁.card * B₀.card + 2 * B₁.card * (R₁.card + C₁.card) +
        2 * B₀.card * (2 * d + 1) := by
  classical
  have u1 := Finset.card_union_le
    ((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪ ((B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁)))))
    (frameSide B₀ fr)
  have u2 := Finset.card_union_le ((B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁))
    ((B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁))))
  have u3 := Finset.card_union_le (B₁ ×ˢ B₀) (B₀ ×ˢ B₁)
  have hsub : (B₁ ×ˢ B₁) \ ((B₁ \ (R₁ ∪ C₁)) ×ˢ (B₁ \ (R₁ ∪ C₁))) ⊆
      ((R₁ ∪ C₁) ×ˢ B₁) ∪ (B₁ ×ˢ (R₁ ∪ C₁)) := fun p hp => by
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hp1 with ⟨h1, h2⟩
    by_cases hr : p.1 ∈ R₁ ∪ C₁
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hr, h2⟩)
    · have hc : p.2 ∈ R₁ ∪ C₁ := by
        by_contra h
        exact hp2 (Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨h1, hr⟩, Finset.mem_sdiff.mpr ⟨h2, h⟩⟩)
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, hc⟩)
  have hd := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hrc := Finset.card_union_le R₁ C₁
  have hfs : (frameSide B₀ fr).card ≤ 2 * B₀.card * (2 * d + 1) := by
    rw [← hB]; exact card_frameSide_le hvf
  rw [Finset.card_product, Finset.card_product] at u3 hd
  have hm1 := Nat.mul_le_mul_right B₁.card hrc
  have hm2 := Nat.mul_le_mul_left B₁.card hrc
  have e1 : B₀.card * B₁.card = B₁.card * B₀.card := mul_comm _ _
  have e2 : (R₁.card + C₁.card) * B₁.card = B₁.card * (R₁.card + C₁.card) := mul_comm _ _
  have e3 : 2 * B₁.card * B₀.card = B₁.card * B₀.card + B₁.card * B₀.card := by ring
  have e4 : 2 * B₁.card * (R₁.card + C₁.card) =
      B₁.card * (R₁.card + C₁.card) + B₁.card * (R₁.card + C₁.card) := by ring
  omega

lemma card_PalB_le {N : ℕ} (P : SmallParams) (B₀ R₁ C₁ R₂p WL W₂ : Finset (Fin N))
    (hc : B₀.card = P.m₁ ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
      R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ W₂.card = P.w₂) :
    (({Sum.inr true, Sum.inr false} : Finset (Fin N ⊕ Bool)) ∪
      (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl).card ≤ P.m₁ + P.g + 2 := by
  classical
  have c0 := Finset.card_union_le ({Sum.inr true, Sum.inr false} : Finset (Fin N ⊕ Bool))
    ((B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl)
  have c1 : ({Sum.inr true, Sum.inr false} : Finset (Fin N ⊕ Bool)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have c2 := Finset.card_image_le (f := (Sum.inl : Fin N → Fin N ⊕ Bool))
    (s := B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂)
  have u1 := Finset.card_union_le (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL) W₂
  have u2 := Finset.card_union_le (B₀ ∪ R₁ ∪ C₁ ∪ R₂p) WL
  have u3 := Finset.card_union_le (B₀ ∪ R₁ ∪ C₁) R₂p
  have u4 := Finset.card_union_le (B₀ ∪ R₁) C₁
  have u5 := Finset.card_union_le B₀ R₁
  dsimp only [SmallParams.g]; omega

lemma encB_mem_PalB {N : ℕ} {op : Fin N → Fin N → Fin N}
    {A B₀ R₁ C₁ R₂p WL W₂ : Finset (Fin N)} {p : Fin N × Fin N}
    (hB : coreB0 op A = B₀) (hr1 : setR1 op A = R₁) (hc1 : setC1 op A = C₁)
    (hr2 : setR2p op A = R₂p) (hwl : setWL op A = WL) (hw2 : setW2 op A = W₂)
    (hp : p ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁))) :
    encB op p ∈ ({Sum.inr true, Sum.inr false} : Finset (Fin N ⊕ Bool)) ∪
      (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl := by
  classical
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  have hbc : setB1c op A = (Aᶜ \ B₀) \ (R₁ ∪ C₁) := by simp [setB1c, remB1, hB, hr1, hc1]
  have hm := mem_b1c_mul_b1c op A (hbc.symm ▸ h1) (hbc.symm ▸ h2)
  rw [hB, hr1, hc1, hr2, hwl, hw2] at hm
  dsimp [encB]
  split_ifs with e1 e2
  · simp
  · simp
  · rcases hm with h | h | h
    · exact absurd h e1
    · exact absurd h e2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma encR_mem_PalR {N : ℕ} {op : Fin N → Fin N → Fin N}
    {A B₀ C₁ WR : Finset (Fin N)} {p : Fin N × Fin N}
    (hB : coreB0 op A = B₀) (hc1 : setC1 op A = C₁) (hwr : setWR op A = WR)
    (hp : p ∈ A ×ˢ ((Aᶜ \ B₀) \ C₁)) :
    encR op p ∈ insert none ((B₀ ∪ C₁ ∪ WR).image some) := by
  classical
  rcases Finset.mem_product.mp hp with ⟨hx, hu⟩
  have hu' : p.2 ∈ remB1 (flipOp op) A := by
    rw [remB1_flipOp, remB1, hB]; exact (Finset.mem_sdiff.mp hu).1
  have hm := mem_b1_mul_A (flipOp op) A hu' hx
  change op p.1 p.2 = p.1 ∨ op p.1 p.2 ∈ coreB0 (flipOp op) A ∪ setC1 op A ∪ setWR op A at hm
  rw [coreB0_flipOp, hB, hc1, hwr] at hm
  dsimp [encR]; split_ifs with e
  · exact Finset.mem_insert_self _ _
  · rcases hm with h | h
    · exact absurd h e
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)

lemma card_rawKey_le {N : ℕ} (hN : 1 ≤ N) {α : Type*} (S₁ : Finset α)
    {R₁ C₁ : Finset (Fin N)} {Iraw : Finset (Fin N × Fin N)} {r₁ c₁ b : ℕ}
    (hr₁ : R₁.card = r₁) (hc₁ : C₁.card = c₁) (hI : Iraw.card ≤ b)
    (rawKey : α → ({v // v ∈ R₁} → Fin N × Fin N) × ({v // v ∈ C₁} → Fin N × Fin N) ×
      ({p // p ∈ Iraw} → Fin N)) :
    (S₁.image rawKey).card ≤ N ^ (2 * (r₁ + c₁) + b) := by
  classical
  refine (Finset.card_le_univ _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hr₁, hc₁]
  have heq : (N * N) ^ r₁ * ((N * N) ^ c₁ * N ^ Iraw.card) = N ^ (2 * (r₁ + c₁) + Iraw.card) := by
    simp only [pow_add, pow_mul, sq]; ring
  rw [heq]; exact Nat.pow_le_pow_right hN (Nat.add_le_add_left hI _)

lemma card_PalR_le {N : ℕ} (B₀ C₁ WR : Finset (Fin N)) {m₁ c₁ wR : ℕ}
    (hm : B₀.card = m₁) (hc : C₁.card = c₁) (hw : WR.card = wR) :
    (insert none ((B₀ ∪ C₁ ∪ WR).image some) : Finset (Option (Fin N))).card ≤
      m₁ + c₁ + wR + 1 := by
  classical
  refine (Finset.card_insert_le _ _).trans ?_
  have c1 := Finset.card_image_le (f := (some : Fin N → Option (Fin N))) (s := B₀ ∪ C₁ ∪ WR)
  have u1 := Finset.card_union_le (B₀ ∪ C₁) WR
  have u2 := Finset.card_union_le B₀ C₁
  omega

private lemma commonFiber_uniq_of_agree {N d : ℕ} {x y : Fin N → Fin N → Fin N}
    {A B₀ R₁ C₁ : Finset (Fin N)} {fr : ClassFrame N d}
    (hax : Assoc x) (hay : Assoc y)
    (hbx : coreB0 x A = B₀) (hby : coreB0 y A = B₀)
    (hfx : ValidFrame x A fr) (hfy : ValidFrame y A fr)
    (h1 : ∀ u ∈ Aᶜ \ B₀, ∀ v ∈ B₀, x u v = y u v)
    (h2 : ∀ v ∈ B₀, ∀ u ∈ Aᶜ \ B₀, x v u = y v u)
    (h3 : ∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, x u v = y u v)
    (hB1A : ∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ z ∈ A, x u z = y u z)
    (h4 : ∀ z ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, x z u = y z u)
    (h5 : ∀ p ∈ frameSide B₀ fr, x p.1 p.2 = y p.1 p.2)
    (hbdr : ∀ p ∈ frameBdr A fr, x p.1 p.2 = y p.1 p.2)
    (hAA : ∀ u ∈ A, ∀ v ∈ A, x u v = y u v)
    (hwR : ∀ v ∈ R₁, ∃ u ∈ Aᶜ \ B₀, ∃ a ∈ A, x u a = v ∧ y u a = v)
    (hwC : ∀ v ∈ C₁, ∃ u ∈ Aᶜ \ B₀, ∃ a ∈ A, x a u = v ∧ y a u = v) :
    x = y := by
  obtain ⟨hAB0, hBA0, _, _⟩ := ab0_eq_and_cell hax hay hbx hby hfx hfy h5 hbdr
  exact op_eq_of_smallM_blocks hax hay hbx hby h1 h2 h3 hB1A h4 hwR hwC hAB0 hBA0 hAA

lemma commonMul_build_fiber {N : ℕ} (P : SmallParams)
    (S₂ F : Finset (Fin N → Fin N → Fin N))
    (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d)
    (hF2 : ∀ op ∈ F, op ∈ S₂)
    (hcards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
      R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧
      A.card = N - P.m₁ - P.q)
    (hsubs : R₁ ⊆ Aᶜ \ B₀ ∧ C₁ ⊆ Aᶜ \ B₀ ∧ R₂p ⊆ (Aᶜ \ B₀) \ (R₁ ∪ C₁) ∧
      WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL)
    (hmem : ∀ op ∈ S₂, Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧
      setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧
      setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr)
    (hraw_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ p ∈
      ((Aᶜ \ B₀) ×ˢ B₀) ∪ (B₀ ×ˢ (Aᶜ \ B₀)) ∪
      (((Aᶜ \ B₀) ×ˢ (Aᶜ \ B₀)) \ (((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)))) ∪
      frameSide B₀ fr, x p.1 p.2 = y p.1 p.2)
    (hwR_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ v ∈ R₁,
      ∃ u ∈ Aᶜ \ B₀, ∃ z ∈ A, x u z = v ∧ y u z = v)
    (hwC_eq : ∀ x ∈ S₂, ∀ y ∈ S₂, ∀ v ∈ C₁,
      ∃ u ∈ Aᶜ \ B₀, ∃ z ∈ A, x z u = v ∧ y z u = v)
    (hencB : ∀ x ∈ F, ∀ y ∈ F, ∀ p ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)),
      encB x p = encB y p)
    (hencR : ∀ x ∈ F, ∀ y ∈ F, ∀ p ∈ A ×ˢ ((Aᶜ \ B₀) \ C₁), encR x p = encR y p) :
    IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr := by
  have hagree : ∀ x ∈ F, ∀ y ∈ F,
      (∀ u ∈ Aᶜ \ B₀, ∀ v ∈ B₀, x u v = y u v) ∧
      (∀ v ∈ B₀, ∀ u ∈ Aᶜ \ B₀, x v u = y v u) ∧
      (∀ u ∈ Aᶜ \ B₀, ∀ v ∈ Aᶜ \ B₀, x u v = y u v) ∧
      (∀ z ∈ A, ∀ u ∈ (Aᶜ \ B₀) \ C₁, x z u = y z u) ∧
      (∀ p ∈ frameSide B₀ fr, x p.1 p.2 = y p.1 p.2) := fun x hx y hy => by
    have hraw := hraw_eq x (hF2 x hx) y (hF2 y hy)
    refine ⟨fun u hu v hv => hraw (u, v) (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hu, hv⟩)))),
      fun v hv u hu => hraw (v, u) (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hv, hu⟩)))),
      fun u hu v hv => ?_,
      fun z hz u hu => eq_of_encR (hencR x hx y hy (z, u) (Finset.mem_product.mpr ⟨hz, hu⟩)),
      fun p hp => hraw p (Finset.mem_union_right _ hp)⟩
    by_cases hbc : (u, v) ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁))
    · exact eq_of_encB (hencB x hx y hy (u, v) hbc)
    · exact hraw (u, v) (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hbc⟩)))
  refine ⟨hcards, hsubs, fun op h => hmem op (hF2 op h), hagree,
    fun x hx y hy hB1A hbdr hAA => ?_⟩
  have hsx := hmem x (hF2 x hx); have hsy := hmem y (hF2 y hy)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hagree x hx y hy
  exact commonFiber_uniq_of_agree hsx.1 hsy.1 hsx.2.2.1 hsy.2.2.1
    hsx.2.2.2.2.2.2.2.2.2 hsy.2.2.2.2.2.2.2.2.2 h1 h2 h3 hB1A h4 h5 hbdr hAA
    (hwR_eq x (hF2 x hx) y (hF2 y hy)) (hwC_eq x (hF2 x hx) y (hF2 y hy))

private lemma card_commonMul_step4 {N : ℕ} (P : SmallParams)
    (S₃ : Finset (Fin N → Fin N → Fin N))
    (A B₀ C₁ WR : Finset (Fin N)) (M : ℕ)
    (hcards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ C₁.card = P.c₁ ∧
      WR.card = P.wR ∧ A.card = N - P.m₁ - P.q)
    (hC1 : C₁ ⊆ Aᶜ \ B₀)
    (hmemR : ∀ op ∈ S₃, coreB0 op A = B₀ ∧ setC1 op A = C₁ ∧ setWR op A = WR)
    (hfin : ∀ F : Finset (Fin N → Fin N → Fin N), (∀ op ∈ F, op ∈ S₃) →
      (∀ x ∈ F, ∀ y ∈ F, ∀ p ∈ A ×ˢ ((Aᶜ \ B₀) \ C₁), encR x p = encR y p) →
      F.card ≤ M) :
    S₃.card ≤ (P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * (N - P.m₁ - P.q)) * M := by
  let PalR : Finset (Option (Fin N)) := insert none ((B₀ ∪ C₁ ∪ WR).image some)
  have hPalR_c : PalR.card ≤ P.m₁ + P.c₁ + P.wR + 1 :=
    card_PalR_le B₀ C₁ WR hcards.1 hcards.2.2.1 hcards.2.2.2.1
  have hdom : (A ×ˢ ((Aᶜ \ B₀) \ C₁)).card = (P.q - P.c₁) * (N - P.m₁ - P.q) := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset hC1,
      hcards.2.1, hcards.2.2.1, hcards.2.2.2.2, mul_comm]
  rw [← hdom]
  exact card_le_pow_mul_of_restrict S₃ (A ×ˢ ((Aᶜ \ B₀) \ C₁)) encR (fun _ => PalR)
    (P.m₁ + P.c₁ + P.wR + 1) M
    (fun op hop p hp => by
      obtain ⟨h1, h2, h3⟩ := hmemR op hop; exact encR_mem_PalR h1 h2 h3 hp)
    (fun _ _ => hPalR_c) fun op₃ _ => by
      rw [Finset.filter_congr_decidable]
      exact hfin _ (fun _ h => (Finset.mem_filter.mp h).1)
        (fun _ hx _ hy p hp => ((Finset.mem_filter.mp hx).2 p hp).trans
          ((Finset.mem_filter.mp hy).2 p hp).symm)

private lemma card_commonMul_step3 {N : ℕ} (P : SmallParams)
    (S₂ : Finset (Fin N → Fin N → Fin N))
    (A B₀ R₁ C₁ R₂p WL W₂ : Finset (Fin N)) (K : ℕ)
    (hcards : B₀.card = P.m₁ ∧ (Aᶜ \ B₀).card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
      R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ W₂.card = P.w₂)
    (hmemB : ∀ op ∈ S₂, coreB0 op A = B₀ ∧ setR1 op A = R₁ ∧ setC1 op A = C₁ ∧
      setR2p op A = R₂p ∧ setWL op A = WL ∧ setW2 op A = W₂)
    (hnext : ∀ S₃ : Finset (Fin N → Fin N → Fin N), (∀ op ∈ S₃, op ∈ S₂) →
      (∀ x ∈ S₃, ∀ y ∈ S₃, ∀ p ∈ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)) ×ˢ ((Aᶜ \ B₀) \ (R₁ ∪ C₁)),
        encB x p = encB y p) → S₃.card ≤ K) :
    S₂.card ≤ (P.m₁ + P.g + 2) ^ (P.q ^ 2) * K := by
  set B₁c := (Aᶜ \ B₀) \ (R₁ ∪ C₁)
  let PalB : Finset (Fin N ⊕ Bool) :=
    {Sum.inr true, Sum.inr false} ∪ (B₀ ∪ R₁ ∪ C₁ ∪ R₂p ∪ WL ∪ W₂).image Sum.inl
  have hPalB_c : PalB.card ≤ P.m₁ + P.g + 2 :=
    card_PalB_le P B₀ R₁ C₁ R₂p WL W₂
      ⟨hcards.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1,
        hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2⟩
  have hdom : (B₁c ×ˢ B₁c).card ≤ P.q ^ 2 := by
    rw [Finset.card_product, sq]
    have hq : B₁c.card ≤ P.q := hcards.2.1 ▸ Finset.card_le_card Finset.sdiff_subset
    exact Nat.mul_le_mul hq hq
  refine (card_le_pow_mul_of_restrict S₂ (B₁c ×ˢ B₁c) encB (fun _ => PalB) (P.m₁ + P.g + 2) K
    (fun op hop p hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmemB op hop
      exact encB_mem_PalB h1 h2 h3 h4 h5 h6 hp)
    (fun _ _ => hPalB_c) fun op₂ _ => by
      rw [Finset.filter_congr_decidable]
      exact hnext _ (fun _ h => (Finset.mem_filter.mp h).1)
        (fun _ hx _ hy p hp => ((Finset.mem_filter.mp hx).2 p hp).trans
          ((Finset.mem_filter.mp hy).2 p hp).symm)).trans
    (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) hdom))

lemma card_le_commonMul_mul {N : ℕ} (hN : 1 ≤ N) (P : SmallParams)
    (S : Finset (Fin N → Fin N → Fin N))
    (Aof : (Fin N → Fin N → Fin N) → Finset (Fin N))
    (hS : ∀ op ∈ S, Assoc op ∧ IsMulIndep op (Aof op) ∧ (Aof op).Nonempty ∧
      paramsOf op (Aof op) = P)
    (M : ℕ)
    (hfib : ∀ (F : Finset (Fin N → Fin N → Fin N))
      (A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)) (fr : ClassFrame N P.d),
      F ⊆ S → (∀ op ∈ F, Aof op = A) →
      IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr → F.card ≤ M) :
    S.card ≤ commonMul N P * M := by
  classical
  set a := N - P.m₁ - P.q
  let z0 : Fin N := ⟨0, hN⟩
  have hfr : ∀ op ∈ S, ∃ fr : ClassFrame N P.d, ValidFrame op (Aof op) fr := fun op hop => by
    obtain ⟨_, _, hne, hp⟩ := hS op hop
    have hd : dParam op (Aof op) = P.d := congr_arg SmallParams.d hp
    obtain ⟨fr, hvf⟩ := exists_validFrame op (Aof op) hne
    exact hd ▸ (⟨fr, hvf⟩ : ∃ fr : ClassFrame N (dParam op (Aof op)), ValidFrame op (Aof op) fr)
  let dfltFr : ClassFrame N P.d :=
    (∅, ∅, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0, fun _ => z0)
  let setsKey := fun op =>
    (Aof op, coreB0 op (Aof op), setR1 op (Aof op), setC1 op (Aof op),
     setR2p op (Aof op), setWL op (Aof op), setWR op (Aof op), setW2 op (Aof op),
     if h : op ∈ S then (hfr op h).choose else dfltFr)
  -- Step 1: fix the 10 subsets + 6 vectors of length `d + 1` (`≤ 2^(10 N) * N^(6(d+1))`).
  have hsets_img : (S.image setsKey).card ≤ 2 ^ (10 * N) * N ^ (6 * (P.d + 1)) :=
    (Finset.card_le_univ _).trans (card_setsKey_type N P.d).le
  suffices h1 : ∀ op₀ ∈ S, (S.filter fun op => setsKey op = setsKey op₀).card ≤
      N ^ (2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁) +
           2 * P.m₁ * (2 * P.d + 1)) *
      (P.m₁ + P.g + 2) ^ (P.q ^ 2) *
      (P.m₁ + P.c₁ + P.wR + 1) ^ ((P.q - P.c₁) * a) * M by
    have := card_le_mul_of_key S setsKey (2 ^ (10 * N) * N ^ (6 * (P.d + 1))) _ hsets_img h1
    refine this.trans (le_of_eq ?_)
    dsimp only [commonMul, a]; simp only [pow_add]; ring
  intro op₀ hop₀
  set A := Aof op₀; set B₀ := coreB0 op₀ A; set B₁ := Aᶜ \ B₀
  set R₁ := setR1 op₀ A; set C₁ := setC1 op₀ A; set B₁c := B₁ \ (R₁ ∪ C₁)
  set R₂p := setR2p op₀ A; set WL := setWL op₀ A; set WR := setWR op₀ A; set W₂ := setW2 op₀ A
  set fr : ClassFrame N P.d := (hfr op₀ hop₀).choose
  obtain ⟨_, hind₀, _, hp₀⟩ := hS op₀ hop₀
  have hcards : B₀.card = P.m₁ ∧ B₁.card = P.q ∧ R₁.card = P.r₁ ∧ C₁.card = P.c₁ ∧
      R₂p.card = P.r₂p ∧ WL.card = P.wL ∧ WR.card = P.wR ∧ W₂.card = P.w₂ ∧ A.card = a := by
    cases hp₀
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hcp := card_partition_smallM hind₀
    change A.card + B₀.card + B₁.card = N at hcp
    change A.card = N - B₀.card - B₁.card; omega
  have hsubs : R₁ ⊆ B₁ ∧ C₁ ⊆ B₁ ∧ R₂p ⊆ B₁c ∧ WL ⊆ A ∧ WR ⊆ A ∧ W₂ ⊆ A \ WL :=
    ⟨Finset.filter_subset _ _,
     fun v hv => by have := Finset.filter_subset _ _ hv; rwa [remB1_flipOp] at this,
     Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
     Finset.filter_subset _ _⟩
  set S₁ := S.filter fun op => setsKey op = setsKey op₀
  have hS₁ : ∀ op ∈ S₁, Aof op = A ∧ Assoc op ∧ IsMulIndep op A ∧ coreB0 op A = B₀ ∧
      setR1 op A = R₁ ∧ setC1 op A = C₁ ∧ setR2p op A = R₂p ∧
      setWL op A = WL ∧ setWR op A = WR ∧ setW2 op A = W₂ ∧ ValidFrame op A fr := by
    intro op hop
    rcases Finset.mem_filter.mp hop with ⟨hopS, hk⟩
    simp only [setsKey, dif_pos hopS, dif_pos hop₀, Prod.mk.injEq] at hk
    rcases hk with ⟨hA, hB, hr1, hc1, hr2, hwl, hwr, hw2, hfeq⟩
    have hvf : ValidFrame op A fr := by
      have h0 := (hfr op hopS).choose_spec; rw [hfeq] at h0; rwa [hA] at h0
    rw [hA] at hB hr1 hc1 hr2 hwl hwr hw2
    have hind : IsMulIndep op A := by have hi := (hS op hopS).2.1; rwa [hA] at hi
    exact ⟨hA, (hS op hopS).1, hind, hB, hr1, hc1, hr2, hwl, hwr, hw2, hvf⟩
  -- Step 2: fix `wR1, wC1` + raw tables `Iraw` (`B₁×B₀ ∪ B₀×B₁ ∪ (B₁²\B₁c²) ∪ frameSide B₀ fr`)!
  let Iraw : Finset (Fin N × Fin N) :=
    (B₁ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) ∪ ((B₁ ×ˢ B₁) \ (B₁c ×ˢ B₁c)) ∪ frameSide B₀ fr
  have hIraw_card : Iraw.card ≤
      2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁) + 2 * P.m₁ * (2 * P.d + 1) := by
    simpa only [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1] using
      card_Iraw_le B₀ B₁ R₁ C₁ fr (hfr op₀ hop₀).choose_spec rfl
  have hwR : ∀ op ∈ S₁, ∀ v : {v // v ∈ R₁},
      ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ op p.1 p.2 = v.1 := fun op hop v => by
    have hv : v.1 ∈ setR1 op A := (hS₁ op hop).2.2.2.2.1.symm ▸ v.2
    rcases (Finset.mem_filter.mp hv).2 with ⟨u, hu, x, hx, hux⟩
    exact ⟨(u, x), by rw [remB1, (hS₁ op hop).2.2.2.1] at hu; exact hu, hx, hux⟩
  have hwC : ∀ op ∈ S₁, ∀ v : {v // v ∈ C₁},
      ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ op p.2 p.1 = v.1 := fun op hop v => by
    have hv : v.1 ∈ setC1 op A := (hS₁ op hop).2.2.2.2.2.1.symm ▸ v.2
    rcases (Finset.mem_filter.mp hv).2 with ⟨u, hu, x, hx, hux⟩
    exact ⟨(u, x), by rw [remB1_flipOp, remB1, (hS₁ op hop).2.2.2.1] at hu; exact hu, hx, hux⟩
  let rawKey := fun op =>
    ((fun v : {v // v ∈ R₁} => if h : op ∈ S₁ then (hwR op h v).choose else (z0, z0)),
     (fun v : {v // v ∈ C₁} => if h : op ∈ S₁ then (hwC op h v).choose else (z0, z0)),
     (fun p : {p // p ∈ Iraw} => op p.1.1 p.1.2))
  have hraw_img : (S₁.image rawKey).card ≤
      N ^ (2 * (P.r₁ + P.c₁) + 2 * P.q * P.m₁ + 2 * P.q * (P.r₁ + P.c₁) +
           2 * P.m₁ * (2 * P.d + 1)) := by
    simpa only [Nat.add_assoc] using
      card_rawKey_le hN S₁ hcards.2.2.1 hcards.2.2.2.1 hIraw_card rawKey
  rw [mul_assoc, mul_assoc]
  refine card_le_mul_of_key S₁ rawKey _ _ hraw_img fun op₁ _ => ?_
  set S₂ := S₁.filter fun op => rawKey op = rawKey op₁
  have hF1 : ∀ op ∈ S₂, op ∈ S₁ := fun _ h => (Finset.mem_filter.mp h).1
  refine card_commonMul_step3 P S₂ A B₀ R₁ C₁ R₂p WL W₂ _
    ⟨hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1,
      hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2.2.1⟩
    (fun op h => by
      have s := hS₁ op (hF1 op h)
      exact ⟨s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1⟩)
    fun S₃ hS₃ hencB => card_commonMul_step4 P S₃ A B₀ C₁ WR M
      ⟨hcards.1, hcards.2.1, hcards.2.2.2.1, hcards.2.2.2.2.2.2.1, hcards.2.2.2.2.2.2.2.2⟩
      hsubs.2.1
      (fun op h => by
        have s := hS₁ op (hF1 op (hS₃ op h))
        exact ⟨s.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1⟩)
      fun F hF3 hencR => hfib F A B₀ R₁ C₁ R₂p WL WR W₂ fr
        (fun op h => (Finset.mem_filter.mp (hF1 op (hS₃ op (hF3 op h)))).1)
        (fun op h => (hS₁ op (hF1 op (hS₃ op (hF3 op h)))).1)
        (commonMul_build_fiber P S₂ F A B₀ R₁ C₁ R₂p WL WR W₂ fr
          (fun op h => hS₃ op (hF3 op h)) hcards hsubs (fun op h => (hS₁ op (hF1 op h)).2)
          (fun x hx y hy p hp => by
            have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
            simp only [rawKey, Prod.mk.injEq] at he
            exact congr_fun he.2.2 ⟨p, hp⟩)
          (fun x hx y hy v hv => by
            have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
            simp only [rawKey, Prod.mk.injEq] at he
            have hpx := (hwR x (hF1 x hx) ⟨v, hv⟩).choose_spec
            have hpy := (hwR y (hF1 y hy) ⟨v, hv⟩).choose_spec
            have hq := congr_fun he.1 ⟨v, hv⟩
            simp only [dif_pos (hF1 x hx), dif_pos (hF1 y hy)] at hq
            rw [← hq] at hpy; exact ⟨_, hpx.1, _, hpx.2.1, hpx.2.2, hpy.2.2⟩)
          (fun x hx y hy v hv => by
            have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
            simp only [rawKey, Prod.mk.injEq] at he
            have hpx := (hwC x (hF1 x hx) ⟨v, hv⟩).choose_spec
            have hpy := (hwC y (hF1 y hy) ⟨v, hv⟩).choose_spec
            have hq := congr_fun he.2.1 ⟨v, hv⟩
            simp only [dif_pos (hF1 x hx), dif_pos (hF1 y hy)] at hq
            rw [← hq] at hpy; exact ⟨_, hpx.1, _, hpx.2.1, hpx.2.2, hpy.2.2⟩)
          (fun x hx y hy p hp => hencB x (hF3 x hx) y (hF3 y hy) p hp) hencR)

/-- Helper: palette membership and cardinality for `encL` on `((Aᶜ \ B₀) \ R₁) ×ˢ A`. -/
lemma encL_mem_pal {N : ℕ} {P : SmallParams} {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) :
    let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
    PalL.card ≤ P.m₁ + P.r₁ + P.wL + 1 ∧
    ∀ op ∈ F, ∀ u ∈ Aᶜ \ B₀, ∀ x ∈ A, encL op (u, x) ∈ PalL := by
  refine ⟨?_, fun op hop u hu x hx => ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have c1 := Finset.card_image_le (f := (some : Fin N → Option (Fin N))) (s := B₀ ∪ R₁ ∪ WL)
    have u1 := Finset.card_union_le (B₀ ∪ R₁) WL
    have u2 := Finset.card_union_le B₀ R₁
    have hc := hcf.cards; omega
  · have hs := hcf.mem op hop
    have hm := mem_b1_mul_A op A (by simpa [remB1, hs.2.2.1] using hu) hx
    rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1] at hm
    dsimp [encL]; split_ifs with e
    · exact Finset.mem_insert_self _ _
    · rcases hm with h | h
      · exact absurd h e
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)

/-- Helper: once `(B₁ \ R₁) × A` is fixed on a sub-fiber `G ⊆ F`, `G.card ≤ m₁ ^ (a ^ 2)`. -/
lemma card_blockII_trivial_le {N : ℕ} {P : SmallParams} {F G : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) (hGF : G ⊆ F)
    (hB1A : ∀ x ∈ G, ∀ y ∈ G, ∀ u ∈ (Aᶜ \ B₀) \ R₁, ∀ z ∈ A, x u z = y u z) :
    G.card ≤ P.m₁ ^ ((N - P.m₁ - P.q) ^ 2) := by
  refine (card_le_prod_of_palette G (A ×ˢ A) (fun op p => op p.1 p.2) (fun _ => B₀)
    (fun _ => P.m₁) (fun x hx y hy hag => ?_) (fun op hop p hp => ?_)
    (fun _ _ => hcf.cards.1.le)).trans
    (by rw [Finset.prod_const, Finset.card_product, hcf.cards.2.2.2.2.2.2.2.2, sq])
  · have hAA : ∀ u ∈ A, ∀ v ∈ A, x u v = y u v := fun u hu v hv =>
      hag (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
    refine hcf.uniq x (hGF hx) y (hGF hy) (hB1A x hx y hy) (fun p hp => ?_) hAA
    have hfr := (hcf.mem x (hGF hx)).2.2.2.2.2.2.2.2.2
    have hR : frameBdrR fr ⊆ A := Finset.union_subset hfr.1 fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr.2.2.2.2.2.1 i).2.1
    have hC : frameBdrC fr ⊆ A := Finset.union_subset
      (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr.2.2.2.2.1 i).1)
      hfr.2.2.1
    rcases Finset.mem_union.mp hp with h | h <;> rcases Finset.mem_product.mp h with ⟨h1, h2⟩
    · exact hAA p.1 (hR h1) p.2 h2
    · exact hAA p.1 h1 p.2 (hC h2)
  · rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact (hcf.mem op (hGF hop)).2.2.1 ▸ Finset.mem_image.mpr
      ⟨(p.1, p.2), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

/-- Fiber bound `(F0)` (Base): deletes `k_p = (r₂p + 4)/5` rows of `(B₁\R₁)×A`, `fL = max((wL+2)/3,
w₂)` rows and `fR = (wR+2)/3` cols of `A×A`, and uses palette `m₁ - d` on the `A×A` interior. -/
lemma fiber_base_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (hm1 : 1 ≤ P.m₁)
    {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr) :
    let a := N - P.m₁ - P.q
    let kp := (P.r₂p + 4) / 5
    let fL := max ((P.wL + 2) / 3) P.w₂
    let fR := (P.wR + 2) / 3
    let bd := 2 * P.d + 1
    let kept := (a - bd - fL) * (a - bd - fR)
    let omitA := (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
    F.card ≤
      2 ^ (3 * N) * N ^ (2 * (kp + fL + fR)) *
      (P.m₁ + P.r₁ + P.wL + 1) ^ ((P.q - P.r₁ - kp) * a) *
      (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept) := by
  classical
  intro a kp fL fR bd kept omitA
  set pL := P.m₁ + P.r₁ + P.wL + 1
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀
  set B₁c := B₁ \ (R₁ ∪ C₁)
  let z0 : Fin N := ⟨0, hN⟩
  -- Select `Zp ⊆ R₂p` (`|Zp| = kp`), `RowO ⊆ A` (`|RowO| = fL`), `ColO ⊆ WR` (`|ColO| = fR`).
  have hZp : ∀ op ∈ F, ∃ Z ⊆ R₂p, Z.card = kp ∧
      ∀ v ∈ Z, ∃ p : Fin N × Fin N, p.1 ∈ B₁c \ Z ∧ p.2 ∈ B₁c \ Z ∧ op p.1 p.2 = v := by
    intro op hop
    have hs := hcf.mem op hop
    have hbc : setB1c op A = B₁c := by
      simp [setB1c, remB1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, B₁c, B₁]
    have hex : ∀ v, (∃ u₁ ∈ B₁c, ∃ u₂ ∈ B₁c, u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v) →
        ∃ p : Fin N × Fin N, p.1 ∈ B₁c ∧ p.2 ∈ B₁c ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ op p.1 p.2 = v :=
      fun _ ⟨u₁, h1, u₂, h2, n1, n2, e⟩ => ⟨(u₁, u₂), h1, h2, n1, n2, e⟩
    let wp : Fin N → Fin N × Fin N := fun v =>
      if h : ∃ u₁ ∈ B₁c, ∃ u₂ ∈ B₁c, u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v
      then (hex v h).choose else (z0, z0)
    have hmem : ∀ v ∈ R₂p, ∃ u₁ ∈ B₁c, ∃ u₂ ∈ B₁c, u₁ ≠ v ∧ u₂ ≠ v ∧ op u₁ u₂ = v := fun v hv => by
      have := (Finset.mem_filter.mp (hs.2.2.2.2.2.1.symm ▸ hv)).2
      rwa [hbc] at this
    obtain ⟨Z, hZR, hZc, hZi⟩ := exists_indep_two_ceil (fun v => (wp v).1) (fun v => (wp v).2)
      R₂p fun v hv => by
        have h := hmem v hv; have hsp := (hex v h).choose_spec
        have heq : wp v = (hex v h).choose := dif_pos h
        exact ⟨heq ▸ hsp.2.2.1, heq ▸ hsp.2.2.2.1⟩
    rw [hcf.cards.2.2.2.2.1] at hZc
    refine ⟨Z, hZR, hZc, fun v hv => ?_⟩
    have h := hmem v (hZR hv); have hsp := (hex v h).choose_spec
    have heq : wp v = (hex v h).choose := dif_pos h
    have hi := hZi v hv; rw [heq] at hi
    exact ⟨_, Finset.mem_sdiff.mpr ⟨hsp.1, hi.1⟩, Finset.mem_sdiff.mpr ⟨hsp.2.1, hi.2⟩,
      hsp.2.2.2.2⟩
  have hRow : ∀ op ∈ F, ∃ Z ⊆ A, Z.card = fL ∧
      ∀ y ∈ Z, ∃ p : Fin N × Fin N,
        ((p.1 ∈ B₁c ∧ p.2 ∈ B₁c) ∨ (p.1 ∈ B₁ ∧ p.2 ∈ A \ Z)) ∧ op p.1 p.2 = y := by
    intro op hop
    have hs := hcf.mem op hop
    have hb1 : remB1 op A = B₁ := by simp [remB1, hs.2.2.1, B₁]
    have hbc : setB1c op A = B₁c := by
      simp [setB1c, hb1, hs.2.2.2.1, hs.2.2.2.2.1, B₁c]
    rcases le_or_gt ((P.wL + 2) / 3) P.w₂ with hle | hgt
    · refine ⟨W₂, hcf.subs.2.2.2.2.2.trans Finset.sdiff_subset,
        by rw [hcf.cards.2.2.2.2.2.2.2.1]; exact (max_eq_right hle).symm, fun y hy => ?_⟩
      rcases (Finset.mem_filter.mp (hs.2.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u₁, h1, u₂, h2, e⟩
      rw [hbc] at h1 h2; exact ⟨(u₁, u₂), Or.inl ⟨h1, h2⟩, e⟩
    · have hmem : ∀ y ∈ WL, ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ p.2 ≠ y ∧
          op p.1 p.2 = y := fun y hy => by
        rcases (Finset.mem_filter.mp (hs.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u, hu, x, hx, ne, e⟩
        exact ⟨(u, x), hb1 ▸ hu, hx, ne, e⟩
      let wp : Fin N → Fin N × Fin N :=
        fun y => if hy : y ∈ WL then (hmem y hy).choose else (z0, z0)
      obtain ⟨Z, hZW, hZc, hZi⟩ := exists_indep_one_ceil (fun y => (wp y).2) WL fun y hy => by
        have heq : wp y = (hmem y hy).choose := dif_pos hy
        exact heq ▸ (hmem y hy).choose_spec.2.2.1
      rw [hcf.cards.2.2.2.2.2.1] at hZc
      refine ⟨Z, hZW.trans hcf.subs.2.2.2.1, hZc.trans (max_eq_left hgt.le).symm, fun y hy => ?_⟩
      have hyW := hZW hy; have hsp := (hmem y hyW).choose_spec
      have hi : (hmem y hyW).choose.2 ∉ Z := by
        have := hZi y hy; rwa [show wp y = (hmem y hyW).choose from dif_pos hyW] at this
      exact ⟨_, Or.inr ⟨hsp.1, Finset.mem_sdiff.mpr ⟨hsp.2.1, hi⟩⟩, hsp.2.2.2⟩
  have hCol : ∀ op ∈ F, ∃ Z ⊆ A, Z.card = fR ∧
      ∀ y ∈ Z, ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A \ Z ∧ op p.2 p.1 = y := by
    intro op hop
    have hs := hcf.mem op hop
    have hb1 : remB1 (flipOp op) A = B₁ := by rw [remB1_flipOp, remB1, hs.2.2.1]
    have hmem : ∀ y ∈ WR, ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A ∧ p.2 ≠ y ∧
        op p.2 p.1 = y := fun y hy => by
      rcases (Finset.mem_filter.mp (hs.2.2.2.2.2.2.2.1.symm ▸ hy)).2 with ⟨u, hu, x, hx, ne, e⟩
      exact ⟨(u, x), hb1 ▸ hu, hx, ne, e⟩
    let wp : Fin N → Fin N × Fin N := fun y => if hy : y ∈ WR then (hmem y hy).choose else (z0, z0)
    obtain ⟨Z, hZW, hZc, hZi⟩ := exists_indep_one_ceil (fun y => (wp y).2) WR fun y hy => by
      have heq : wp y = (hmem y hy).choose := dif_pos hy
      exact heq ▸ (hmem y hy).choose_spec.2.2.1
    rw [hcf.cards.2.2.2.2.2.2.1] at hZc
    refine ⟨Z, hZW.trans hcf.subs.2.2.2.2.1, hZc, fun y hy => ?_⟩
    have hyW := hZW hy; have hsp := (hmem y hyW).choose_spec
    have hi : (hmem y hyW).choose.2 ∉ Z := by
      have := hZi y hy; rwa [show wp y = (hmem y hyW).choose from dif_pos hyW] at this
    exact ⟨_, hsp.1, Finset.mem_sdiff.mpr ⟨hsp.2.1, hi⟩, hsp.2.2.2⟩
  -- Condition on the 3 subsets `(Zp, RowO, ColO)` (`≤ 2 ^ (3 N)`).
  let sub3 := fun op =>
    (if h : op ∈ F then (hZp op h).choose else ∅,
     if h : op ∈ F then (hRow op h).choose else ∅,
     if h : op ∈ F then (hCol op h).choose else ∅)
  have hsub3_img : (F.image sub3).card ≤ 2 ^ (3 * N) :=
    (Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
      (by simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring_nf; exact le_rfl)
  rw [show 2 ^ (3 * N) * N ^ (2 * (kp + fL + fR)) * pL ^ ((P.q - P.r₁ - kp) * a) *
      (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept) =
    2 ^ (3 * N) * (N ^ (2 * (kp + fL + fR)) * (pL ^ ((P.q - P.r₁ - kp) * a) *
      ((P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept)))) by ring]
  refine card_le_mul_of_key F sub3 (2 ^ (3 * N)) _ hsub3_img fun op₀ hop₀ => ?_
  set Zp := (hZp op₀ hop₀).choose
  set ZR := (hRow op₀ hop₀).choose
  set ZC := (hCol op₀ hop₀).choose
  have hZp0 := (hZp op₀ hop₀).choose_spec
  have hZR0 := (hRow op₀ hop₀).choose_spec
  have hZC0 := (hCol op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => sub3 op = sub3 op₀
  -- Condition on the 3 witness functions (`≤ N ^ (2 * (kp + fL + fR))`).
  have hw1 : ∀ op ∈ F₁, ∀ v : {v // v ∈ Zp},
      ∃ p : Fin N × Fin N, p.1 ∈ B₁c \ Zp ∧ p.2 ∈ B₁c \ Zp ∧ op p.1 p.2 = v.1 := fun op h v => by
    rcases Finset.mem_filter.mp h with ⟨hF, hk⟩
    simp only [sub3, dif_pos hF, dif_pos hop₀, Prod.mk.injEq] at hk
    have hsp := (hZp op hF).choose_spec
    have h1 := hk.1; rw [h1] at hsp; exact hsp.2.2 v.1 v.2
  have hw2 : ∀ op ∈ F₁, ∀ y : {y // y ∈ ZR}, ∃ p : Fin N × Fin N,
      ((p.1 ∈ B₁c ∧ p.2 ∈ B₁c) ∨ (p.1 ∈ B₁ ∧ p.2 ∈ A \ ZR)) ∧ op p.1 p.2 = y.1 := fun op h y => by
    rcases Finset.mem_filter.mp h with ⟨hF, hk⟩
    simp only [sub3, dif_pos hF, dif_pos hop₀, Prod.mk.injEq] at hk
    have hsp := (hRow op hF).choose_spec
    have h1 := hk.2.1; rw [h1] at hsp; exact hsp.2.2 y.1 y.2
  have hw3 : ∀ op ∈ F₁, ∀ y : {y // y ∈ ZC},
      ∃ p : Fin N × Fin N, p.1 ∈ B₁ ∧ p.2 ∈ A \ ZC ∧ op p.2 p.1 = y.1 := fun op h y => by
    rcases Finset.mem_filter.mp h with ⟨hF, hk⟩
    simp only [sub3, dif_pos hF, dif_pos hop₀, Prod.mk.injEq] at hk
    have hsp := (hCol op hF).choose_spec
    have h1 := hk.2.2; rw [h1] at hsp; exact hsp.2.2 y.1 y.2
  let wit3 := fun op =>
    ((fun v : {v // v ∈ Zp} => if h : op ∈ F₁ then (hw1 op h v).choose else (z0, z0)),
     (fun y : {y // y ∈ ZR} => if h : op ∈ F₁ then (hw2 op h y).choose else (z0, z0)),
     (fun y : {y // y ∈ ZC} => if h : op ∈ F₁ then (hw3 op h y).choose else (z0, z0)))
  have hwit3_img : (F₁.image wit3).card ≤ N ^ (2 * (kp + fL + fR)) := by
    refine (Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      hZp0.2.1, hZR0.2.1, hZC0.2.1]
    exact le_of_eq (by simp only [mul_add, pow_add, pow_mul, sq]; ring)
  refine card_le_mul_of_key F₁ wit3 _ _ hwit3_img fun op₁ hop₁ => ?_
  set F₂ := F₁.filter fun op => wit3 op = wit3 op₁
  -- Step A: condition on `encL` on `((B₁ \ R₁) \ Zp) ×ˢ A`!
  have hZp_sub : Zp ⊆ B₁ \ R₁ := hZp0.1.trans (hcf.subs.2.2.1.trans fun u hu => by
    rcases Finset.mem_sdiff.mp hu with ⟨h1, h2⟩
    exact Finset.mem_sdiff.mpr ⟨h1, fun h => h2 (Finset.mem_union_left _ h)⟩)
  refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ Zp) ×ˢ A) encL (fun _ => PalL) pL _
    (fun op hop p hp => hPalL_m op
      (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1
      p.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1))
      p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun op₂ hop₂ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hZp_sub,
        Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1, hZp0.2.1,
        hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable (s := F₂)]
  set F₃ := F₂.filter fun op => ∀ p ∈ ((B₁ \ R₁) \ Zp) ×ˢ A, encL op p = encL op₂ p
  -- Stage 1 recovery: ALL of `(B₁ \ R₁) × A` agrees across `F₃`!
  have hB1A_eq : ∀ x ∈ F₃, ∀ y ∈ F₃, ∀ u ∈ B₁ \ R₁, ∀ z ∈ A, x u z = y u z := by
    intro x hx y hy u hu z hz
    have hbase : ∀ w ∈ (B₁ \ R₁) \ Zp, ∀ t ∈ A, x w t = y w t := fun w hw t ht =>
      eq_of_encL (((Finset.mem_filter.mp hx).2 (w, t) (Finset.mem_product.mpr ⟨hw, ht⟩)).trans
        ((Finset.mem_filter.mp hy).2 (w, t) (Finset.mem_product.mpr ⟨hw, ht⟩)).symm)
    by_cases huZ : u ∈ Zp
    · have hx1 : x ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hy1 : y ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have hxF : x ∈ F := (Finset.mem_filter.mp hx1).1
      have hyF : y ∈ F := (Finset.mem_filter.mp hy1).1
      have hwx := (hw1 x hx1 ⟨u, huZ⟩).choose_spec
      have hwy := (hw1 y hy1 ⟨u, huZ⟩).choose_spec
      set wp := (hw1 x hx1 ⟨u, huZ⟩).choose
      have hpeq : (hw1 y hy1 ⟨u, huZ⟩).choose = wp := by
        have hwxy := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.symm
        simp only [wit3, Prod.mk.injEq] at hwxy
        have := congr_fun hwxy.1 ⟨u, huZ⟩
        simp only [dif_pos hx1, dif_pos hy1] at this; exact this.symm
      rw [hpeq] at hwy
      have hsub' : B₁c \ Zp ⊆ (B₁ \ R₁) \ Zp := fun w hw => by
        rcases Finset.mem_sdiff.mp hw with ⟨h1, h2⟩
        rcases Finset.mem_sdiff.mp h1 with ⟨hb, hrc⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,
          fun h => hrc (Finset.mem_union_left _ h)⟩, h2⟩
      have h2z : x wp.2 z = y wp.2 z := hbase wp.2 (hsub' hwx.2.1) z hz
      obtain ⟨hB1B0, _, hB1B1, _, _⟩ := hcf.agree x hxF y hyF
      have hu1B : wp.1 ∈ B₁ := Finset.sdiff_subset (Finset.sdiff_subset hwx.1)
      have hstep : x wp.1 (y wp.2 z) = y wp.1 (y wp.2 z) := by
        by_cases htA : y wp.2 z ∈ A
        · exact hbase wp.1 (hsub' hwx.1) _ htA
        · by_cases htB : y wp.2 z ∈ B₀
          · exact hB1B0 wp.1 hu1B _ htB
          · exact hB1B1 wp.1 hu1B _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htA, htB⟩)
      have hx_u : x wp.1 wp.2 = u := hwx.2.2
      have hy_u : y wp.1 wp.2 = u := hwy.2.2
      calc x u z = x (x wp.1 wp.2) z := by rw [hx_u]
        _ = x wp.1 (x wp.2 z) := (hcf.mem x hxF).1 wp.1 wp.2 z
        _ = y wp.1 (y wp.2 z) := by rw [h2z, hstep]
        _ = y u z := by rw [← (hcf.mem y hyF).1, hy_u]
    · exact hbase u (Finset.mem_sdiff.mpr ⟨hu, huZ⟩) z hz
  -- Step B: condition on `frameBdr A fr` in `B₀` (`m₁`), then on `IntKept` in `m₁ - d`!
  let IntKept := ((A \ frameBdrR fr) \ ZR) ×ˢ ((A \ frameBdrC fr) \ ZC)
  let OmitSet := ((ZR \ frameBdrR fr) ×ˢ ((A \ frameBdrC fr) \ ZC)) ∪
    ((A \ frameBdrR fr) ×ˢ (ZC \ frameBdrC fr))
  have hfr₀ := (hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
  have hbdrR_c : (frameBdrR fr).card ≤ bd := card_frameBdrR_le hfr₀
  have hbdrC_c : (frameBdrC fr).card ≤ bd := card_frameBdrC_le hfr₀
  have hkept_ge : kept ≤ IntKept.card := by
    rw [Finset.card_product]
    have h1 : a - bd - fL ≤ ((A \ frameBdrR fr) \ ZR).card := by
      have s1 := Finset.le_card_sdiff ZR (A \ frameBdrR fr)
      have s2 := Finset.le_card_sdiff (frameBdrR fr) A
      rw [hZR0.2.1, hcf.cards.2.2.2.2.2.2.2.2] at *; omega
    have h2 : a - bd - fR ≤ ((A \ frameBdrC fr) \ ZC).card := by
      have s1 := Finset.le_card_sdiff ZC (A \ frameBdrC fr)
      have s2 := Finset.le_card_sdiff (frameBdrC fr) A
      rw [hZC0.2.1, hcf.cards.2.2.2.2.2.2.2.2] at *; omega
    exact Nat.mul_le_mul h1 h2
  have homit_ge : omitA ≤ OmitSet.card := by
    have hdisj : Disjoint ((ZR \ frameBdrR fr) ×ˢ ((A \ frameBdrC fr) \ ZC))
        ((A \ frameBdrR fr) ×ˢ (ZC \ frameBdrC fr)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_product.mp h1).2).2
          (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).1
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
    have r1 : fL - bd ≤ (ZR \ frameBdrR fr).card := by
      have := Finset.le_card_sdiff (frameBdrR fr) ZR; rw [hZR0.2.1] at this; omega
    have c1 : a - bd - fR ≤ ((A \ frameBdrC fr) \ ZC).card := by
      have s1 := Finset.le_card_sdiff ZC (A \ frameBdrC fr)
      have s2 := Finset.le_card_sdiff (frameBdrC fr) A
      rw [hZC0.2.1, hcf.cards.2.2.2.2.2.2.2.2] at *; omega
    have r2 : a - bd ≤ (A \ frameBdrR fr).card := by
      have := Finset.le_card_sdiff (frameBdrR fr) A
      rw [hcf.cards.2.2.2.2.2.2.2.2] at this; omega
    have c2 : fR - bd ≤ (ZC \ frameBdrC fr).card := by
      have := Finset.le_card_sdiff (frameBdrC fr) ZC; rw [hZC0.2.1] at this; omega
    exact Nat.add_le_add (Nat.mul_le_mul r1 c1) (Nat.mul_le_mul r2 c2)
  let Bdr := frameBdr A fr
  have hBdr_sub : Bdr ⊆ A ×ˢ A := by
    have hR : frameBdrR fr ⊆ A := Finset.union_subset hfr₀.1 fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr₀.2.2.2.2.2.1 i).2.1
    have hC : frameBdrC fr ⊆ A := Finset.union_subset
      (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr₀.2.2.2.2.1 i).1)
      hfr₀.2.2.1
    exact Finset.union_subset (Finset.product_subset_product_left hR)
      (Finset.product_subset_product_right hC)
  have hpart_le : Bdr.card + IntKept.card + OmitSet.card ≤ a ^ 2 := by
    have hsub1 : Bdr ∪ IntKept ∪ OmitSet ⊆ A ×ˢ A := by
      refine Finset.union_subset (Finset.union_subset hBdr_sub ?_) ?_
      · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.sdiff_subset (Finset.sdiff_subset h1),
          Finset.sdiff_subset (Finset.sdiff_subset h2)⟩
      · intro p hp; rcases Finset.mem_union.mp hp with h | h <;>
          rcases Finset.mem_product.mp h with ⟨h1, h2⟩
        · exact Finset.mem_product.mpr ⟨hZR0.1 (Finset.sdiff_subset h1),
            Finset.sdiff_subset (Finset.sdiff_subset h2)⟩
        · exact Finset.mem_product.mpr ⟨Finset.sdiff_subset h1, hZC0.1 (Finset.sdiff_subset h2)⟩
    have hd1 : Disjoint Bdr IntKept := Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_product.mp h2 with ⟨hr, hc⟩
      rcases Finset.mem_union.mp h1 with h | h
      · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hr)).2 (Finset.mem_product.mp h).1
      · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hc)).2 (Finset.mem_product.mp h).2
    have hd2 : Disjoint (Bdr ∪ IntKept) OmitSet := Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_union.mp h1 with hb | hi
      · rcases Finset.mem_union.mp hb with hb | hb <;>
          rcases Finset.mem_union.mp h2 with ho | ho
        · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).1).2 (Finset.mem_product.mp hb).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).1).2 (Finset.mem_product.mp hb).1
        · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (Finset.mem_product.mp ho).2)).2
            (Finset.mem_product.mp hb).2
        · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp ho).2).2 (Finset.mem_product.mp hb).2
      · rcases Finset.mem_product.mp hi with ⟨hir, hic⟩
        rcases Finset.mem_union.mp h2 with ho | ho
        · exact (Finset.mem_sdiff.mp hir).2 (Finset.sdiff_subset (Finset.mem_product.mp ho).1)
        · exact (Finset.mem_sdiff.mp hic).2 (Finset.sdiff_subset (Finset.mem_product.mp ho).2)
    have hc := Finset.card_le_card hsub1
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_product (s := A) (t := A), hcf.cards.2.2.2.2.2.2.2.2, ← sq] at hc
    exact hc
  refine (card_le_pow_mul_of_restrict F₃ Bdr (fun op p => op p.1 p.2) (fun _ => B₀) P.m₁
    ((P.m₁ - P.d) ^ IntKept.card)
    (fun op hop p hp => by
      have hopF : op ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hop).1).1).1
      rcases Finset.mem_product.mp (hBdr_sub hp) with ⟨hx, hy⟩
      exact (hcf.mem op hopF).2.2.1 ▸ Finset.mem_image.mpr
        ⟨(p.1, p.2), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
    (fun _ _ => hcf.cards.1.le) fun op₃ hop₃ => ?_).trans ?_
  · have hop₃F : op₃ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hop₃).1).1).1
    let Cell : Fin N × Fin N → Finset (Fin N) := fun p => B₀.filter fun b =>
      (∀ s ∈ fr.1, op₃ s b = op₃ (op₃ s p.1) p.2) ∧
      (∀ s ∈ fr.2.1, op₃ b s = op₃ p.1 (op₃ p.2 s))
    have h3s := hcf.mem op₃ hop₃F
    rw [Finset.filter_congr_decidable (s := F₃)]
    refine (card_le_prod_of_palette _ IntKept (fun (op : Fin N → Fin N →
      Fin N) p => op p.1 p.2) Cell
      (fun _ => P.m₁ - P.d) (fun x hx y hy hag => ?_) (fun op hop p hp => ?_)
      (fun p hp => ?_)).trans (by rw [Finset.prod_const])
    · rcases Finset.mem_filter.mp hx with ⟨hx3, hxBd⟩
      rcases Finset.mem_filter.mp hy with ⟨hy3, hyBd⟩
      have hx1 : x ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).1
      have hy1 : y ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy3).1).1
      have hxF : x ∈ F := (Finset.mem_filter.mp hx1).1
      have hyF : y ∈ F := (Finset.mem_filter.mp hy1).1
      have hsx := hcf.mem x hxF; have hsy := hcf.mem y hyF
      have hbdr_eq : ∀ p ∈ Bdr, x p.1 p.2 = y p.1 p.2 := fun p hp =>
        (hxBd p hp).trans (hyBd p hp).symm
      obtain ⟨hB1B0, hB0B1, hB1B1, hAB1, hside⟩ := hcf.agree x hxF y hyF
      have hB1A := hB1A_eq x hx3 y hy3
      have hwxy := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy3).1).2.symm
      simp only [wit3, Prod.mk.injEq] at hwxy
      -- Stage 4: agree on `A × (A \ ZC)`!
      have hAnZC : ∀ u ∈ A, ∀ z ∈ A \ ZC, x u z = y u z := by
        intro u hu z hz
        have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
        have hbase : ∀ r ∈ A \ ZR, x r z = y r z := fun r hr => by
          by_cases hrB : r ∈ frameBdrR fr
          · exact hbdr_eq (r, z) (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hrB, hzA⟩))
          · by_cases hzB : z ∈ frameBdrC fr
            · exact hbdr_eq (r, z) (Finset.mem_union_right _
                (Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hr).1, hzB⟩))
            · exact hag (r, z) (Finset.mem_product.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hrB⟩,
                  (Finset.mem_sdiff.mp hr).2⟩,
                 Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzA, hzB⟩,
                  (Finset.mem_sdiff.mp hz).2⟩⟩)
        by_cases huZ : u ∈ ZR
        · have hwx := (hw2 x hx1 ⟨u, huZ⟩).choose_spec
          have hwy := (hw2 y hy1 ⟨u, huZ⟩).choose_spec
          set wp := (hw2 x hx1 ⟨u, huZ⟩).choose
          have hpeq : (hw2 y hy1 ⟨u, huZ⟩).choose = wp := by
            have := congr_fun hwxy.2.1 ⟨u, huZ⟩
            simp only [dif_pos hx1, dif_pos hy1] at this; exact this.symm
          rw [hpeq] at hwy
          rcases hwx.1 with ⟨hc1, hc2⟩ | ⟨hb1, ha2⟩
          · have h1nr : wp.1 ∈ B₁ \ R₁ := Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hc1,
              fun h => (Finset.mem_sdiff.mp hc1).2 (Finset.mem_union_left _ h)⟩
            have h2nr : wp.2 ∈ B₁ \ R₁ := Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hc2,
              fun h => (Finset.mem_sdiff.mp hc2).2 (Finset.mem_union_left _ h)⟩
            have h2z : x wp.2 z = y wp.2 z := hB1A wp.2 h2nr z hzA
            have hst : x wp.1 (y wp.2 z) = y wp.1 (y wp.2 z) := by
              by_cases htA : y wp.2 z ∈ A
              · exact hB1A wp.1 h1nr _ htA
              · by_cases htB : y wp.2 z ∈ B₀
                · exact hB1B0 wp.1 (Finset.mem_sdiff.mp h1nr).1 _ htB
                · exact hB1B1 wp.1 (Finset.mem_sdiff.mp h1nr).1 _
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr htA, htB⟩)
            have hex : x wp.1 wp.2 = u := hwx.2
            have hey : y wp.1 wp.2 = u := hwy.2
            calc x u z = x (x wp.1 wp.2) z := by rw [hex]
              _ = y (y wp.1 wp.2) z := by rw [hsx.1, h2z, hst, ← hsy.1]
              _ = y u z := by rw [hey]
          · have h2z : x wp.2 z = y wp.2 z := hbase wp.2 ha2
            have h2zB : y wp.2 z ∈ B₀ := hsy.2.2.1 ▸ Finset.mem_image.mpr
              ⟨(wp.2, z), Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp ha2).1, hzA⟩, rfl⟩
            have hex : x wp.1 wp.2 = u := hwx.2
            have hey : y wp.1 wp.2 = u := hwy.2
            calc x u z = x (x wp.1 wp.2) z := by rw [hex]
              _ = y (y wp.1 wp.2) z := by rw [hsx.1, h2z, hB1B0 wp.1 hb1 _ h2zB, ← hsy.1]
              _ = y u z := by rw [hey]
        · exact hbase u (Finset.mem_sdiff.mpr ⟨hu, huZ⟩)
      -- Stage 5: agree on ALL of `A × A`!
      refine hcf.uniq x hxF y hyF hB1A hbdr_eq fun u hu z hz => ?_
      by_cases hzZ : z ∈ ZC
      · have hwx := (hw3 x hx1 ⟨z, hzZ⟩).choose_spec
        have hwy := (hw3 y hy1 ⟨z, hzZ⟩).choose_spec
        set wp := (hw3 x hx1 ⟨z, hzZ⟩).choose
        have hpeq : (hw3 y hy1 ⟨z, hzZ⟩).choose = wp := by
          have := congr_fun hwxy.2.2 ⟨z, hzZ⟩
          simp only [dif_pos hx1, dif_pos hy1] at this; exact this.symm
        rw [hpeq] at hwy
        have hux : x u wp.2 = y u wp.2 := hAnZC u hu wp.2 hwx.2.1
        have huxB : y u wp.2 ∈ B₀ := hsy.2.2.1 ▸ Finset.mem_image.mpr
          ⟨(u, wp.2), Finset.mem_product.mpr ⟨hu, (Finset.mem_sdiff.mp hwx.2.1).1⟩, rfl⟩
        have hex : x wp.2 wp.1 = z := hwx.2.2
        have hey : y wp.2 wp.1 = z := hwy.2.2
        calc x u z = x u (x wp.2 wp.1) := by rw [hex]
          _ = y u (y wp.2 wp.1) := by rw [← hsx.1, hux, hB0B1 _ huxB wp.1 hwx.1, hsy.1]
          _ = y u z := by rw [hey]
      · exact hAnZC u hu z (Finset.mem_sdiff.mpr ⟨hz, hzZ⟩)
    · rcases Finset.mem_filter.mp hop with ⟨hop3, hopBd⟩
      have hopF : op ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hop3).1).1).1
      have hso := hcf.mem op hopF
      obtain ⟨_, _, hcell, _⟩ := ab0_eq_and_cell hso.1 h3s.1 hso.2.2.1 h3s.2.2.1
        hso.2.2.2.2.2.2.2.2.2 h3s.2.2.2.2.2.2.2.2.2 (hcf.agree op hopF op₃ hop₃F).2.2.2.2 hopBd
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact hcell p.1 (Finset.sdiff_subset (Finset.sdiff_subset h1))
        p.2 (Finset.sdiff_subset (Finset.sdiff_subset h2))
    · obtain ⟨_, _, _, hle⟩ := ab0_eq_and_cell h3s.1 h3s.1 h3s.2.2.1 h3s.2.2.1
        h3s.2.2.2.2.2.2.2.2.2 h3s.2.2.2.2.2.2.2.2.2
        (fun _ _ => rfl) (fun _ _ => rfl)
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact hcf.cards.1 ▸ hle p.1 (Finset.sdiff_subset (Finset.sdiff_subset h1))
        p.2 (Finset.sdiff_subset (Finset.sdiff_subset h2))
  · -- Monotonicity on `m₁ ^ |Bdr| * (m₁ - d) ^ |IntKept|`!
    set d₁ := IntKept.card - kept
    have hik : IntKept.card = kept + d₁ := by omega
    rw [mul_comm, hik, pow_add, mul_assoc]
    refine Nat.mul_le_mul_left ((P.m₁ - P.d) ^ kept) ?_
    calc (P.m₁ - P.d) ^ d₁ * P.m₁ ^ Bdr.card
        ≤ P.m₁ ^ d₁ * P.m₁ ^ Bdr.card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) d₁)
      _ = P.m₁ ^ (d₁ + Bdr.card) := (pow_add _ _ _).symm
      _ ≤ P.m₁ ^ (a ^ 2 - omitA - kept) := Nat.pow_le_pow_right hm1 (by omega)

/-- Fiber bound `(F1)` (`IdL`): `14 * |setIdL| ≥ q`, saves `(a / 3)` entries per row on `setIdL`. -/
lemma fiber_idL_le {N : ℕ} {P : SmallParams} {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
    (hid : ∀ op ∈ F, P.q ≤ 14 * (setIdL op A).card) :
    let a := N - P.m₁ - P.q
    let k := (P.q + 13) / 14
    let pL := P.m₁ + P.r₁ + P.wL + 1
    F.card ≤ 2 ^ P.q * 2 ^ (k * a) * pL ^ ((P.q - P.r₁) * a - k * (a / 3)) * P.m₁ ^ (a ^ 2) := by
  classical
  intro a k pL
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀
  have hsel : ∀ op ∈ F, ∃ U ⊆ B₁ \ R₁, U.card = k ∧
      ∀ u ∈ U, a / 3 ≤ (A.filter fun x => op u x = x).card := fun op hop => by
    have hk : k ≤ (setIdL op A).card := by have := hid op hop; omega
    obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hk
    have hs := hcf.mem op hop
    refine ⟨U, hU.trans ((Finset.filter_subset _ _).trans fun u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨h1, h2⟩
      exact Finset.mem_sdiff.mpr ⟨by simpa [remB1, hs.2.2.1, B₁] using h1,
        fun h => h2 (Finset.mem_union_left _ (hs.2.2.2.1.symm ▸ h))⟩), hUc,
      fun u hu => by simpa [hcf.cards.2.2.2.2.2.2.2.2] using (Finset.mem_filter.mp (hU hu)).2⟩
  let Uof := fun op => if h : op ∈ F then (hsel op h).choose else ∅
  rw [mul_assoc (2 ^ P.q), mul_assoc (2 ^ P.q)]
  refine card_le_mul_of_key F Uof (2 ^ P.q) _
    ((card_image_subset_le F B₁ Uof fun op hop => by
      dsimp only [Uof]; rw [dif_pos hop]
      exact (hsel op hop).choose_spec.1.trans Finset.sdiff_subset).trans
      (by rw [hcf.cards.2.1]))
    fun op₀ hop₀ => ?_
  set U₀ := (hsel op₀ hop₀).choose
  have hU0 := (hsel op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => Uof op = U₀
  -- Split `U₀ ×ˢ A` (`≥ k * (a / 3)` entries equal `none`!) + `((B₁ \ R₁) \ U₀) ×ˢ A`!
  have hsplit_img : (F₁.image fun op (p : {p // p ∈ U₀ ×ˢ A}) => encL op p.1).card ≤
      2 ^ (k * a) * pL ^ (k * a - k * (a / 3)) := by
    have hka : (U₀ ×ˢ A).card = k * a := by
      rw [Finset.card_product, hU0.2.1, hcf.cards.2.2.2.2.2.2.2.2]
    have h := card_image_split_palette_le F₁ (U₀ ×ˢ A) encL
      (fun _ => PalL) (fun _ => {none}) pL 1 (k * (a / 3))
      (by dsimp [pL]; omega)
      (by rw [hka]; exact Nat.mul_le_mul_left k (Nat.div_le_self a 3))
      (fun op hop => by
        rcases Finset.mem_filter.mp hop with ⟨hopF, hUeq⟩
        have heq : (hsel op hopF).choose = U₀ := by simpa [Uof, dif_pos hopF] using hUeq
        let J := (U₀ ×ˢ A).filter fun p => op p.1 p.2 = p.2
        have hJc : k * (a / 3) ≤ J.card := by
          have hJeq : J = U₀.biUnion fun u => (A.filter fun x => op u x = x).map
              ⟨fun x => (u, x), fun _ _ h => (Prod.mk.inj h).2⟩ := by
            ext ⟨u, x⟩
            simp only [J, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
              Finset.mem_map]
            constructor
            · rintro ⟨⟨hu, hx⟩, he⟩; exact ⟨u, hu, x, ⟨hx, he⟩, rfl⟩
            · rintro ⟨u', hu', x', ⟨hx', he'⟩, hmk⟩
              rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩; exact ⟨⟨hu', hx'⟩, he'⟩
          rw [hJeq, Finset.card_biUnion fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2
            => by
            simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, e⟩
            exact hne (Prod.mk.inj e.symm).1]
          calc k * (a / 3) = ∑ _u ∈ U₀, (a / 3) := by rw [Finset.sum_const, smul_eq_mul, hU0.2.1]
            _ ≤ ∑ u ∈ U₀, _ := Finset.sum_le_sum fun u hu => by
                rw [Finset.card_map]
                exact (hsel op hopF).choose_spec.2.2 u (heq.symm ▸ hu)
        exact ⟨J, Finset.filter_subset _ _, hJc,
          fun p hp => by simp [encL, (Finset.mem_filter.mp hp).2],
          fun p hp hnot => by
            rcases Finset.mem_product.mp hp with ⟨hu, hx⟩
            have _ := hnot
            exact hPalL_m op hopF p.1 (Finset.mem_sdiff.mp (hU0.1 hu)).1 p.2 hx⟩)
      (fun _ _ => hPalL_c) (fun _ _ => by simp)
    simpa [hka] using h
  have hku : k ≤ P.q - P.r₁ := by
    have := Finset.card_le_card hU0.1
    rwa [hU0.2.1, Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1] at this
  have hexp : (k * a - k * (a / 3)) + (P.q - P.r₁ - k) * a = (P.q - P.r₁) * a - k * (a / 3) := by
    have h1 : k * (a / 3) ≤ k * a := Nat.mul_le_mul_left k (Nat.div_le_self a 3)
    have h2 : k * a + (P.q - P.r₁ - k) * a = (P.q - P.r₁) * a := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hku]
    omega
  refine le_trans ?_ (le_of_eq (show
    (2 ^ (k * a) * pL ^ (k * a - k * (a / 3))) *
      (pL ^ ((P.q - P.r₁ - k) * a) * P.m₁ ^ (a ^ 2)) = _ by
    rw [← hexp, pow_add]; ring))
  have hF1_eq : (F.filter fun op => Uof op = Uof op₀) = F₁ :=
    Finset.filter_congr fun _ _ => by dsimp only [Uof]; rw [dif_pos hop₀]
  rw [hF1_eq]
  refine card_le_mul_of_key F₁ (fun op (p : {p // p ∈ U₀ ×ˢ A}) => encL op p.1) _ _
    hsplit_img fun op₁ hop₁ => ?_
  set F₂ := F₁.filter fun op =>
    (fun p : {p // p ∈ U₀ ×ˢ A} => encL op p.1) = fun p => encL op₁ p.1
  refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ U₀) ×ˢ A) encL (fun _ => PalL) pL
    (P.m₁ ^ (a ^ 2))
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1
      p.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1))
      p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun op₂ _ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hU0.1,
        Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1, hU0.2.1,
        hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable]
  refine card_blockII_trivial_le hcf
    (fun op h => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1)
    fun x hx y hy u hu z hz => ?_
  by_cases huU : u ∈ U₀
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    exact eq_of_encL (congr_fun (h1.trans h2.symm) ⟨(u, z), Finset.mem_product.mpr ⟨huU, hz⟩⟩)
  · have hp : (u, z) ∈ ((B₁ \ R₁) \ U₀) ×ˢ A :=
      Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huU⟩, hz⟩
    exact eq_of_encL (((Finset.mem_filter.mp hx).2 _ hp).trans
      ((Finset.mem_filter.mp hy).2 _ hp).symm)

/-- Fiber bound `(F2)` (`LowL`): `14 * |setLowL| ≥ q`, restricts `≥ k * (a / 3)` entries to
`R₁ ∪ WL` (palette `r₁ + wL + 1`). -/
lemma fiber_lowL_le {N : ℕ} {P : SmallParams} {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
    (hlow : ∀ op ∈ F, P.q ≤ 14 * (setLowL op A).card) :
    let a := N - P.m₁ - P.q
    let k := (P.q + 13) / 14
    let pL := P.m₁ + P.r₁ + P.wL + 1
    F.card ≤ 2 ^ P.q * 2 ^ (k * a) * (P.r₁ + P.wL + 1) ^ (k * (a / 3)) *
      pL ^ ((P.q - P.r₁) * a - k * (a / 3)) * P.m₁ ^ (a ^ 2) := by
  classical
  intro a k pL
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  let PalQ : Finset (Option (Fin N)) := insert none ((R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  have hPalQ_c : PalQ.card ≤ P.r₁ + P.wL + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have c1 := Finset.card_image_le (f := (some : Fin N → Option (Fin N))) (s := R₁ ∪ WL)
    have u1 := Finset.card_union_le R₁ WL
    have hc := hcf.cards; omega
  set B₁ := Aᶜ \ B₀
  have hsel : ∀ op ∈ F, ∃ U ⊆ B₁ \ R₁, U.card = k ∧
      ∀ u ∈ U, a / 3 ≤ (A.filter fun x => op u x ∈ R₁ ∪ WL).card := fun op hop => by
    have hk : k ≤ (setLowL op A).card := by have := hlow op hop; omega
    obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hk
    have hs := hcf.mem op hop
    refine ⟨U, hU.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans fun u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨h1, h2⟩
      exact Finset.mem_sdiff.mpr ⟨by simpa [remB1, hs.2.2.1, B₁] using h1,
        fun h => h2 (Finset.mem_union_left _ (hs.2.2.2.1.symm ▸ h))⟩)), hUc,
      fun u hu => by
        simpa [hcf.cards.2.2.2.2.2.2.2.2, hs.2.2.2.1, hs.2.2.2.2.2.2.1] using
          (Finset.mem_filter.mp (hU hu)).2⟩
  let Uof := fun op => if h : op ∈ F then (hsel op h).choose else ∅
  rw [mul_assoc (2 ^ P.q), mul_assoc (2 ^ P.q), mul_assoc (2 ^ P.q)]
  refine card_le_mul_of_key F Uof (2 ^ P.q) _
    ((card_image_subset_le F B₁ Uof fun op hop => by
      dsimp only [Uof]; rw [dif_pos hop]
      exact (hsel op hop).choose_spec.1.trans Finset.sdiff_subset).trans
      (by rw [hcf.cards.2.1]))
    fun op₀ hop₀ => ?_
  set U₀ := (hsel op₀ hop₀).choose
  have hU0 := (hsel op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => Uof op = U₀
  have hka : (U₀ ×ˢ A).card = k * a := by
    rw [Finset.card_product, hU0.2.1, hcf.cards.2.2.2.2.2.2.2.2]
  have hsplit_img : (F₁.image fun op (p : {p // p ∈ U₀ ×ˢ A}) => encL op p.1).card ≤
      2 ^ (k * a) * ((P.r₁ + P.wL + 1) ^ (k * (a / 3)) * pL ^ (k * a - k * (a / 3))) := by
    have h := card_image_split_palette_le F₁ (U₀ ×ˢ A) encL
      (fun _ => PalL) (fun _ => PalQ) pL (P.r₁ + P.wL + 1) (k * (a / 3))
      (by dsimp [pL]; omega)
      (by rw [hka]; exact Nat.mul_le_mul_left k (Nat.div_le_self a 3))
      (fun op hop => by
        rcases Finset.mem_filter.mp hop with ⟨hopF, hUeq⟩
        have heq : (hsel op hopF).choose = U₀ := by simpa [Uof, dif_pos hopF] using hUeq
        let J := (U₀ ×ˢ A).filter fun p => op p.1 p.2 ∈ R₁ ∪ WL
        have hJc : k * (a / 3) ≤ J.card := by
          have hJeq : J = U₀.biUnion fun u => (A.filter fun x => op u x ∈ R₁ ∪ WL).map
              ⟨fun x => (u, x), fun _ _ h => (Prod.mk.inj h).2⟩ := by
            ext ⟨u, x⟩
            simp only [J, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
              Finset.mem_map]
            constructor
            · rintro ⟨⟨hu, hx⟩, he⟩; exact ⟨u, hu, x, ⟨hx, he⟩, rfl⟩
            · rintro ⟨u', hu', x', ⟨hx', he'⟩, hmk⟩
              rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩; exact ⟨⟨hu', hx'⟩, he'⟩
          rw [hJeq, Finset.card_biUnion fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2
            => by
            simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, e⟩
            exact hne (Prod.mk.inj e.symm).1]
          calc k * (a / 3) = ∑ _u ∈ U₀, (a / 3) := by rw [Finset.sum_const, smul_eq_mul, hU0.2.1]
            _ ≤ ∑ u ∈ U₀, _ := Finset.sum_le_sum fun u hu => by
                rw [Finset.card_map]; exact (hsel op hopF).choose_spec.2.2 u (heq.symm ▸ hu)
        exact ⟨J, Finset.filter_subset _ _, hJc,
          fun p hp => by
            dsimp [encL, PalQ]; split_ifs
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mp
              hp).2),
          fun p hp hnot => by
            rcases Finset.mem_product.mp hp with ⟨hu, hx⟩
            have _ := hnot
            exact hPalL_m op hopF p.1 (Finset.mem_sdiff.mp (hU0.1 hu)).1 p.2 hx⟩)
      (fun _ _ => hPalL_c) (fun _ _ => hPalQ_c)
    simpa [hka] using h
  have hku : k ≤ P.q - P.r₁ := by
    have := Finset.card_le_card hU0.1
    rwa [hU0.2.1, Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1] at this
  have hexp : (k * a - k * (a / 3)) + (P.q - P.r₁ - k) * a = (P.q - P.r₁) * a - k * (a / 3) := by
    have h1 : k * (a / 3) ≤ k * a := Nat.mul_le_mul_left k (Nat.div_le_self a 3)
    have h2 : k * a + (P.q - P.r₁ - k) * a = (P.q - P.r₁) * a := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hku]
    omega
  refine le_trans ?_ (le_of_eq (show
    (2 ^ (k * a) * ((P.r₁ + P.wL + 1) ^ (k * (a / 3)) * pL ^ (k * a - k * (a / 3)))) *
      (pL ^ ((P.q - P.r₁ - k) * a) * P.m₁ ^ (a ^ 2)) = _ by
    rw [← hexp, pow_add]; ring))
  have hF1_eq : (F.filter fun op => Uof op = Uof op₀) = F₁ :=
    Finset.filter_congr fun _ _ => by dsimp only [Uof]; rw [dif_pos hop₀]
  rw [hF1_eq]
  refine card_le_mul_of_key F₁ (fun op (p : {p // p ∈ U₀ ×ˢ A}) => encL op p.1) _ _
    hsplit_img fun op₁ _ => ?_
  set F₂ := F₁.filter fun op =>
    (fun p : {p // p ∈ U₀ ×ˢ A} => encL op p.1) = fun p => encL op₁ p.1
  refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ U₀) ×ˢ A) encL (fun _ => PalL) pL
    (P.m₁ ^ (a ^ 2))
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1
      p.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1))
      p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun _ _ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hU0.1,
        Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1, hU0.2.1,
        hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable]
  refine card_blockII_trivial_le hcf
    (fun op h => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1)
    fun x hx y hy u hu z hz => ?_
  by_cases huU : u ∈ U₀
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    exact eq_of_encL (congr_fun (h1.trans h2.symm) ⟨(u, z), Finset.mem_product.mpr ⟨huU, hz⟩⟩)
  · have hp : (u, z) ∈ ((B₁ \ R₁) \ U₀) ×ˢ A :=
      Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huU⟩, hz⟩
    exact eq_of_encL (((Finset.mem_filter.mp hx).2 _ hp).trans
      ((Finset.mem_filter.mp hy).2 _ hp).symm)

/-- Fiber bound `(F3)` (`R2s`): `14 * |setR2s| ≥ q`, saves `z₀ * (a / 3)` entries on `(B₁\R₁)×A`. -/
lemma fiber_r2s_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (ha3 : 3 ≤ N - P.m₁ - P.q)
    {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
    (hr2s : ∀ op ∈ F, P.q ≤ 14 * (setR2s op A).card) :
    let a := N - P.m₁ - P.q
    let z₀ := ((P.q + 13) / 14 + 2) / 3
    let pL := P.m₁ + P.r₁ + P.wL + 1
    F.card ≤ 2 ^ P.q * N ^ z₀ * pL ^ ((P.q - P.r₁) * a - z₀ * (a / 3)) * P.m₁ ^ (a ^ 2) := by
  classical
  intro a z₀ pL
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀
  have hsel : ∀ op ∈ F, ∃ Z ⊆ B₁ \ R₁, Z.card = z₀ ∧
      ∀ v ∈ Z, ∃ u ∈ (B₁ \ R₁) \ Z, op v u = v ∧
        a / 3 ≤ (A.filter fun x => op u x ∈ B₀).card := fun op hop => by
    have hs := hcf.mem op hop
    have hbd_sub : setB1d op A ⊆ B₁ \ R₁ := Finset.sdiff_subset.trans fun u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨h1, h2⟩
      exact Finset.mem_sdiff.mpr ⟨by simpa [remB1, hs.2.2.1, B₁] using h1,
        fun h => h2 (Finset.mem_union_left _ (hs.2.2.2.1.symm ▸ h))⟩
    have hw : ∀ v ∈ setR2s op A, ∃ u, u ∈ setB1d op A ∧ u ≠ v ∧ op v u = v :=
      fun v hv => (Finset.mem_filter.mp hv).2
    let f : Fin N → Fin N := fun v => if hv : v ∈ setR2s op A then (hw v hv).choose else v
    obtain ⟨Z', hZ'sub, hZ'c, hZ'i⟩ := exists_indep_one_ceil f (setR2s op A) fun v hv => by
      have heq : f v = (hw v hv).choose := dif_pos hv
      exact heq ▸ (hw v hv).choose_spec.2.1
    have hzle : z₀ ≤ Z'.card := by have := hr2s op hop; omega
    obtain ⟨Z, hZZ', hZc⟩ := Finset.exists_subset_card_eq hzle
    refine ⟨Z, (hZZ'.trans hZ'sub).trans ((Finset.filter_subset _ _).trans
      (Finset.sdiff_subset.trans hbd_sub)), hZc, fun v hv => ?_⟩
    have hvS := hZ'sub (hZZ' hv)
    have hsp := (hw v hvS).choose_spec
    have hi : (hw v hvS).choose ∉ Z := fun h =>
      hZ'i v (hZZ' hv) (by rw [show f v = (hw v hvS).choose from dif_pos hvS]; exact hZZ' h)
    refine ⟨(hw v hvS).choose, Finset.mem_sdiff.mpr ⟨hbd_sub hsp.1, hi⟩, hsp.2.2, ?_⟩
    have hge := card_toB0_ge (hcf.cards.2.2.2.2.2.2.2.2.symm ▸ ha3) hsp.1
    rwa [hcf.cards.2.2.2.2.2.2.2.2, hs.2.2.1] at hge
  let Zof := fun op => if h : op ∈ F then (hsel op h).choose else ∅
  rw [mul_assoc (2 ^ P.q), mul_assoc (2 ^ P.q)]
  refine card_le_mul_of_key F Zof (2 ^ P.q) _
    ((card_image_subset_le F B₁ Zof fun op hop => by
      dsimp only [Zof]; rw [dif_pos hop]
      exact (hsel op hop).choose_spec.1.trans Finset.sdiff_subset).trans
      (by rw [hcf.cards.2.1]))
    fun op₀ hop₀ => ?_
  set Z := (hsel op₀ hop₀).choose
  have hZ0 := (hsel op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => Zof op = Z
  have hwit : ∀ op ∈ F₁, ∀ v : {v // v ∈ Z},
      ∃ u ∈ (B₁ \ R₁) \ Z, op v.1 u = v.1 ∧ a / 3 ≤ (A.filter fun x => op u x ∈ B₀).card := by
    intro op hop v
    rcases Finset.mem_filter.mp hop with ⟨hopF, hZeq⟩
    have heq : (hsel op hopF).choose = Z := by simpa [Zof, dif_pos hopF] using hZeq
    have hsp := (hsel op hopF).choose_spec; rw [heq] at hsp; exact hsp.2.2 v.1 v.2
  let uOf : (Fin N → Fin N → Fin N) → ({v // v ∈ Z} → Fin N) := fun op v =>
    if h : op ∈ F₁ then (hwit op h v).choose else ⟨0, hN⟩
  rw [mul_assoc]
  have hF1_eq : (F.filter fun op => Zof op = Zof op₀) = F₁ :=
    Finset.filter_congr fun _ _ => by dsimp only [Zof]; rw [dif_pos hop₀]
  rw [hF1_eq]
  refine card_le_mul_of_key F₁ uOf (N ^ z₀) _
    ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, hZ0.2.1])) fun op₁ _ => ?_
  set F₂ := F₁.filter fun op => uOf op = uOf op₁
  have hzu : z₀ ≤ P.q - P.r₁ := by
    have := Finset.card_le_card hZ0.1
    rwa [hZ0.2.1, Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1] at this
  have hexp : (P.q - P.r₁ - z₀) * a + z₀ * (a - a / 3) = (P.q - P.r₁) * a - z₀ * (a / 3) := by
    have h1 : z₀ * (a - a / 3) = z₀ * a - z₀ * (a / 3) := Nat.mul_sub _ _ _
    have h2 : z₀ * (a / 3) ≤ z₀ * a := Nat.mul_le_mul_left z₀ (Nat.div_le_self a 3)
    have h3 : (P.q - P.r₁ - z₀) * a + z₀ * a = (P.q - P.r₁) * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hzu]
    omega
  rw [← hexp, pow_add, mul_assoc]
  refine (card_le_pow_mul_of_restrict F₂ (((B₁ \ R₁) \ Z) ×ˢ A) encL (fun _ => PalL) pL _
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1
      p.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1))
      p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun op₂ hop₂ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hZ0.1,
        Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1, hZ0.2.1,
        hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable (s := F₂)]
  set F₃ := F₂.filter fun op => ∀ p ∈ ((B₁ \ R₁) \ Z) ×ˢ A, encL op p = encL op₂ p
  have hop₂1 : op₂ ∈ F₁ := (Finset.mem_filter.mp hop₂).1
  let Irem : Finset (Fin N × Fin N) := Z.attach.biUnion fun v =>
    (A.filter fun x => op₂ (uOf op₂ v) x ∉ B₀).map
      ⟨fun x => (v.1, x), fun _ _ h => (Prod.mk.inj h).2⟩
  have hIrem_c : Irem.card ≤ z₀ * (a - a / 3) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ v ∈ Z.attach, _ ≤ ∑ _v ∈ Z.attach, (a - a / 3) := Finset.sum_le_sum fun v _ => by
          rw [Finset.card_map]
          have hadd := Finset.card_filter_add_card_filter_not (s := A)
            (fun x => op₂ (uOf op₂ v) x ∈ B₀)
          have hge : a / 3 ≤ (A.filter fun x => op₂ (uOf op₂ v) x ∈ B₀).card := by
            have := (hwit op₂ hop₂1 v).choose_spec.2.2
            simpa [uOf, dif_pos hop₂1] using this
          rw [hcf.cards.2.2.2.2.2.2.2.2] at hadd; omega
      _ = z₀ * (a - a / 3) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_attach, hZ0.2.1]
  refine (card_le_pow_mul_of_restrict F₃ Irem encL (fun _ => PalL) pL (P.m₁ ^ (a ^ 2))
    (fun op hop p hp => by
      simp only [Irem, Finset.mem_biUnion, Finset.mem_map] at hp
      rcases hp with ⟨v, _, x, hx, rfl⟩
      exact hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hop).1).1).1 v.1 (Finset.mem_sdiff.mp (hZ0.1 v.2)).1 x
          (Finset.mem_filter.mp hx).1)
    (fun _ _ => hPalL_c) fun _ _ => ?_).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [pL]; omega) hIrem_c))
  rw [Finset.filter_congr_decidable]
  refine card_blockII_trivial_le hcf
    (fun op h => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp h).1).1).1).1)
    fun x hx y hy v hv z hz => ?_
  rcases Finset.mem_filter.mp hx with ⟨hx3, hxI⟩
  rcases Finset.mem_filter.mp hy with ⟨hy3, hyI⟩
  by_cases hvZ : v ∈ Z
  · have hx1 : x ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).1
    have hy1 : y ∈ F₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy3).1).1
    set u := uOf op₂ ⟨v, hvZ⟩
    have hu_mem : u ∈ (B₁ \ R₁) \ Z := by
      simpa [u, uOf, dif_pos hop₂1] using (hwit op₂ hop₂1 ⟨v, hvZ⟩).choose_spec.1
    have hux : x u z = op₂ u z := eq_of_encL
      ((Finset.mem_filter.mp hx3).2 (u, z) (Finset.mem_product.mpr ⟨hu_mem, hz⟩))
    have huy : y u z = op₂ u z := eq_of_encL
      ((Finset.mem_filter.mp hy3).2 (u, z) (Finset.mem_product.mpr ⟨hu_mem, hz⟩))
    by_cases hB : op₂ u z ∈ B₀
    · have hxu : (hwit x hx1 ⟨v, hvZ⟩).choose = u := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).2
        have h2 := (Finset.mem_filter.mp hop₂).2
        have := congr_fun (h1.trans h2.symm) ⟨v, hvZ⟩
        simp only [uOf, dif_pos hx1] at this; exact this
      have hyu : (hwit y hy1 ⟨v, hvZ⟩).choose = u := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy3).1).2
        have h2 := (Finset.mem_filter.mp hop₂).2
        have := congr_fun (h1.trans h2.symm) ⟨v, hvZ⟩
        simp only [uOf, dif_pos hy1] at this; exact this
      have hxvu : x v u = v := hxu ▸ (hwit x hx1 ⟨v, hvZ⟩).choose_spec.2.1
      have hyvu : y v u = v := hyu ▸ (hwit y hy1 ⟨v, hvZ⟩).choose_spec.2.1
      have hxF := (Finset.mem_filter.mp hx1).1; have hyF := (Finset.mem_filter.mp hy1).1
      calc x v z = x (x v u) z := by rw [hxvu]
        _ = y (y v u) z := by
            rw [(hcf.mem x hxF).1, hux,
              (hcf.agree x hxF y hyF).1 v (Finset.mem_sdiff.mp hv).1 _ hB,
              ← huy, ← (hcf.mem y hyF).1]
        _ = y v z := by rw [hyvu]
    · have hp : (v, z) ∈ Irem := Finset.mem_biUnion.mpr ⟨⟨v, hvZ⟩, Finset.mem_attach _ _,
        Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hB⟩, rfl⟩⟩
      exact eq_of_encL ((hxI _ hp).trans (hyI _ hp).symm)
  · have hp : (v, z) ∈ ((B₁ \ R₁) \ Z) ×ˢ A :=
      Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvZ⟩, hz⟩
    exact eq_of_encL (((Finset.mem_filter.mp hx3).2 _ hp).trans
      ((Finset.mem_filter.mp hy3).2 _ hp).symm)

/-- Fiber bound `(F4)` (`El`): `14 * |setEl| ≥ q` and all `u ∈ setB1d` fix `≤ m₁ / Mth` of `B₀`. -/
lemma fiber_el_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams}
    {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
    (hel : ∀ op ∈ F, P.q ≤ 14 * (setEl op A).card ∧
      ∀ u ∈ setB1d op A, (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth) :
    let a := N - P.m₁ - P.q
    let k := (P.q + 13) / 14
    let pL := P.m₁ + P.r₁ + P.wL + 1
    F.card ≤ 2 ^ P.q * N ^ k * (P.m₁ / Mth + P.r₁ + P.wL + 1) ^ (k * a) *
      pL ^ ((P.q - P.r₁ - k) * a) * P.m₁ ^ (a ^ 2) := by
  classical
  intro a k pL
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀
  have hsel : ∀ op ∈ F, ∃ E ⊆ B₁ \ R₁, E.card = k ∧
      ∀ v ∈ E, ∃ u ∈ B₁, op u v = v ∧ (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth := by
    intro op hop
    have hs := hcf.mem op hop
    obtain ⟨E, hE, hEc⟩ := Finset.exists_subset_card_eq (show k ≤ (setEl op A).card by
      have := (hel op hop).1; omega)
    refine ⟨E, hE.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans
      (Finset.sdiff_subset.trans fun u hu => by
        rcases Finset.mem_sdiff.mp hu with ⟨h1, h2⟩
        exact Finset.mem_sdiff.mpr ⟨by simpa [remB1, hs.2.2.1, B₁] using h1,
          fun h => h2 (Finset.mem_union_left _ (hs.2.2.2.1.symm ▸ h))⟩))), hEc, fun v hv => ?_⟩
    rcases (Finset.mem_filter.mp (hE hv)).2 with ⟨u, hu, huv⟩
    exact ⟨u, by simpa [remB1, hs.2.2.1, B₁] using Finset.sdiff_subset (Finset.sdiff_subset hu),
      huv, (hel op hop).2 u hu⟩
  let Eof := fun op => if h : op ∈ F then (hsel op h).choose else ∅
  rw [mul_assoc (2 ^ P.q), mul_assoc (2 ^ P.q), mul_assoc (2 ^ P.q)]
  refine card_le_mul_of_key F Eof (2 ^ P.q) _
    ((card_image_subset_le F B₁ Eof fun op hop => by
      dsimp only [Eof]; rw [dif_pos hop]
      exact (hsel op hop).choose_spec.1.trans Finset.sdiff_subset).trans
      (by rw [hcf.cards.2.1]))
    fun op₀ hop₀ => ?_
  set E := (hsel op₀ hop₀).choose
  have hE0 := (hsel op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => Eof op = E
  have hwit : ∀ op ∈ F₁, ∀ v : {v // v ∈ E},
      ∃ u ∈ B₁, op u v.1 = v.1 ∧ (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth := by
    intro op hop v
    rcases Finset.mem_filter.mp hop with ⟨hopF, hEeq⟩
    have heq : (hsel op hopF).choose = E := by simpa [Eof, dif_pos hopF] using hEeq
    exact (hsel op hopF).choose_spec.2.2 v.1 (heq.symm ▸ v.2)
  let uOf : (Fin N → Fin N → Fin N) → ({v // v ∈ E} → Fin N) := fun op v =>
    if h : op ∈ F₁ then (hwit op h v).choose else ⟨0, hN⟩
  rw [mul_assoc (N ^ k), mul_assoc (N ^ k)]
  have hF1_eq : (F.filter fun op => Eof op = Eof op₀) = F₁ :=
    Finset.filter_congr fun _ _ => by dsimp only [Eof]; rw [dif_pos hop₀]
  rw [hF1_eq]
  refine card_le_mul_of_key F₁ uOf (N ^ k) _
    ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, hE0.2.1])) fun op₁ hop₁ => ?_
  set F₂ := F₁.filter fun op => uOf op = uOf op₁
  let PalE : Fin N × Fin N → Finset (Option (Fin N)) := fun p =>
    if hv : p.1 ∈ E then
      insert none (((B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hv⟩) b = b) ∪ R₁ ∪ WL).image some)
    else PalL
  have hPalE_c : ∀ p ∈ E ×ˢ A, (PalE p).card ≤ P.m₁ / Mth + P.r₁ + P.wL + 1 := fun p hp => by
    have hv := (Finset.mem_product.mp hp).1
    simp only [PalE, dif_pos hv]
    refine (Finset.card_insert_le _ _).trans ?_
    have c1 := Finset.card_image_le (f := (some : Fin N → Option (Fin N)))
      (s := (B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hv⟩) b = b) ∪ R₁ ∪ WL)
    have u1 := Finset.card_union_le ((B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hv⟩) b = b) ∪ R₁) WL
    have u2 := Finset.card_union_le (B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hv⟩) b = b) R₁
    have hfx : (B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hv⟩) b = b).card ≤ P.m₁ / Mth := by
      simpa [uOf, dif_pos hop₁] using (hwit op₁ hop₁ ⟨p.1, hv⟩).choose_spec.2.2
    have hc := hcf.cards; omega
  rw [mul_assoc]
  refine (card_le_pow_mul_of_restrict F₂ (E ×ˢ A) encL PalE _ _
    (fun op hop p hp => by
      rcases Finset.mem_filter.mp hop with ⟨hop1, hu⟩
      have hopF := (Finset.mem_filter.mp hop1).1
      rcases Finset.mem_product.mp hp with ⟨hv, hx⟩
      simp only [PalE, dif_pos hv]
      have hm := hPalL_m op hopF p.1 (Finset.mem_sdiff.mp (hE0.1 hv)).1 p.2 hx
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_image.mp h with ⟨w, hw, heqw⟩
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, ?_, heqw⟩)
        have hws : op p.1 p.2 = w := by
          dsimp [encL] at heqw; split_ifs at heqw; exact Option.some.inj heqw.symm
        simp only [Finset.mem_union] at hw ⊢
        rcases hw with (hB | hR) | hW
        · left; left; refine Finset.mem_filter.mpr ⟨hB, ?_⟩
          set u := uOf op₁ ⟨p.1, hv⟩
          have hueq : (hwit op hop1 ⟨p.1, hv⟩).choose = u := by
            have := congr_fun hu ⟨p.1, hv⟩; simp only [uOf, dif_pos hop1] at this; exact this
          have hsp := (hwit op hop1 ⟨p.1, hv⟩).choose_spec
          rw [hueq] at hsp
          rw [← (hcf.agree op hopF op₁ (Finset.mem_filter.mp hop₁).1).1 u hsp.1 w hB,
            ← hws, ← (hcf.mem op hopF).1, hsp.2.1]
        · exact Or.inl (Or.inr hR)
        · exact Or.inr hW)
    hPalE_c fun op₂ _ => ?_).trans
    (by rw [Finset.card_product, hE0.2.1, hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable (s := F₂)]
  set F₃ := F₂.filter fun op => ∀ p ∈ E ×ˢ A, encL op p = encL op₂ p
  refine (card_le_pow_mul_of_restrict F₃ (((B₁ \ R₁) \ E) ×ˢ A) encL (fun _ => PalL) pL
    (P.m₁ ^ (a ^ 2))
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hop).1).1).1
      p.1 (Finset.sdiff_subset (Finset.sdiff_subset (Finset.mem_product.mp hp).1))
      p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun _ _ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hE0.1,
        Finset.card_sdiff_of_subset hcf.subs.1, hcf.cards.2.1, hcf.cards.2.2.1, hE0.2.1,
        hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable]
  refine card_blockII_trivial_le hcf
    (fun op h => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp h).1).1).1).1)
    fun x hx y hy u hu z hz => ?_
  by_cases huE : u ∈ E
  · have hp : (u, z) ∈ E ×ˢ A := Finset.mem_product.mpr ⟨huE, hz⟩
    exact eq_of_encL (((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 _ hp).trans
      ((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 _ hp).symm)
  · have hp : (u, z) ∈ ((B₁ \ R₁) \ E) ×ˢ A :=
      Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huE⟩, hz⟩
    exact eq_of_encL (((Finset.mem_filter.mp hx).2 _ hp).trans
      ((Finset.mem_filter.mp hy).2 _ hp).symm)

/-- Fiber bound `(F5)` (`SL`): `14 * |setSL| ≥ q` and all `u ∈ setB1d` fix `≤ m₁ / Mth` of `B₀`. -/
lemma fiber_sL_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (_hm1 : 1 ≤ P.m₁)
    {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
    (hsL : ∀ op ∈ F, P.q ≤ 14 * (setSL op A).card ∧
      ∀ u ∈ setB1d op A, (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth) :
    let a := N - P.m₁ - P.q
    let s₀ := (P.q + 13) / 14
    let ts := s₀ * a
    let pL := P.m₁ + P.r₁ + P.wL + 1
    F.card ≤ N ^ s₀ * N ^ s₀ * pL ^ ((P.q - P.r₁) * a) *
      (max 1 (P.m₁ / Mth)) ^ ts * P.m₁ ^ (a ^ 2 - ts) := by
  classical
  intro a s₀ ts pL
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀
  have hsel : ∀ op ∈ F, ∃ Y ⊆ A, Y.card = s₀ ∧
      ∀ y ∈ Y, ∃ u ∈ B₁, op u y = y ∧ (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth := by
    intro op hop
    have hs := hcf.mem op hop
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (show s₀ ≤ (setSL op A).card by
      have := (hsL op hop).1; omega)
    refine ⟨Y, hY.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset), hYc, fun y hy => ?_⟩
    rcases (Finset.mem_filter.mp (hY hy)).2 with ⟨u, hu, huy⟩
    exact ⟨u, by simpa [remB1, hs.2.2.1, B₁] using Finset.sdiff_subset (Finset.sdiff_subset hu),
      huy, (hsL op hop).2 u hu⟩
  let Yof := fun op => if h : op ∈ F then (hsel op h).choose else ∅
  rw [mul_assoc (N ^ s₀), mul_assoc (N ^ s₀), mul_assoc (N ^ s₀)]
  refine card_le_mul_of_key F Yof (N ^ s₀) _
    (card_image_card_eq_le F Yof s₀ fun op hop => by
      dsimp only [Yof]; rw [dif_pos hop]; exact (hsel op hop).choose_spec.2.1)
    fun op₀ hop₀ => ?_
  set Y := (hsel op₀ hop₀).choose
  have hY0 := (hsel op₀ hop₀).choose_spec
  set F₁ := F.filter fun op => Yof op = Y
  have hwit : ∀ op ∈ F₁, ∀ y : {y // y ∈ Y},
      ∃ u ∈ B₁, op u y.1 = y.1 ∧ (B₀.filter fun b => op u b = b).card ≤ P.m₁ / Mth := by
    intro op hop y
    rcases Finset.mem_filter.mp hop with ⟨hopF, hYeq⟩
    have heq : (hsel op hopF).choose = Y := by simpa [Yof, dif_pos hopF] using hYeq
    exact (hsel op hopF).choose_spec.2.2 y.1 (heq.symm ▸ y.2)
  let uOf : (Fin N → Fin N → Fin N) → ({y // y ∈ Y} → Fin N) := fun op y =>
    if h : op ∈ F₁ then (hwit op h y).choose else ⟨0, hN⟩
  rw [mul_assoc (N ^ s₀), mul_assoc (N ^ s₀)]
  have hF1_eq : (F.filter fun op => Yof op = Yof op₀) = F₁ :=
    Finset.filter_congr fun _ _ => by dsimp only [Yof]; rw [dif_pos hop₀]
  rw [hF1_eq]
  refine card_le_mul_of_key F₁ uOf (N ^ s₀) _
    ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, hY0.2.1])) fun op₁ hop₁ => ?_
  set F₂ := F₁.filter fun op => uOf op = uOf op₁
  rw [mul_assoc]
  refine (card_le_pow_mul_of_restrict F₂ ((B₁ \ R₁) ×ˢ A) encL (fun _ => PalL) pL _
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1
      p.1 (Finset.sdiff_subset (Finset.mem_product.mp hp).1) p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun _ _ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hcf.subs.1,
        hcf.cards.2.1, hcf.cards.2.2.1, hcf.cards.2.2.2.2.2.2.2.2])
  -- On ALL of `Y ×ˢ A` (even in `bdr`!), `op y z ∈ Fix_L(u_y) ∩ B₀` of size `≤ max 1 (m₁ / Mth)`!
  set qS := max 1 (P.m₁ / Mth)
  let Pal : Fin N × Fin N → Finset (Fin N) := fun p =>
    if hy : p.1 ∈ Y then B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hy⟩) b = b else B₀
  let Bf : Fin N × Fin N → ℕ := fun p => if p.1 ∈ Y then qS else P.m₁
  rw [Finset.filter_congr_decidable (s := F₂)]
  refine (card_le_prod_of_palette _ (A ×ˢ A) (fun (op : Fin N → Fin N →
    Fin N) p => op p.1 p.2) Pal Bf
    (fun x hx y hy hag => ?_) (fun op hop p hp => ?_) (fun p _ => ?_)).trans ?_
  · have hxF := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
    have hyF := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
    have hAA : ∀ u ∈ A, ∀ v ∈ A, x u v = y u v := fun u hu v hv =>
      hag (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
    refine hcf.uniq x hxF y hyF (fun u hu z hz => eq_of_encL
      (((Finset.mem_filter.mp hx).2 (u, z) (Finset.mem_product.mpr ⟨hu, hz⟩)).trans
       ((Finset.mem_filter.mp hy).2 (u, z) (Finset.mem_product.mpr ⟨hu, hz⟩)).symm))
      (fun p hp => ?_) hAA
    have hfr := (hcf.mem x hxF).2.2.2.2.2.2.2.2.2
    rcases Finset.mem_union.mp hp with h | h <;> rcases Finset.mem_product.mp h with ⟨h1, h2⟩
    · refine hAA p.1 (Finset.union_subset hfr.1 (fun u hu => ?_) h1) p.2 h2
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr.2.2.2.2.2.1 i).2.1
    · refine hAA p.1 h1 p.2 (Finset.union_subset (fun u hu => ?_) hfr.2.2.1 h2)
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr.2.2.2.2.1 i).1
  · rcases Finset.mem_filter.mp (Finset.mem_filter.mp hop).1 with ⟨hop1, hu⟩
    have hopF := (Finset.mem_filter.mp hop1).1
    rcases Finset.mem_product.mp hp with ⟨hy, hz⟩
    have hB : op p.1 p.2 ∈ B₀ := (hcf.mem op hopF).2.2.1 ▸ Finset.mem_image.mpr
      ⟨(p.1, p.2), Finset.mem_product.mpr ⟨hy, hz⟩, rfl⟩
    dsimp [Pal]; split_ifs with hyY
    · refine Finset.mem_filter.mpr ⟨hB, ?_⟩
      set u := uOf op₁ ⟨p.1, hyY⟩
      have hueq : (hwit op hop1 ⟨p.1, hyY⟩).choose = u := by
        have := congr_fun hu ⟨p.1, hyY⟩; simp only [uOf, dif_pos hop1] at this; exact this
      have hsp := (hwit op hop1 ⟨p.1, hyY⟩).choose_spec; rw [hueq] at hsp
      rw [← (hcf.agree op hopF op₁ (Finset.mem_filter.mp hop₁).1).1 u hsp.1 _ hB,
        ← (hcf.mem op hopF).1, hsp.2.1]
    · exact hB
  · dsimp [Pal, Bf]; split_ifs with hyY
    · have hfx : (B₀.filter fun b => op₁ (uOf op₁ ⟨p.1, hyY⟩) b = b).card ≤ P.m₁ / Mth := by
        simpa [uOf, dif_pos hop₁] using (hwit op₁ hop₁ ⟨p.1, hyY⟩).choose_spec.2.2
      exact hfx.trans (le_max_right _ _)
    · exact hcf.cards.1.le
  · have hsplit : A ×ˢ A = (Y ×ˢ A) ∪ ((A \ Y) ×ˢ A) := by
      ext ⟨u, v⟩; simp only [Finset.mem_product, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hu, hv⟩ => by by_cases h : u ∈ Y <;> tauto,
        fun h => by rcases h with ⟨hu, hv⟩ | ⟨⟨hu, _⟩, hv⟩; exacts [⟨hY0.1 hu, hv⟩, ⟨hu, hv⟩]⟩
    have hdisj : Disjoint (Y ×ˢ A) ((A \ Y) ×ˢ A) := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).1).2 (Finset.mem_product.mp h1).1
    rw [hsplit, Finset.prod_union hdisj]
    have p1 : ∏ p ∈ Y ×ˢ A, Bf p = qS ^ ts := by
      calc ∏ p ∈ Y ×ˢ A, Bf p = ∏ _p ∈ Y ×ˢ A, qS :=
            Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_product.mp hp).1
        _ = qS ^ ts := by rw [Finset.prod_const, Finset.card_product, hY0.2.1,
            hcf.cards.2.2.2.2.2.2.2.2]
    have p2 : ∏ p ∈ (A \ Y) ×ˢ A, Bf p = P.m₁ ^ (a ^ 2 - ts) := by
      calc ∏ p ∈ (A \ Y) ×ˢ A, Bf p = ∏ _p ∈ (A \ Y) ×ˢ A, P.m₁ :=
            Finset.prod_congr rfl fun p hp =>
              if_neg (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2
        _ = P.m₁ ^ (a ^ 2 - ts) := by
            rw [Finset.prod_const, Finset.card_product, Finset.card_sdiff_of_subset hY0.1,
              hY0.2.1, hcf.cards.2.2.2.2.2.2.2.2, Nat.sub_mul, sq]
    rw [p1, p2]

/-- Fiber bound `(F6)` (`Ustar`): `∃ u* ∈ setB1d` fixing `> m₁ / Mth` elements of `B₀`, restricts
`≥ (a / 3 - bd) * (a - bd)` entries of `A × A` to fibers of size `≤ m₁ - m₁ / Mth`. -/
lemma fiber_ustar_le {N : ℕ} (hN : 1 ≤ N) {P : SmallParams} (_hm1 : 1 ≤ P.m₁)
    (ha3 : 3 ≤ N - P.m₁ - P.q) {F : Finset (Fin N → Fin N → Fin N)}
    {A B₀ R₁ C₁ R₂p WL WR W₂ : Finset (Fin N)} {fr : ClassFrame N P.d}
    (hcf : IsCommonFiber P F A B₀ R₁ C₁ R₂p WL WR W₂ fr)
    (hust : ∀ op ∈ F, ∃ u ∈ setB1d op A, P.m₁ / Mth < (B₀.filter fun b => op u b = b).card) :
    let a := N - P.m₁ - P.q
    let bd := 2 * P.d + 1
    let tu := (a / 3 - bd) * (a - bd)
    let pL := P.m₁ + P.r₁ + P.wL + 1
    F.card ≤ N * pL ^ ((P.q - P.r₁) * a) *
      (P.m₁ - P.m₁ / Mth) ^ tu * P.m₁ ^ (a ^ 2 - tu) := by
  classical
  intro a bd tu pL
  let PalL : Finset (Option (Fin N)) := insert none ((B₀ ∪ R₁ ∪ WL).image some)
  obtain ⟨hPalL_c, hPalL_m⟩ := encL_mem_pal hcf
  set B₁ := Aᶜ \ B₀
  let uOf : (Fin N → Fin N → Fin N) → Fin N := fun op =>
    if h : op ∈ F then (hust op h).choose else ⟨0, hN⟩
  rw [show N * pL ^ ((P.q - P.r₁) * a) * (P.m₁ - P.m₁ / Mth) ^ tu * P.m₁ ^ (a ^ 2 - tu) =
    N * (pL ^ ((P.q - P.r₁) * a) * ((P.m₁ - P.m₁ / Mth) ^ tu * P.m₁ ^ (a ^ 2 - tu))) by ring]
  refine card_le_mul_of_key F uOf N _
    ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans (by simp))
    fun op₀ hop₀ => ?_
  set us := (hust op₀ hop₀).choose
  have hus0 := (hust op₀ hop₀).choose_spec
  have hus_nr : us ∈ B₁ \ R₁ := by
    have hs := hcf.mem op₀ hop₀
    rcases Finset.mem_sdiff.mp (Finset.sdiff_subset hus0.1) with ⟨h1, h2⟩
    exact Finset.mem_sdiff.mpr ⟨by simpa [remB1, hs.2.2.1, B₁] using h1,
      fun h => h2 (Finset.mem_union_left _ (hs.2.2.2.1.symm ▸ h))⟩
  set F₁ := F.filter fun op => uOf op = us
  have hF1_eq : (F.filter fun op => uOf op = uOf op₀) = F₁ :=
    Finset.filter_congr fun _ _ => by dsimp only [uOf]; rw [dif_pos hop₀]
  rw [hF1_eq]
  refine (card_le_pow_mul_of_restrict F₁ ((B₁ \ R₁) ×ˢ A) encL (fun _ => PalL) pL _
    (fun op hop p hp => hPalL_m op (Finset.mem_filter.mp hop).1
      p.1 (Finset.sdiff_subset (Finset.mem_product.mp hp).1) p.2 (Finset.mem_product.mp hp).2)
    (fun _ _ => hPalL_c) fun op₁ hop₁ => ?_).trans
    (by rw [Finset.card_product, Finset.card_sdiff_of_subset hcf.subs.1,
        hcf.cards.2.1, hcf.cards.2.2.1, hcf.cards.2.2.2.2.2.2.2.2])
  rw [Finset.filter_congr_decidable (s := F₁)]
  set F₂ := F₁.filter fun op => ∀ p ∈ (B₁ \ R₁) ×ˢ A, encL op p = encL op₁ p
  -- Condition on `Bdr = frameBdr A fr` in `B₀` (`m₁`), fixing `B₀ × A`!
  let Bdr := frameBdr A fr
  have hfr₀ := (hcf.mem op₀ hop₀).2.2.2.2.2.2.2.2.2
  have hBdr_sub : Bdr ⊆ A ×ˢ A :=
    Finset.union_subset
      (Finset.product_subset_product_left (Finset.union_subset hfr₀.1 fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr₀.2.2.2.2.2.1 i).2.1))
      (Finset.product_subset_product_right (Finset.union_subset (fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (hfr₀.2.2.2.2.1 i).1) hfr₀.2.2.1))
  let Ys := (A.filter fun y => op₁ us y ∈ B₀) \ frameBdrR fr
  have hYs_c : a / 3 - bd ≤ Ys.card := by
    have hop₁F := (Finset.mem_filter.mp hop₁).1
    have hus1 : us ∈ setB1d op₁ A := by
      have heq : (hust op₁ hop₁F).choose = us := by
        simpa [uOf, dif_pos hop₁F] using (Finset.mem_filter.mp hop₁).2
      exact heq ▸ (hust op₁ hop₁F).choose_spec.1
    have hge := card_toB0_ge (hcf.cards.2.2.2.2.2.2.2.2.symm ▸ ha3) hus1
    rw [hcf.cards.2.2.2.2.2.2.2.2, (hcf.mem op₁ hop₁F).2.2.1] at hge
    have hs := Finset.le_card_sdiff (frameBdrR fr) (A.filter fun y => op₁ us y ∈ B₀)
    have hbd := card_frameBdrR_le hfr₀
    dsimp only [Ys]; omega
  let IU := Ys ×ˢ (A \ frameBdrC fr)
  have htu_le : tu ≤ IU.card := by
    rw [Finset.card_product]
    have h2 : a - bd ≤ (A \ frameBdrC fr).card := by
      have hs := Finset.le_card_sdiff (frameBdrC fr) A
      have hbd := card_frameBdrC_le hfr₀
      rw [hcf.cards.2.2.2.2.2.2.2.2] at hs; omega
    exact Nat.mul_le_mul hYs_c h2
  let Irest := ((A ×ˢ A) \ Bdr) \ IU
  have hsum_eq : Bdr.card + IU.card + Irest.card = a ^ 2 := by
    have hIU_sub : IU ⊆ (A ×ˢ A) \ Bdr := fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.sdiff_subset h1)).1, Finset.sdiff_subset h2⟩, fun hb => ?_⟩
      rcases Finset.mem_union.mp hb with h | h
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_product.mp h).1
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_product.mp h).2
    have h1 := Finset.card_sdiff_add_card_eq_card hIU_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hBdr_sub
    rw [Finset.card_product (s := A) (t := A), hcf.cards.2.2.2.2.2.2.2.2, ← sq] at h2
    have h1' : Irest.card + IU.card = ((A ×ˢ A) \ Bdr).card := h1
    have h2' : ((A ×ˢ A) \ Bdr).card + Bdr.card = a ^ 2 := h2
    omega
  refine (card_le_pow_mul_of_restrict F₂ Bdr (fun op p => op p.1 p.2) (fun _ => B₀) P.m₁
    ((P.m₁ - P.m₁ / Mth) ^ IU.card * P.m₁ ^ Irest.card)
    (fun op hop p hp => by
      rcases Finset.mem_product.mp (hBdr_sub hp) with ⟨hx, hy⟩
      exact (hcf.mem op (Finset.mem_filter.mp (Finset.mem_filter.mp hop).1).1).2.2.1 ▸
        Finset.mem_image.mpr ⟨(p.1, p.2), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
    (fun _ _ => hcf.cards.1.le) fun op₂ hop₂ => ?_).trans ?_
  · have hop₂F := (Finset.mem_filter.mp (Finset.mem_filter.mp hop₂).1).1
    let Fib : Fin N × Fin N → Finset (Fin N) := fun p =>
      B₀.filter fun b => op₂ us b = op₂ (op₁ us p.1) p.2
    let Pal : Fin N × Fin N → Finset (Fin N) := fun p => if p ∈ IU then Fib p else B₀
    let Bf : Fin N × Fin N → ℕ := fun p => if p ∈ IU then P.m₁ - P.m₁ / Mth else P.m₁
    rw [Finset.filter_congr_decidable (s := F₂)]
    refine (card_le_prod_of_palette _ (IU ∪ Irest)
      (fun (op : Fin N → Fin N → Fin N) p => op p.1 p.2) Pal Bf
      (fun x hx y hy hag => ?_) (fun op hop p hp => ?_) (fun p _ => ?_)).trans ?_
    · rcases Finset.mem_filter.mp hx with ⟨hx2, hxBd⟩
      rcases Finset.mem_filter.mp hy with ⟨hy2, hyBd⟩
      have hxF := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
      have hyF := (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).1
      have hbdr_eq : ∀ p ∈ Bdr, x p.1 p.2 = y p.1 p.2 := fun p hp =>
        (hxBd p hp).trans (hyBd p hp).symm
      refine hcf.uniq x hxF y hyF (fun u hu z hz => eq_of_encL
        (((Finset.mem_filter.mp hx2).2 (u, z) (Finset.mem_product.mpr ⟨hu, hz⟩)).trans
         ((Finset.mem_filter.mp hy2).2 (u, z) (Finset.mem_product.mpr ⟨hu, hz⟩)).symm))
        hbdr_eq fun u hu v hv => ?_
      by_cases hbd : (u, v) ∈ Bdr
      · exact hbdr_eq (u, v) hbd
      · by_cases hiu : (u, v) ∈ IU
        · exact hag (u, v) (Finset.mem_union_left _ hiu)
        · exact hag (u, v) (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hbd⟩, hiu⟩))
    · rcases Finset.mem_filter.mp hop with ⟨hop2, hopBd⟩
      have hopF := (Finset.mem_filter.mp (Finset.mem_filter.mp hop2).1).1
      have hso := hcf.mem op hopF; have hs2 := hcf.mem op₂ hop₂F
      dsimp [Pal]; split_ifs with hiu
      · rcases Finset.mem_product.mp hiu with ⟨hy, hz⟩
        have hyA : p.1 ∈ A := (Finset.mem_filter.mp (Finset.sdiff_subset hy)).1
        have hzA : p.2 ∈ A := Finset.sdiff_subset hz
        have hB : op p.1 p.2 ∈ B₀ := hso.2.2.1 ▸ Finset.mem_image.mpr
          ⟨(p.1, p.2), Finset.mem_product.mpr ⟨hyA, hzA⟩, rfl⟩
        have husyB : op₁ us p.1 ∈ B₀ := (Finset.mem_filter.mp (Finset.sdiff_subset hy)).2
        have husy_eq : op us p.1 = op₁ us p.1 := eq_of_encL
          ((Finset.mem_filter.mp hop2).2 (us, p.1) (Finset.mem_product.mpr ⟨hus_nr, hyA⟩))
        obtain ⟨_, hBA0, _, _⟩ := ab0_eq_and_cell hso.1 hs2.1 hso.2.2.1 hs2.2.2.1
          hso.2.2.2.2.2.2.2.2.2 hs2.2.2.2.2.2.2.2.2.2
          (hcf.agree op hopF op₂ hop₂F).2.2.2.2 hopBd
        refine Finset.mem_filter.mpr ⟨hB, ?_⟩
        rw [← (hcf.agree op hopF op₂ hop₂F).1 us (Finset.mem_sdiff.mp hus_nr).1 _ hB, ← hso.1,
          husy_eq,
          hBA0 _ husyB p.2 hzA]
      · rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hiu
        · rcases Finset.mem_product.mp (Finset.sdiff_subset (Finset.sdiff_subset h)) with ⟨hx, hy⟩
          exact hso.2.2.1 ▸ Finset.mem_image.mpr ⟨(p.1, p.2), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    · dsimp [Pal, Bf]; split_ifs with hiu
      · let Fix := B₀.filter fun b => op₂ us b = b
        have hfx : P.m₁ / Mth + 1 ≤ Fix.card := by
          have heq : ∀ b ∈ B₀, op₂ us b = op₀ us b :=
            (hcf.agree op₂ hop₂F op₀ hop₀).1 us (Finset.mem_sdiff.mp hus_nr).1
          have : Fix = B₀.filter fun b => op₀ us b = b := Finset.filter_congr fun b hb => by
            rw [heq b hb]
          rw [this]; exact hus0.2
        have hfib := card_fiber_le_of_fix B₀ Fix (op₂ us) (op₂ (op₁ us p.1) p.2)
          (Finset.filter_subset _ _) (fun b hb => (Finset.mem_filter.mp hb).2)
        rw [hcf.cards.1] at hfib; dsimp [Fib]; omega
      · exact hcf.cards.1.le
    · have hdisj : Disjoint IU Irest := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 h1
      rw [Finset.prod_union hdisj]
      have p1 : ∏ p ∈ IU, Bf p = (P.m₁ - P.m₁ / Mth) ^ IU.card := by
        calc ∏ p ∈ IU, Bf p = ∏ _p ∈ IU, (P.m₁ - P.m₁ / Mth) :=
              Finset.prod_congr rfl fun p hp => if_pos hp
          _ = _ := Finset.prod_const _
      have p2 : ∏ p ∈ Irest, Bf p = P.m₁ ^ Irest.card := by
        calc ∏ p ∈ Irest, Bf p = ∏ _p ∈ Irest, P.m₁ :=
              Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_sdiff.mp hp).2
          _ = _ := Finset.prod_const _
      rw [p1, p2]
  · set d₁ := IU.card - tu
    have hiu : IU.card = tu + d₁ := by omega
    rw [hiu, pow_add]
    calc P.m₁ ^ Bdr.card * ((P.m₁ - P.m₁ / Mth) ^ tu * (P.m₁ - P.m₁ / Mth) ^ d₁ * P.m₁ ^ Irest.card)
        = (P.m₁ - P.m₁ / Mth) ^ tu *
          ((P.m₁ - P.m₁ / Mth) ^ d₁ * (P.m₁ ^ Bdr.card * P.m₁ ^ Irest.card)) := by ring
      _ ≤ (P.m₁ - P.m₁ / Mth) ^ tu *
          (P.m₁ ^ d₁ * (P.m₁ ^ Bdr.card * P.m₁ ^ Irest.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) d₁))
      _ = (P.m₁ - P.m₁ / Mth) ^ tu * P.m₁ ^ (d₁ + Bdr.card + Irest.card) := by
          simp only [pow_add, mul_assoc]
      _ = (P.m₁ - P.m₁ / Mth) ^ tu * P.m₁ ^ (a ^ 2 - tu) := by
          congr 2; omega

/-! #### Logarithmic bounds on `(F0)` and `(F1)–(F6)` and the `L(N)` upper bound -/

/-- Canonical maximum independent set, invariant under `flipOp`. -/
noncomputable def maxIndepSet {N : ℕ} (op : Fin N → Fin N → Fin N) : Finset (Fin N) :=
  letI := Classical.decPred fun A : Finset (Fin N) =>
    IsMulIndep op A ∧ A.card = maxIndepCard op
  if h : ∃ A : Finset (Fin N), IsMulIndep op A ∧ A.card = maxIndepCard op then h.choose else ∅

lemma maxIndepSet_spec {N : ℕ} (op : Fin N → Fin N → Fin N) :
    IsMulIndep op (maxIndepSet op) ∧ (maxIndepSet op).card = maxIndepCard op := by
  have hex := exists_maxIndep op
  dsimp only [maxIndepSet]; rw [dif_pos hex]; exact hex.choose_spec

lemma maxIndepSet_flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) :
    maxIndepSet (flipOp op) = maxIndepSet op := by
  have hpred : (fun A : Finset (Fin N) =>
      IsMulIndep (flipOp op) A ∧ A.card = maxIndepCard (flipOp op)) =
    (fun A : Finset (Fin N) => IsMulIndep op A ∧ A.card = maxIndepCard op) := by
    funext A; exact propext (by rw [isMulIndep_flipOp, maxIndepCard_flipOp])
  dsimp only [maxIndepSet]
  congr!

/-- Elementary log bound `log (m + x) ≤ log m + x / m` for `m > 0` and `m + x > 0`. -/
private lemma log_add_le {m x : ℝ} (hm : 0 < m) (hmx : 0 < m + x) :
    Real.log (m + x) ≤ Real.log m + x / m := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hmx hm)
  rw [Real.log_div hmx.ne' hm.ne', add_div, div_self hm.ne'] at h1
  linarith

/-- Elementary small-`m₁` inflation control: for `m₁ ≥ N / L^2`, `m₁ ≤ N / (10 L)`, `q ≤ N / Dε`,
`c' = N / (m₁ L) ≥ 10`, and `x ≥ 0`, we have
`q * log (1 + (x + 2) / m₁) ≤ 3 * (N / Dε) * log c' + 1 / 20 * x * L`. -/
private lemma small_m1_inflation {N m₁ q x L : ℝ}
    (hN : 0 < N) (hm1 : 1 ≤ m₁) (hq0 : 0 ≤ q) (hq : q ≤ N / (Dε : ℝ)) (hx0 : 0 ≤ x)
    (hL : 100 ≤ L) (hc' : 10 ≤ N / (m₁ * L)) :
    q * Real.log (1 + (x + 2) / m₁) ≤
      3 * (N / (Dε : ℝ)) * Real.log (N / (m₁ * L)) + 1 / 20 * x * L := by
  set c' := N / (m₁ * L)
  have hD : (1000 : ℝ) ≤ (Dε : ℝ) := thousand_le_Dε
  have hlogc : (2 : ℝ) ≤ Real.log c' :=
    (le_trans (by norm_num) log_ten_gt.le).trans (Real.log_le_log (by norm_num) hc')
  rcases le_or_gt x m₁ with hxm | hxm
  · have h1 : 1 + (x + 2) / m₁ ≤ 4 := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; linarith
    have h2 : Real.log (1 + (x + 2) / m₁) ≤ 2 :=
      (Real.log_le_log (by positivity) h1).trans (by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_two_lt_d9])
    have h3 : q * Real.log (1 + (x + 2) / m₁) ≤ 2 * (N / (Dε : ℝ)) :=
      (mul_le_mul_of_nonneg_left h2 hq0).trans (by linarith)
    nlinarith [show 0 ≤ N / (Dε : ℝ) by positivity, show 0 ≤ x * L by positivity]
  · have h1 : 1 + (x + 2) / m₁ ≤ 4 * x / m₁ := by
      have : 1 = m₁ / m₁ := (div_self (by linarith)).symm
      rw [this, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hm1p : 0 < m₁ := by linarith
    have hLp : 0 < L := by linarith
    have hxp : 0 < x := by linarith
    have hDp : (0 : ℝ) < (Dε : ℝ) := by linarith
    rcases eq_or_lt_of_le hq0 with rfl | hqp
    · rw [zero_mul]; positivity
    · rcases le_or_gt (x * L) (20 * q) with hxl | hxl
      · have h2 : 4 * x / m₁ ≤ c' := by
          dsimp [c']
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          have hqD : q * (Dε : ℝ) ≤ N := (le_div_iff₀ hDp).mp hq
          have : 80 * q ≤ N := by nlinarith
          nlinarith
        have h3 : Real.log (1 + (x + 2) / m₁) ≤ Real.log c' :=
          Real.log_le_log (by positivity) (h1.trans h2)
        have h4 : q * Real.log (1 + (x + 2) / m₁) ≤ (N / (Dε : ℝ)) * Real.log c' :=
          (mul_le_mul_of_nonneg_left h3 hqp.le).trans
            (mul_le_mul_of_nonneg_right hq (by linarith))
        nlinarith [show 0 ≤ N / (Dε : ℝ) by positivity, show 0 ≤ x * L by positivity]
      · have hdecomp : 4 * x / m₁ = (80 * q / (m₁ * L)) * (x * L / (20 * q)) := by
          field_simp; ring
        have h80 : 80 * q / (m₁ * L) ≤ c' := by
          dsimp [c']; refine div_le_div_of_nonneg_right ?_ (by positivity)
          have := (le_div_iff₀ hDp).mp hq; nlinarith
        have hlog1 : Real.log (1 + (x + 2) / m₁) ≤ Real.log c' + x * L / (20 * q) := by
          refine (Real.log_le_log (by positivity) h1).trans ?_
          rw [hdecomp, Real.log_mul (by positivity) (by positivity)]
          have ha : Real.log (80 * q / (m₁ * L)) ≤ Real.log c' :=
            Real.log_le_log (by positivity) h80
          have hb : Real.log (x * L / (20 * q)) ≤ x * L / (20 * q) := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < x * L / (20 * q) by positivity)]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog1 hqp.le
        have hqcancel : q * (x * L / (20 * q)) = x * L / 20 := by field_simp
        rw [mul_add, hqcancel] at hmul
        have hmul2 : q * Real.log c' ≤ (N / (Dε : ℝ)) * Real.log c' :=
          mul_le_mul_of_nonneg_right hq (by linarith)
        nlinarith [show 0 ≤ N / (Dε : ℝ) by positivity]

/-- Very-small-`m₁` regime (`1 ≤ m₁ < N / L^2`): trivial palette bound beats `F₀(N)`. -/
lemma card_verySmall_m1_le {N : ℕ} (hN : 100 ≤ N)
    (hL : 10000 ≤ Real.log (N : ℝ))
    (hF0 : (N : ℝ) ^ 2 * (Real.log (N : ℝ) - Real.log (2 * Real.log (N : ℝ)) - 2) ≤
      Real.log (F0 N : ℝ))
    (P : SmallParams) (hm1 : 1 ≤ P.m₁)
    (hm1_sm : (P.m₁ : ℝ) < (N : ℝ) / Real.log (N : ℝ) ^ 2)
    (hm_sm : Dε * (P.m₁ + P.q) ≤ N)
    (S : Finset (Fin N → Fin N → Fin N))
    (hS : ∀ op ∈ S, IsMulIndep op (maxIndepSet op) ∧ paramsOf op (maxIndepSet op) = P) :
    (S.card : ℝ) ≤ Real.exp (-2 * (N : ℝ) * Real.log (N : ℝ)) * (F0 N : ℝ) := by
  classical
  by_cases hne : S.card = 0
  · rw [hne, Nat.cast_zero]; positivity
  set L := Real.log (N : ℝ)
  set a := N - P.m₁ - P.q
  -- Key by `(A, B₀)` (`≤ 2^(2 N)`), record `A ×ˢ A` in `B₀` (`m₁^(a^2)`) and rest in `Fin N`!
  have hnat : S.card ≤ 2 ^ (2 * N) * (P.m₁ ^ (a ^ 2) * N ^ (N ^ 2 - a ^ 2)) := by
    refine card_le_mul_of_key S (fun op => (maxIndepSet op, coreB0 op (maxIndepSet op)))
      (2 ^ (2 * N)) _
      ((Finset.card_le_card (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans
        (by simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, two_mul, pow_add]))
      fun op₀ hop₀ => ?_
    set A := maxIndepSet op₀; set B₀ := coreB0 op₀ A
    obtain ⟨hi₀, hp₀⟩ := hS op₀ hop₀
    have hAc : A.card = a := by
      have hcp := card_partition_smallM hi₀; cases hp₀
      change A.card + (coreB0 op₀ A).card + (remB1 op₀ A).card = N at hcp
      change A.card = N - (coreB0 op₀ A).card - (remB1 op₀ A).card; omega
    have hBc : B₀.card = P.m₁ := by cases hp₀; rfl
    set S₁ := S.filter fun op => (maxIndepSet op, coreB0 op (maxIndepSet op)) = (A, B₀)
    refine (card_le_pow_mul_of_restrict S₁ (A ×ˢ A) (fun op p => op p.1 p.2) (fun _ => B₀) P.m₁
      (N ^ (N ^ 2 - a ^ 2))
      (fun op hop p hp => by
        have hk := (Finset.mem_filter.mp hop).2; simp only [Prod.mk.injEq] at hk
        rw [← hk.2, hk.1]; exact Finset.mem_image_of_mem _ hp)
      (fun _ _ => hBc.le) fun op₁ _ => ?_).trans (by rw [Finset.card_product, hAc, ← sq])
    rw [Finset.filter_congr_decidable (s := S₁)]
    let Irest := (Finset.univ : Finset (Fin N × Fin N)) \ (A ×ˢ A)
    refine (card_le_prod_of_palette _ Irest (fun (op : Fin N → Fin N →
      Fin N) p => op p.1 p.2) (fun _ => Finset.univ)
      (fun _ => N) (fun x hx y hy hag => ?_) (fun _ _ _ _ => Finset.mem_univ _)
      (fun _ _ => by simp)).trans ?_
    · funext u v
      by_cases h : u ∈ A ∧ v ∈ A
      · have hp : (u, v) ∈ A ×ˢ A := Finset.mem_product.mpr h
        rcases Finset.mem_filter.mp hx with ⟨_, hxf⟩
        rcases Finset.mem_filter.mp hy with ⟨_, hyf⟩
        exact (hxf (u, v) hp).trans (hyf (u, v) hp).symm
      · refine hag (u, v) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hp => h (Finset.mem_product.mp hp)⟩)
    · rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.card_product, hAc, sq, sq]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hF0p : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos (by omega))
  rw [← Real.log_le_log_iff hpos (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hF0p.ne', Real.log_exp]
  refine (Real.log_le_log hpos (Nat.cast_le.mpr hnat)).trans ?_
  have ha_le : a ≤ N := by omega
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub (Nat.pow_le_pow_left ha_le 2)]
  push_cast
  have hlogm : Real.log (P.m₁ : ℝ) ≤ L - 2 * Real.log L := by
    refine (Real.log_le_log (by positivity) hm1_sm.le).trans ?_
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
  have hD : (1000 : ℝ) ≤ (Dε : ℝ) := thousand_le_Dε
  have ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ) := by
    have h1 : (Dε : ℝ) * ((P.m₁ : ℝ) + (P.q : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hm_sm
    have h2 : (a : ℝ) = (N : ℝ) - ((P.m₁ : ℝ) + (P.q : ℝ)) := by
      have : P.m₁ + P.q ≤ N := by nlinarith [Dε_pos']
      rw [show a = N - (P.m₁ + P.q) by omega, Nat.cast_sub this]; push_cast; rfl
    have h3 : (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / 1000 := by nlinarith
    linarith
  have hdiff_a : (N : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 / 1000 := by
    have h1 : (Dε : ℝ) * ((P.m₁ : ℝ) + (P.q : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hm_sm
    have h2 : (N : ℝ) - (a : ℝ) ≤ (N : ℝ) / 1000 := by
      have : P.m₁ + P.q ≤ N := by nlinarith [Dε_pos']
      have ha' : (a : ℝ) = (N : ℝ) - ((P.m₁ : ℝ) + (P.q : ℝ)) := by
        rw [show a = N - (P.m₁ + P.q) by omega, Nat.cast_sub this]; push_cast; rfl
      nlinarith
    have ha_n : (a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ha_le
    nlinarith
  have hlog2L : Real.log (2 * L) = Real.log 2 + Real.log L :=
    Real.log_mul (by norm_num) (by linarith)
  have hlogL : (8 : ℝ) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have h2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 : ℝ)]
    have h8 : Real.exp 8 = (Real.exp 2) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos 2).le h2.le 4) (by linarith)
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h2N : 2 * (N : ℝ) * Real.log 2 ≤ 1 / 10 * (N : ℝ) ^ 2 := by
    have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have ha2_m : (a : ℝ) ^ 2 * Real.log (P.m₁ : ℝ) ≤
      (N : ℝ) ^ 2 * L - (a : ℝ) ^ 2 * (2 * Real.log L) - ((N : ℝ) ^ 2 - (a : ℝ) ^ 2) * L := by
    have := mul_le_mul_of_nonneg_left hlogm (sq_nonneg (a : ℝ)); linarith
  have ha2_ge : 9 / 10 * (N : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
    have h0 := pow_le_pow_left₀ (by positivity) ha_ge 2
    have h1 : (99 / 100 * (N : ℝ)) ^ 2 = 9801 / 10000 * (N : ℝ) ^ 2 := by ring
    linarith [sq_nonneg (N : ℝ)]
  have h2L : 9 / 5 * ((N : ℝ) ^ 2 * Real.log L) ≤ (a : ℝ) ^ 2 * (2 * Real.log L) := by
    have := mul_le_mul_of_nonneg_right ha2_ge (show (0 : ℝ) ≤ 2 * Real.log L by linarith)
    linarith
  have hrl : 8 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * Real.log L := by
    have := mul_le_mul_of_nonneg_left hlogL (sq_nonneg (N : ℝ)); linarith
  have hF0' : (N : ℝ) ^ 2 * L - (N : ℝ) ^ 2 * Real.log 2 - (N : ℝ) ^ 2 * Real.log L -
      2 * (N : ℝ) ^ 2 ≤ Real.log (F0 N : ℝ) := by rw [hlog2L] at hF0; linarith
  have hN2_log2 : (N : ℝ) ^ 2 * Real.log 2 ≤ (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog2.le (sq_nonneg (N : ℝ)); linarith
  have hNL_N2 : (N : ℝ) * L ≤ (N : ℝ) ^ 2 := by
    have hLN : L ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hLN (show (0 : ℝ) ≤ (N : ℝ) by positivity)]
  have hdef : Real.log (N : ℝ) = L := rfl
  rw [hdef]; linarith [sq_nonneg (N : ℝ)]

/-- Predicate identifying the Base regime `S_base` for a small-`m` tuple `P`. -/
def IsBaseTuple (N : ℕ) (P : SmallParams) : Prop :=
  let L := Real.log (N : ℝ)
  (P.m₁ : ℝ) < 9 / 20 * (N : ℝ) / L ∨
  11 / 20 * (N : ℝ) / L < (P.m₁ : ℝ) ∨
  P.q = 0 ∨
  P.q ≤ 168 * P.g ∨
  P.m₁ < 2 * Mth * P.g ∨
  P.q ≤ 56 * P.d

private lemma log_LHS_base_le {N : ℕ} (P : SmallParams)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hm1 : 1 ≤ P.m₁) (hd_lt : P.d < P.m₁) (hr1_q : P.r₁ ≤ P.q) (hc1_q : P.c₁ ≤ P.q)
    (hm1_N : P.m₁ < N) (ha1 : 1 ≤ N - P.m₁ - P.q)
    (hwl_a : P.wL + P.w₂ ≤ N - P.m₁ - P.q) (hwr_a : P.wR ≤ N - P.m₁ - P.q)
    (ha_eq : ((N - P.m₁ - P.q : ℕ) : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ)) :
    let L := Real.log (N : ℝ)
    let a := N - P.m₁ - P.q
    let kp := (P.r₂p + 4) / 5
    let fL := max ((P.wL + 2) / 3) P.w₂
    let fR := (P.wR + 2) / 3
    let bd := 2 * P.d + 1
    let kept := (a - bd - fL) * (a - bd - fR)
    let omitA := (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
    Real.log (((commonMul N P * (2 ^ (3 * N) * N ^ (2 * (kp + fL + fR)) *
      (P.m₁ + P.r₁ + P.wL + 1) ^ ((P.q - P.r₁ - kp) * a) *
      (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept)) : ℕ) : ℝ)) ≤
      phi N P.m₁ + 13 * (N : ℝ) + (2 * (P.g : ℝ) + 6 * (P.d : ℝ) + 18) * L +
      2 * (P.q : ℝ) * (P.m₁ : ℝ) * L + 2 * (P.q : ℝ) * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * L +
      2 * (P.m₁ : ℝ) * (2 * (P.d : ℝ) + 1) * L +
      (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) -
      ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) *
        Real.log (P.m₁ : ℝ) -
      ((min (a ^ 2) omitA : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) -
      (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
  intro L a kp fL fR bd kept omitA
  set LHS : ℝ := ((commonMul N P * (2 ^ (3 * N) * N ^ (2 * (kp + fL + fR)) *
    (P.m₁ + P.r₁ + P.wL + 1) ^ ((P.q - P.r₁ - kp) * a) *
    (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept)) : ℕ) : ℝ)
  have hmd_pos : 1 ≤ P.m₁ - P.d := Nat.sub_pos_of_lt hd_lt
  have hsub_pos : (0 : ℝ) < ((P.m₁ - P.d : ℕ) : ℝ) := Nat.cast_pos.mpr hmd_pos
  have hm1_pos : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
  have _ := hsub_pos; have _ := hm1_pos
  dsimp [LHS, commonMul]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsplit_log : ∀ x : ℝ, 0 ≤ x →
      Real.log ((P.m₁ : ℝ) + x) = Real.log (P.m₁ : ℝ) + Real.log (1 + x / (P.m₁ : ℝ)) := by
    intro x hx
    have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
    rw [show (P.m₁ : ℝ) + x = (P.m₁ : ℝ) * (1 + x / (P.m₁ : ℝ)) by field_simp,
      Real.log_mul hm1p.ne' (by positivity)]
  have hl1 := hsplit_log ((P.g : ℝ) + 2) (by positivity)
  have hl2 := hsplit_log ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) (by positivity)
  have hl3 := hsplit_log ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) (by positivity)
  have hmd_log : Real.log (((P.m₁ - P.d : ℕ) : ℝ)) ≤
      Real.log (P.m₁ : ℝ) - (P.d : ℝ) / (P.m₁ : ℝ) := by
    have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
    have hsub : ((P.m₁ - P.d : ℕ) : ℝ) = (P.m₁ : ℝ) - (P.d : ℝ) := Nat.cast_sub hd_lt.le
    have hmdp : (0 : ℝ) < ((P.m₁ - P.d : ℕ) : ℝ) := Nat.cast_pos.mpr hmd_pos
    have h1 := Real.log_le_sub_one_of_pos (div_pos hmdp hm1p)
    rw [Real.log_div hmdp.ne' hm1p.ne'] at h1
    have h2 : ((P.m₁ - P.d : ℕ) : ℝ) / (P.m₁ : ℝ) = 1 - (P.d : ℝ) / (P.m₁ : ℝ) := by
      rw [hsub, sub_div, div_self hm1p.ne']
    linarith only [h1, h2]
  have hkept_mul : (kept : ℝ) * Real.log (((P.m₁ - P.d : ℕ) : ℝ)) ≤
      (kept : ℝ) * Real.log (P.m₁ : ℝ) - (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmd_log (Nat.cast_nonneg (α := ℝ) kept)
    rw [mul_sub, ← mul_div_assoc] at this; exact this
  have ha_sum : (kept : ℝ) + ((a ^ 2 - omitA - kept : ℕ) : ℝ) =
      (a : ℝ) ^ 2 - ((min (a ^ 2) omitA : ℕ) : ℝ) := by
    rcases le_or_gt kept (a ^ 2 - omitA) with hk | hk
    · rw [Nat.cast_sub hk]
      rcases le_or_gt omitA (a ^ 2) with ho | ho
      · rw [min_eq_right ho, Nat.cast_sub ho, Nat.cast_pow]; ring
      · have : a ^ 2 - omitA = 0 := by omega
        rw [min_eq_left ho.le, this, Nat.cast_zero, Nat.cast_pow]; ring
    · exfalso
      have h1 : omitA + kept ≤ a ^ 2 := by
        have hfLa : fL ≤ a := by dsimp only [fL, a] at *; omega
        have hfRa : fR ≤ a := by dsimp only [fR, a] at *; omega
        have p1 : fL - bd + (a - bd - fL) ≤ a - bd := by omega
        have p2 : a - bd - fR + (fR - bd) ≤ a - bd := by omega
        have p3 : a - bd ≤ a := Nat.sub_le a bd
        calc omitA + kept
            = (fL - bd + (a - bd - fL)) * (a - bd - fR) + (a - bd) * (fR - bd) := by
              dsimp only [omitA, kept]; ring
          _ ≤ (a - bd) * (a - bd - fR) + (a - bd) * (fR - bd) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ p1) _
          _ = (a - bd) * (a - bd - fR + (fR - bd)) := (Nat.mul_add _ _ _).symm
          _ ≤ (a - bd) * (a - bd) := Nat.mul_le_mul_left _ p2
          _ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul p3 p3
      omega
  have hq_exp : ((P.q - P.r₁ - kp : ℕ) : ℝ) =
      (P.q : ℝ) - (P.r₁ : ℝ) - ((min (P.q - P.r₁) kp : ℕ) : ℝ) := by
    rcases le_or_gt kp (P.q - P.r₁) with hk | hk
    · rw [min_eq_right hk, Nat.cast_sub hk, Nat.cast_sub hr1_q]
    · rw [min_eq_left hk.le, show P.q - P.r₁ - kp = 0 by omega, Nat.cast_zero,
        Nat.cast_sub hr1_q]; ring
  have hphi_eq : phi N P.m₁ = ((a : ℝ) ^ 2 + 2 * (P.q : ℝ) * (a : ℝ) + (P.q : ℝ) ^ 2) *
      Real.log (P.m₁ : ℝ) := by
    dsimp [phi]; rw [Nat.cast_sub hm1_N.le, ha_eq]; ring
  have hg_sum : 2 * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) + 2 * ((kp : ℝ) + (fL : ℝ) + (fR : ℝ)) ≤
      2 * (P.g : ℝ) + 12 := by
    have h1 : kp ≤ P.r₂p + 1 := by omega
    have h2 : fL ≤ P.wL + P.w₂ + 1 := by dsimp [fL]; omega
    have h3 : fR ≤ P.wR + 1 := by omega
    have : P.r₁ + P.c₁ + kp + fL + fR ≤ P.g + 6 := by dsimp [SmallParams.g]; omega
    have hr : (P.r₁ : ℝ) + (P.c₁ : ℝ) + (kp : ℝ) + (fL : ℝ) + (fR : ℝ) ≤ (P.g : ℝ) + 6 := by
      exact_mod_cast this
    linarith
  have hqc_le : ((P.q - P.c₁ : ℕ) : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast Nat.sub_le P.q P.c₁
  have hqr_le : ((P.q - P.r₁ - kp : ℕ) : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast (by omega)
  have hnn2 : 0 ≤ Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ ((P.c₁ : ℝ) + (P.wR : ℝ) +
      1) / (P.m₁ : ℝ) by positivity])
  have hnn3 : 0 ≤ Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ ((P.r₁ : ℝ) + (P.wL : ℝ) +
      1) / (P.m₁ : ℝ) by positivity])
  have hi2 : ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) *
      Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) ≤
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqc_le (Nat.cast_nonneg (α :=
      ℝ) a)) hnn2
  have hi3 : ((P.q - P.r₁ - kp : ℕ) : ℝ) * (a : ℝ) *
      Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) ≤
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqr_le (Nat.cast_nonneg (α :=
      ℝ) a)) hnn3
  have hl1' : Real.log ((P.m₁ : ℝ) + (P.g : ℝ) + 2) =
      Real.log (P.m₁ : ℝ) + Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) := by
    rw [add_assoc]; exact hl1
  have hl2' : Real.log ((P.m₁ : ℝ) + (P.c₁ : ℝ) + (P.wR : ℝ) + 1) =
      Real.log (P.m₁ : ℝ) + Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) := by
    rw [show (P.m₁ : ℝ) + (P.c₁ : ℝ) + (P.wR : ℝ) + 1 =
      (P.m₁ : ℝ) + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) by ring]; exact hl2
  have hl3' : Real.log ((P.m₁ : ℝ) + (P.r₁ : ℝ) + (P.wL : ℝ) + 1) =
      Real.log (P.m₁ : ℝ) + Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) := by
    rw [show (P.m₁ : ℝ) + (P.r₁ : ℝ) + (P.wL : ℝ) + 1 =
      (P.m₁ : ℝ) + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) by ring]; exact hl3
  push_cast
  rw [hl1', hl2', hl3']
  have hqc_eq : ((P.q - P.c₁ : ℕ) : ℝ) = (P.q : ℝ) - (P.c₁ : ℝ) := Nat.cast_sub hc1_q
  have hN_log2 : 10 * (N : ℝ) * Real.log 2 + 3 * (N : ℝ) * Real.log 2 ≤ 13 * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog2.le hNpos.le; linarith
  have hgL : (2 * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) + 2 * ((kp : ℝ) + (fL : ℝ) + (fR : ℝ))) * L ≤
      (2 * (P.g : ℝ) + 12) * L := mul_le_mul_of_nonneg_right hg_sum hLpos.le
  have hlogm_coll : (P.q : ℝ) ^ 2 * Real.log (P.m₁ : ℝ) +
      ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) * Real.log (P.m₁ : ℝ) +
      ((P.q - P.r₁ - kp : ℕ) : ℝ) * (a : ℝ) * Real.log (P.m₁ : ℝ) +
      ((kept : ℝ) + ((a ^ 2 - omitA - kept : ℕ) : ℝ)) * Real.log (P.m₁ : ℝ) =
      phi N P.m₁ - ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) *
        (a : ℝ) * Real.log (P.m₁ : ℝ) -
      ((min (a ^ 2) omitA : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) := by
    rw [hqc_eq, hq_exp, ha_sum, hphi_eq]; ring
  have ha_def : ((N - P.m₁ - P.q : ℕ) : ℝ) = (a : ℝ) := rfl
  rw [ha_def]
  have hs := add_le_add (add_le_add (add_le_add hN_log2 hgL) (add_le_add hi2 hi3)) hkept_mul
  have hs2 := add_le_add_right hs
    ((P.q : ℝ) ^ 2 * Real.log (P.m₁ : ℝ) +
      ((P.q - P.c₁ : ℕ) : ℝ) * (a : ℝ) * Real.log (P.m₁ : ℝ) +
      ((P.q - P.r₁ - kp : ℕ) : ℝ) * (a : ℝ) * Real.log (P.m₁ : ℝ) +
      ((kept : ℝ) + ((a ^ 2 - omitA - kept : ℕ) : ℝ)) * Real.log (P.m₁ : ℝ) -
      (kept : ℝ) * Real.log (P.m₁ : ℝ) +
      (6 * ((P.d : ℝ) + 1) + 2 * (P.q : ℝ) * (P.m₁ : ℝ) +
        2 * (P.q : ℝ) * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) +
        2 * (P.m₁ : ℝ) * (2 * (P.d : ℝ) + 1)) * L +
      (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)))
  have hLdef : Real.log (N : ℝ) = L := rfl
  simp only [hLdef] at hs hs2 hlogm_coll ⊢
  have hk_cast : ((a - bd - fL : ℕ) : ℝ) * ((a - bd - fR : ℕ) : ℝ) = (kept : ℝ) := by
    dsimp only [kept]; push_cast; rfl
  refine (le_of_eq (by rw [← hk_cast]; ring)).trans (hs2.trans ?_)
  rw [hlogm_coll, ← hk_cast]; push_cast; exact le_of_eq (by ring)

private lemma log_base_save_gd_le {N : ℕ} (P : SmallParams)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hN10k : (10000 : ℝ) ≤ (N : ℝ))
    (hD : (1000 : ℝ) ≤ (Dε : ℝ))
    (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hr2p_qr : P.r₂p ≤ P.q - P.r₁)
    (hwl_a : P.wL + P.w₂ ≤ N - P.m₁ - P.q) (hwr_a : P.wR ≤ N - P.m₁ - P.q)
    (ha_ge : 99 / 100 * (N : ℝ) ≤ ((N - P.m₁ - P.q : ℕ) : ℝ))
    (ha_le : ((N - P.m₁ - P.q : ℕ) : ℝ) ≤ (N : ℝ))
    (hlogm_ge : 9 / 10 * Real.log (N : ℝ) ≤ Real.log (P.m₁ : ℝ))
    (hlogm_le : Real.log (P.m₁ : ℝ) ≤ Real.log (N : ℝ)) :
    let L := Real.log (N : ℝ)
    let a := N - P.m₁ - P.q
    let kp := (P.r₂p + 4) / 5
    let fL := max ((P.wL + 2) / 3) P.w₂
    let fR := (P.wR + 2) / 3
    let bd := 2 * P.d + 1
    let omitA := (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
    ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) *
        Real.log (P.m₁ : ℝ) +
      ((min (a ^ 2) omitA : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) ≥
      (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L := by
  intro L a kp fL fR bd omitA
  have hlogm_nn : 0 ≤ Real.log (P.m₁ : ℝ) := by linarith only [hlogm_ge, hLpos]
  have ha1 : 1 ≤ a := Nat.one_le_cast.mp (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN10k])
  have _ := hr2p_qr
  have hkp_5 : (P.r₂p : ℝ) / 5 ≤ ((min (P.q - P.r₁) kp : ℕ) : ℝ) := by
    have h0 : P.r₂p ≤ 5 * min (P.q - P.r₁) kp := by dsimp [kp]; omega
    have hr : (P.r₂p : ℝ) ≤ 5 * ((min (P.q - P.r₁) kp : ℕ) : ℝ) := by exact_mod_cast h0
    linarith only [hr]
  have hfL_4 : ((P.wL : ℝ) + (P.w₂ : ℝ)) / 4 ≤ (fL : ℝ) := by
    have h0 : P.wL + P.w₂ ≤ 4 * fL := by dsimp [fL]; omega
    have hr : (P.wL : ℝ) + (P.w₂ : ℝ) ≤ 4 * (fL : ℝ) := by exact_mod_cast h0
    linarith only [hr]
  have hfR_3 : (P.wR : ℝ) / 3 ≤ (fR : ℝ) := by
    have h0 : P.wR ≤ 3 * fR := by dsimp [fR]; omega
    have hr : (P.wR : ℝ) ≤ 3 * (fR : ℝ) := by exact_mod_cast h0
    linarith only [hr]
  have homit_le : omitA ≤ a ^ 2 := by
    have h1 : (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd) ≤ (a - bd) * (a - bd) := by
      have hfLa : fL ≤ a := by dsimp [fL]; omega
      have hfb : fL - bd ≤ a - bd := by omega
      calc (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
          ≤ (a - bd) * (a - bd - fR) + (a - bd) * (fR - bd) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hfb) _
        _ = (a - bd) * ((a - bd - fR) + (fR - bd)) := (Nat.mul_add _ _ _).symm
        _ ≤ (a - bd) * (a - bd) := Nat.mul_le_mul_left _ (by omega)
    exact h1.trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
  rw [min_eq_right homit_le]
  have hbd_le : (bd : ℝ) ≤ (N : ℝ) / 400 := by
    have hd_r : (P.d : ℝ) ≤ (P.m₁ : ℝ) := Nat.cast_le.mpr hd_lt.le
    have h1 : (N : ℝ) / (Dε : ℝ) ≤ (N : ℝ) / 1000 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
    have hbd_r : (bd : ℝ) = 2 * (P.d : ℝ) + 1 := by simp [bd]
    linarith only [hd_r, hm1_D, h1, hN10k, hbd_r]
  have habd : 98 / 100 * (N : ℝ) ≤ ((a - bd : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.cast_le.mp (show (bd : ℝ) ≤ (a : ℝ) by
      linarith only [hbd_le, ha_ge, hNpos]))]
    linarith only [hbd_le, ha_ge]
  have hfL_ge : (fL : ℝ) - (bd : ℝ) ≤ ((fL - bd : ℕ) : ℝ) := by
    rcases le_or_gt bd fL with h | h
    · rw [Nat.cast_sub h]
    · rw [show fL - bd = 0 by omega, Nat.cast_zero]
      linarith only [show (fL : ℝ) < (bd : ℝ) from Nat.cast_lt.mpr h]
  have hfR_ge : (fR : ℝ) - (bd : ℝ) ≤ ((fR - bd : ℕ) : ℝ) := by
    rcases le_or_gt bd fR with h | h
    · rw [Nat.cast_sub h]
    · rw [show fR - bd = 0 by omega, Nat.cast_zero]
      linarith only [show (fR : ℝ) < (bd : ℝ) from Nat.cast_lt.mpr h]
  have homit2 : (19 / 100 * ((P.wL : ℝ) + (P.w₂ : ℝ) + (P.wR : ℝ)) - 2 * (bd : ℝ)) * (N : ℝ) ≤
      (omitA : ℝ) := by
    dsimp only [omitA]; push_cast
    have p2 : 98 / 100 * (N : ℝ) * ((fR : ℝ) - (bd : ℝ)) ≤
        ((a - bd : ℕ) : ℝ) * ((fR - bd : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hfR_ge (by positivity)).trans
        (mul_le_mul_of_nonneg_right habd (Nat.cast_nonneg (α := ℝ) _))
    rcases le_or_gt (fR : ℝ) (20 / 100 * (N : ℝ)) with hlo | hhi
    · have hac : 78 / 100 * (N : ℝ) ≤ ((a - bd - fR : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.cast_le.mp (show (fR : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
          linarith only [hlo, habd, hNpos]))]
        linarith only [hlo, habd]
      have p1 : ((fL : ℝ) - (bd : ℝ)) * (78 / 100 * (N : ℝ)) ≤
          ((fL - bd : ℕ) : ℝ) * ((a - bd - fR : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_right hfL_ge (by positivity)).trans
          (mul_le_mul_of_nonneg_left hac (Nat.cast_nonneg (α := ℝ) _))
      have m1 := mul_le_mul_of_nonneg_right hfL_4 hNpos.le
      have m2 := mul_le_mul_of_nonneg_right hfR_3 hNpos.le
      nlinarith only [p1, p2, m1, m2, hNpos,
        Nat.cast_nonneg (α := ℝ) P.wL, Nat.cast_nonneg (α := ℝ) P.w₂,
        Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) bd]
    · have p1_nn : (0 : ℝ) ≤ ((fL - bd : ℕ) : ℝ) * ((a - bd - fR : ℕ) : ℝ) := by positivity
      have hwl_N : (P.wL : ℝ) + (P.w₂ : ℝ) ≤ (N : ℝ) :=
        (show (P.wL : ℝ) + (P.w₂ : ℝ) ≤ (a : ℝ) by exact_mod_cast hwl_a).trans ha_le
      have hwr_N : (P.wR : ℝ) ≤ (N : ℝ) := (Nat.cast_le.mpr hwr_a).trans ha_le
      rcases le_or_gt (fR : ℝ) (40 / 100 * (N : ℝ)) with hmid | hbig
      · have hac : 58 / 100 * (N : ℝ) ≤ ((a - bd - fR : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.cast_le.mp (show (fR : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
            linarith only [hmid, habd, hNpos]))]
          linarith only [hmid, habd]
        have p1 : ((fL : ℝ) - (bd : ℝ)) * (58 / 100 * (N : ℝ)) ≤
            ((fL - bd : ℕ) : ℝ) * ((a - bd - fR : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_right hfL_ge (by positivity)).trans
            (mul_le_mul_of_nonneg_left hac (Nat.cast_nonneg (α := ℝ) _))
        have m1 := mul_le_mul_of_nonneg_right hfL_4 hNpos.le
        have m2 := mul_le_mul_of_nonneg_right hfR_3 hNpos.le
        have m3 := mul_le_mul_of_nonneg_right hhi.le hNpos.le
        have m4 := mul_le_mul_of_nonneg_right hwl_N hNpos.le
        nlinarith only [p1, p2, m1, m2, m3, m4, hNpos,
          Nat.cast_nonneg (α := ℝ) P.wL, Nat.cast_nonneg (α := ℝ) P.w₂,
          Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) bd]
      · have m3 := mul_le_mul_of_nonneg_right hbig.le hNpos.le
        have m4 := mul_le_mul_of_nonneg_right hwl_N hNpos.le
        have m5 := mul_le_mul_of_nonneg_right hwr_N hNpos.le
        nlinarith only [p1_nn, p2, m3, m4, m5, hNpos, Nat.cast_nonneg (α := ℝ) bd]
  have htot_coeff : 19 / 100 * (P.g : ℝ) * (N : ℝ) - 2 * (bd : ℝ) * (N : ℝ) ≤
      ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) + (omitA : ℝ) := by
    have hg_eq : (P.g : ℝ) = (P.r₁ : ℝ) + (P.c₁ : ℝ) + (P.r₂p : ℝ) +
        (P.wL : ℝ) + (P.w₂ : ℝ) + (P.wR : ℝ) := by simp [SmallParams.g]; ring
    have h1 : (19 / 100) * ((P.r₁ : ℝ) + (P.c₁ : ℝ) + (P.r₂p : ℝ)) * (N : ℝ) ≤
        ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) := by
      have hm := mul_le_mul
        (show (P.r₁ : ℝ) + (P.c₁ : ℝ) + (P.r₂p : ℝ) / 5 ≤
          (P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ) by linarith only [hkp_5])
        ha_ge (by positivity) (by positivity)
      linarith only [hm,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) P.r₁) hNpos.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) P.c₁) hNpos.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) P.r₂p) hNpos.le]
    linarith only [homit2, h1, show (P.g : ℝ) * (N : ℝ) =
      ((P.r₁ : ℝ) + (P.c₁ : ℝ) + (P.r₂p : ℝ)) * (N : ℝ) +
      ((P.wL : ℝ) + (P.w₂ : ℝ) + (P.wR : ℝ)) * (N : ℝ) by rw [hg_eq]; ring]
  have hm1' := mul_le_mul_of_nonneg_right htot_coeff hlogm_nn
  have hp1 : 19 / 100 * (P.g : ℝ) * (N : ℝ) * (9 / 10 * L) ≤
      19 / 100 * (P.g : ℝ) * (N : ℝ) * Real.log (P.m₁ : ℝ) :=
    mul_le_mul_of_nonneg_left hlogm_ge (by positivity)
  have hp2 : 2 * (bd : ℝ) * (N : ℝ) * Real.log (P.m₁ : ℝ) ≤ 2 * (bd : ℝ) * (N : ℝ) * L :=
    mul_le_mul_of_nonneg_left hlogm_le (by positivity)
  have hbd_eq : 2 * (bd : ℝ) = 4 * (P.d : ℝ) + 2 := by simp [bd]; ring
  have hgNL : 0 ≤ (P.g : ℝ) * (N : ℝ) * L := by positivity
  linarith only [hm1', hp1, hp2, hgNL,
    show 2 * (bd : ℝ) * (N : ℝ) * L = (4 * (P.d : ℝ) + 2) * (N : ℝ) * L by rw [hbd_eq],
    show (19 / 100 * (P.g : ℝ) * (N : ℝ) - 2 * (bd : ℝ) * (N : ℝ)) * Real.log (P.m₁ : ℝ) =
      19 / 100 * (P.g : ℝ) * (N : ℝ) * Real.log (P.m₁ : ℝ) -
      2 * (bd : ℝ) * (N : ℝ) * Real.log (P.m₁ : ℝ) by ring,
    show (((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) + (omitA : ℝ)) *
      Real.log (P.m₁ : ℝ) =
      ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) *
        Real.log (P.m₁ : ℝ) + (omitA : ℝ) * Real.log (P.m₁ : ℝ) by ring]
-- Note: `log_base_tuple_le` only needs to apply when `P.r₂p ≤ P.q - P.r₁ ∧ P.wL + P.w₂ ≤ a ∧
-- P.wR ≤ a` (which holds whenever the fiber is nonempty!). Take that below via `by_cases`?
-- Wait: pass `hvalid_P` in the wrapper below! Even simpler: check `kept ≥ 0.9 N^2` when `g`
-- small!
-- Wait: if `fL` or `fR` is large (`g ≥ N / 10`), `hsave_gd` gives `-1/60 N^2 L`, crushing `d`
-- too!
-- Split `kept`: if `fL ≤ N / 20` and `fR ≤ N / 20`, `kept ≥ (9/10 N)^2 = 81/100 N^2`!

private lemma log_base_caseC56_le {N kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL : 100000 * (Mth : ℝ) ≤ Real.log (N : ℝ))
    (hL_100k : 100000 ≤ Real.log (N : ℝ))
    (h10kL_N : 10000 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ))
    (h10kL1 : 10000 * Real.log (N : ℝ) ≤ (N : ℝ))
    (hN100k : (100000 : ℝ) ≤ (N : ℝ))
    (hD : (1000 : ℝ) ≤ (Dε : ℝ)) (hDpos : (0 : ℝ) < (Dε : ℝ))
    (hm1p : (0 : ℝ) < (P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hq_D : (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hm_lt5 : (P.m₁ : ℝ) < 5 * (N : ℝ) / Real.log (N : ℝ))
    (hm_pk : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ))
    (hm_pk_lo : 9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ))
    (hphi_le : phi N P.m₁ ≤ Real.log (F0 N : ℝ))
    (h5md : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) ≤ 25 * (P.d : ℝ) * (N : ℝ))
    (h60q : 60 * (P.q : ℝ) * Real.log (N : ℝ) ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ))
    (h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) ≤ 11 / 10 * (P.q : ℝ) * (N : ℝ))
    (hsave1_nn : 0 ≤ Sav1)
    (hsave : Sav1 ≥ (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * Real.log (N : ℝ))
    (hkept_or_g : 4 / 5 * (N : ℝ) ^ 2 ≤ (kept : ℝ) ∨ (N : ℝ) / 25 ≤ (P.g : ℝ))
    (hmaster : Real.log LHS ≤ phi N P.m₁ + 1 / 100 * (N : ℝ) * Real.log (N : ℝ) +
      60 * (P.q : ℝ) * Real.log (N : ℝ) +
      2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) +
      5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) +
      1 / 5000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
      (Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)))
    (hq_hi : 120 * Real.log (N : ℝ) < (P.q : ℝ))
    (hc56 : P.m₁ < 2 * Mth * P.g ∨ P.q ≤ 56 * P.d) :
    Real.log LHS ≤ -(3 : ℝ) * (N : ℝ) * Real.log (N : ℝ) + Real.log (F0 N : ℝ) := by
  set L := Real.log (N : ℝ)
  set Sav := Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)
  rcases hc56 with hg_m | hd_q
  · have hM : (0 : ℝ) < (Mth : ℝ) := Nat.cast_pos.mpr Mth_pos
    have hg_lb : 9 / 40 * (N : ℝ) / ((Mth : ℝ) * L) ≤ (P.g : ℝ) := by
      have h1 : (P.m₁ : ℝ) ≤ 2 * (Mth : ℝ) * (P.g : ℝ) := by exact_mod_cast hg_m.le
      rw [div_le_iff₀ (by positivity)]
      have h0 := (div_le_iff₀ hLpos).mp hm_pk_lo; nlinarith only [h0, h1, hLpos]
    have hgNL : 9 / 40 * (N : ℝ) ^ 2 / (Mth : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L := by
      have h0 := (div_le_iff₀ (show 0 < (Mth : ℝ) * L by positivity)).mp hg_lb
      rw [div_le_iff₀ hM]; nlinarith only [h0, hNpos]
    have hcost_q : 111 / 100 * (P.q : ℝ) * (N : ℝ) ≤ 3 / 2000 * (N : ℝ) ^ 2 / (Mth : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq_D hNpos.le) (by norm_num : (0 : ℝ) ≤ 111 / 100)
      have h2 : 111 / 100 * ((N : ℝ) ^ 2 / (Dε : ℝ)) ≤ 3 / 2000 * ((N : ℝ) ^ 2 / (Mth : ℝ)) := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hDpos hM]
        nlinarith only [eight_hundred_mul_Mth_le_Dε, sq_nonneg (N : ℝ)]
      linarith only [h1, h2,
        show 111 / 100 * ((P.q : ℝ) * (N : ℝ)) = 111 / 100 * (P.q : ℝ) * (N : ℝ) by ring,
        show 111 / 100 * ((N : ℝ) / (Dε : ℝ) * (N : ℝ)) =
          111 / 100 * ((N : ℝ) ^ 2 / (Dε : ℝ)) by ring,
        show 3 / 2000 * ((N : ℝ) ^ 2 / (Mth : ℝ)) = 3 / 2000 * (N : ℝ) ^ 2 / (Mth : ℝ) by ring]
    have hN2M_ge : 10000 * ((N : ℝ) * L) ≤ (N : ℝ) ^ 2 / (Mth : ℝ) := by
      rw [le_div_iff₀ hM]
      have t1 : 10000 * (Mth : ℝ) ≤ L := by linarith only [hL, hM]
      have t2 := mul_le_mul_of_nonneg_right t1 hLpos.le
      have t3 : 10000 * (Mth : ℝ) * L ≤ (N : ℝ) := by linarith only [t2, h10kL_N, sq_nonneg L]
      have t4 := mul_le_mul_of_nonneg_left t3 hNpos.le
      linarith only [t4, show 10000 * ((N : ℝ) * L) * (Mth : ℝ) =
        (N : ℝ) * (10000 * (Mth : ℝ) * L) by ring,
        show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    have hpeak_sav : 2 / 1000 * ((N : ℝ) ^ 2 / (Mth : ℝ)) ≤
        Sav - 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L - 1 / 5000 * (P.g : ℝ) * (N : ℝ) * L := by
      rcases hkept_or_g with hkp | hgb
      · rcases le_or_gt (40 * (P.d : ℝ)) (P.g : ℝ) with hdg | hdg
        · have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
              -(1 / 20) * (P.g : ℝ) := by linarith only [hdg]
          have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg hNpos.le hLpos.le)
          have h80 : (80 : ℝ) ≤ (P.g : ℝ) := by
            refine le_trans ?_ hg_lb
            rw [le_div_iff₀ (by positivity)]
            have t : 400 * (Mth : ℝ) ≤ L := by linarith only [hL, hM]
            have m := mul_le_mul_of_nonneg_left t hLpos.le
            linarith only [m, h10kL_N, show L * (400 * (Mth : ℝ)) = 400 * ((Mth : ℝ) * L) by ring,
              show L * L = L ^ 2 by ring]
          have h2NL : 2 * (N : ℝ) * L ≤ 1 / 40 * (P.g : ℝ) * (N : ℝ) * L := by
            nlinarith only [h80, mul_nonneg hNpos.le hLpos.le]
          have hkd : 4 / 25 * (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
            rw [le_div_iff₀ hm1p]
            have t1 : (P.m₁ : ℝ) * L ≤ 5 * (N : ℝ) := (lt_div_iff₀ hLpos).mp hm_lt5 |>.le
            have t2 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ (P.d : ℝ) * (N : ℝ) by positivity)
            have t3 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
            nlinarith only [t2, t3]
          have hd0 : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
            nlinarith only [h5md, hkd, hL_100k, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
          dsimp only [Sav]
          linarith only [hsave, hm, h2NL, hd0, hgNL, mul_nonneg hNpos.le hLpos.le,
            show (0 : ℝ) ≤ (N : ℝ) ^ 2 / (Mth : ℝ) by positivity,
            show 9 / 40 * (N : ℝ) ^ 2 / (Mth : ℝ) = 9 / 40 * ((N : ℝ) ^ 2 / (Mth : ℝ)) by ring,
                        show (1 / 5000 * (P.g : ℝ) -
                          (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
              1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
              ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
            show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) =
              -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]
        · have hkd : 3 / 5 * (P.d : ℝ) * (N : ℝ) * L ≤
              1 / 2 * (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
            rw [le_div_iff₀ hm1p]
            have t1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_pk
            have t2 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ (P.d : ℝ) * (N : ℝ) by positivity)
            have t3 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
            nlinarith only [t2, t3]
          have hmd_sm : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 1 / 100 * (P.d : ℝ) * (N : ℝ) * L := by
            nlinarith only [h5md, hL_100k, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
          have h1 : 3 / 1000 * ((N : ℝ) ^ 2 / (Mth : ℝ)) ≤
              (3 / 5 - 1 / 5000 * 40) * (P.d : ℝ) * (N : ℝ) * L := by
            have t : (P.g : ℝ) / 40 ≤ (P.d : ℝ) := by linarith only [hdg]
            have m := mul_le_mul_of_nonneg_right t (mul_nonneg hNpos.le hLpos.le)
            linarith only [m, hgNL, show (0 : ℝ) ≤ (N : ℝ) ^ 2 / (Mth : ℝ) by positivity,
              show 9 / 40 * (N : ℝ) ^ 2 / (Mth : ℝ) = 9 / 40 * ((N : ℝ) ^ 2 / (Mth : ℝ)) by ring,
              show (P.g : ℝ) / 40 * ((N : ℝ) * L) = 1 / 40 * ((P.g : ℝ) * (N : ℝ) * L) by ring,
              show (P.d : ℝ) * ((N : ℝ) * L) = (P.d : ℝ) * (N : ℝ) * L by ring]
          have hgc : 1 / 5000 * (P.g : ℝ) * (N : ℝ) * L ≤
              1 / 5000 * 40 * (P.d : ℝ) * (N : ℝ) * L := by
            nlinarith only [hdg, mul_nonneg hNpos.le hLpos.le]
          dsimp only [Sav]
          linarith only [hsave1_nn, hkd, hmd_sm, h1, hgc, mul_nonneg hNpos.le hLpos.le,
            show (0 : ℝ) ≤ (N : ℝ) ^ 2 / (Mth : ℝ) by positivity,
                        show (0 : ℝ) ≤ (P.d : ℝ) * (N : ℝ) * L by positivity,
            show 1 / 2 * (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) =
              1 / 2 * ((kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)) by ring]
      · have hd1 : (P.d : ℝ) ≤ (N : ℝ) / 1000 := (Nat.cast_le.mpr hd_lt.le).trans
          (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
        have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
            -(1 / 20) * (P.g : ℝ) := by linarith only [hd1, hgb]
        have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg hNpos.le hLpos.le)
        have h3 : 25 * (P.d : ℝ) * (N : ℝ) + 2 * (N : ℝ) * L ≤
            1 / 40 * (P.g : ℝ) * (N : ℝ) * L := by
          have h0 : 25 * (P.d : ℝ) + 2 * L ≤ 1 / 40 * (P.g : ℝ) * L := by
            have m1 := mul_le_mul_of_nonneg_right hgb hLpos.le
            have m2 := mul_le_mul_of_nonneg_left hL_100k hNpos.le
            linarith only [hd1, m1, m2, hN100k, h10kL1, hLpos]
          nlinarith only [mul_le_mul_of_nonneg_right h0 hNpos.le]
        dsimp only [Sav]
        linarith only [hsave, hm, h5md, h3, hgNL, mul_nonneg hNpos.le hLpos.le,
          show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
          show (0 : ℝ) ≤ (N : ℝ) ^ 2 / (Mth : ℝ) by positivity,
          show 9 / 40 * (N : ℝ) ^ 2 / (Mth : ℝ) = 9 / 40 * ((N : ℝ) ^ 2 / (Mth : ℝ)) by ring,
                    show (1 / 5000 * (P.g : ℝ) -
                      (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
            1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
            ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
          show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) = -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]
    linarith only [hmaster, hphi_le, h60q, h2qm, hcost_q, hpeak_sav, hN2M_ge,
      mul_nonneg hNpos.le hLpos.le,
      show 3 / 2000 * (N : ℝ) ^ 2 / (Mth : ℝ) = 3 / 2000 * ((N : ℝ) ^ 2 / (Mth : ℝ)) by ring]
  · have hqd : (P.q : ℝ) ≤ 56 * (P.d : ℝ) := by exact_mod_cast hd_q
    have hd100 : (100 : ℝ) ≤ (P.d : ℝ) := by linarith only [hq_hi, hqd, hL_100k]
    have hNL_nn := mul_nonneg hNpos.le hLpos.le
    have hdNL : 100 * ((N : ℝ) * L) ≤ (P.d : ℝ) * (N : ℝ) * L := by nlinarith only [hd100, hNL_nn]
    rcases hkept_or_g with hkp | hgb
    · have hkd : 6 / 5 * (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
        rw [le_div_iff₀ hm1p]
        have h1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_pk
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (P.d : ℝ) * (N : ℝ) by positivity)
        have h3 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
        nlinarith only [h2, h3]
      have hqc : 111 / 100 * (P.q : ℝ) * (N : ℝ) ≤ 3 / 5 * (P.d : ℝ) * (N : ℝ) * L := by
        have t : 111 / 100 * (P.q : ℝ) ≤ 3 / 5 * (P.d : ℝ) * L := by
          nlinarith only [hqd, hL_100k, hd100]
        nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
      have hmd_sm : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 1 / 10 * (P.d : ℝ) * (N : ℝ) * L := by
        nlinarith only [h5md, hL_100k, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
      rcases le_or_gt (40 * (P.d : ℝ)) (P.g : ℝ) with hdg | hdg
      · have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
            -(1 / 20) * (P.g : ℝ) := by linarith only [hdg]
        have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
        dsimp only [Sav] at hmaster
        linarith only [hmaster, hphi_le, h60q, h2qm, hqc, hkd, hmd_sm, hsave, hm, hdNL, hNL_nn,
          show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
          show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
            1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
            ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
          show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) =
            -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]
      · have hgc : 1 / 5000 * (P.g : ℝ) * (N : ℝ) * L ≤ 1 / 100 * (P.d : ℝ) * (N : ℝ) * L := by
          nlinarith only [hdg, hNL_nn]
        dsimp only [Sav] at hmaster
        linarith only [hmaster, hphi_le, h60q, h2qm, hqc, hkd, hmd_sm, hgc, hsave1_nn, hdNL, hNL_nn]
    · have hd1 : (P.d : ℝ) ≤ (N : ℝ) / 1000 := (Nat.cast_le.mpr hd_lt.le).trans
        (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
      have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
          -(1 / 20) * (P.g : ℝ) := by linarith only [hd1, hgb]
      have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
      have h2 : 111 / 100 * (P.q : ℝ) * (N : ℝ) + 25 * (P.d : ℝ) * (N : ℝ) ≤
          1 / 100 * (P.g : ℝ) * (N : ℝ) * L := by
        have t : 111 / 100 * (P.q : ℝ) + 25 * (P.d : ℝ) ≤ 1 / 100 * (P.g : ℝ) * L := by
          nlinarith only [hqd, hd1, hgb, hL_100k, hN100k]
        nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
      have hg4k : 4000 * ((N : ℝ) * L) ≤ (P.g : ℝ) * (N : ℝ) * L := by
        have t : (4000 : ℝ) ≤ (P.g : ℝ) := by linarith only [hgb, hN100k]
        nlinarith only [t, hNL_nn]
      dsimp only [Sav] at hmaster
      linarith only [hmaster, hphi_le, h60q, h2qm, h5md, hsave, hm, h2, hg4k, hNL_nn,
        show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
        show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
          1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
          ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
        show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) =
            -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]

private lemma log_base_caseC4_le {N kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL_100k : 100000 ≤ Real.log (N : ℝ)) (hN100k : (100000 : ℝ) ≤ (N : ℝ))
    (hD : (1000 : ℝ) ≤ (Dε : ℝ)) (hm1p : (0 : ℝ) < (P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hm_pk : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ))
    (hphi_le : phi N P.m₁ ≤ Real.log (F0 N : ℝ))
    (h5md : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) ≤ 25 * (P.d : ℝ) * (N : ℝ))
    (h60q : 60 * (P.q : ℝ) * Real.log (N : ℝ) ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ))
    (h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) ≤ 11 / 10 * (P.q : ℝ) * (N : ℝ))
    (hsave1_nn : 0 ≤ Sav1)
    (hsave : Sav1 ≥ (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * Real.log (N : ℝ))
    (hkept_or_g : 4 / 5 * (N : ℝ) ^ 2 ≤ (kept : ℝ) ∨ (N : ℝ) / 25 ≤ (P.g : ℝ))
    (hd_only : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) -
        (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) ≤ 0 ∨ (N : ℝ) / 25 ≤ (P.g : ℝ))
    (hmaster : Real.log LHS ≤ phi N P.m₁ + 1 / 100 * (N : ℝ) * Real.log (N : ℝ) +
      60 * (P.q : ℝ) * Real.log (N : ℝ) + 2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) +
      5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) +
      1 / 5000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
      (Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)))
    (hq_hi : 120 * Real.log (N : ℝ) < (P.q : ℝ))
    (hg_q : P.q ≤ 168 * P.g) :
    Real.log LHS ≤ -(3 : ℝ) * (N : ℝ) * Real.log (N : ℝ) + Real.log (F0 N : ℝ) := by
  set L := Real.log (N : ℝ)
  have hNL_nn := mul_nonneg hNpos.le hLpos.le
  have hqr : (P.q : ℝ) ≤ 168 * (P.g : ℝ) := by exact_mod_cast hg_q
  have hg50 : (1000 : ℝ) < (P.g : ℝ) := by linarith only [hq_hi, hqr, hL_100k]
  rcases (Or.inr trivial : False ∨ True) with h | _
  · exact h.elim
  · rcases hkept_or_g with hkp | hgb
    · rcases le_or_gt (40 * (P.d : ℝ)) (P.g : ℝ) with hdg | hdg
      · have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
            -(1 / 20) * (P.g : ℝ) := by linarith only [hdg]
        have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
        have h2 : 111 / 100 * (P.q : ℝ) * (N : ℝ) ≤ 1 / 100 * (P.g : ℝ) * (N : ℝ) * L := by
          have t : 111 / 100 * (P.q : ℝ) ≤ 1 / 100 * (P.g : ℝ) * L := by
            nlinarith only [hqr, hL_100k, hg50]
          nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
        have hgNL : 1000 * ((N : ℝ) * L) ≤ (P.g : ℝ) * (N : ℝ) * L := by
          nlinarith only [hg50, hNL_nn]
        rcases hd_only with hd0 | hgb2
        · linarith only [hmaster, hphi_le, h60q, h2qm, hsave, hm, h2, hd0, hgNL, hNL_nn,
            show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
              1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
              ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
            show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) =
              -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]
        · have hd1 : (P.d : ℝ) ≤ (N : ℝ) / 1000 := (Nat.cast_le.mpr hd_lt.le).trans
            (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
          have h3 : 25 * (P.d : ℝ) * (N : ℝ) ≤ 1 / 100 * (P.g : ℝ) * (N : ℝ) * L := by
            have t : 25 * (P.d : ℝ) ≤ 1 / 100 * (P.g : ℝ) * L := by
              nlinarith only [hd1, hgb2, hL_100k, hN100k]
            nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
          have hg4k : 4000 * ((N : ℝ) * L) ≤ (P.g : ℝ) * (N : ℝ) * L := by
            have t : (4000 : ℝ) ≤ (P.g : ℝ) := by linarith only [hgb2, hN100k]
            nlinarith only [t, hNL_nn]
          linarith only [hmaster, hphi_le, h60q, h2qm, hsave, hm, h2, h5md, h3, hg4k, hNL_nn,
            show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
            show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
              1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
              ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
            show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) =
              -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]
      · have hd2 : (25 : ℝ) ≤ (P.d : ℝ) := by linarith only [hg50, hdg]
        have hkd : (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
          rw [le_div_iff₀ hm1p]
          have h1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_pk
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (P.d : ℝ) * (N : ℝ) by positivity)
          have h3 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
          nlinarith only [h2, h3]
        have c1 : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 1 / 10 * (P.d : ℝ) * (N : ℝ) * L := by
          nlinarith only [h5md, hL_100k, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
        have c2 : 111 / 100 * (P.q : ℝ) * (N : ℝ) ≤ 1 / 2 * (P.d : ℝ) * (N : ℝ) * L := by
          have t : 111 / 100 * (P.q : ℝ) ≤ 1 / 2 * (P.d : ℝ) * L := by
            nlinarith only [hqr, hdg, hL_100k, hd2]
          nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
        have c3 : 1 / 5000 * (P.g : ℝ) * (N : ℝ) * L ≤ 1 / 100 * (P.d : ℝ) * (N : ℝ) * L := by
          nlinarith only [hdg, hNL_nn]
        have hdNL : 25 * ((N : ℝ) * L) ≤ (P.d : ℝ) * (N : ℝ) * L := by nlinarith only [hd2, hNL_nn]
        linarith only [hmaster, hphi_le, h60q, h2qm, hsave1_nn, hkd, c1, c2, c3, hdNL, hNL_nn]
    · have hd1 : (P.d : ℝ) ≤ (N : ℝ) / 1000 := (Nat.cast_le.mpr hd_lt.le).trans
        (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
      have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
          -(1 / 20) * (P.g : ℝ) := by linarith only [hd1, hgb]
      have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
      have h2 : 111 / 100 * (P.q : ℝ) * (N : ℝ) + 25 * (P.d : ℝ) * (N : ℝ) ≤
          1 / 100 * (P.g : ℝ) * (N : ℝ) * L := by
        have t : 111 / 100 * (P.q : ℝ) + 25 * (P.d : ℝ) ≤ 1 / 100 * (P.g : ℝ) * L := by
          nlinarith only [hqr, hd1, hgb, hL_100k, hN100k]
        nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
      have hgNL : 1000 * ((N : ℝ) * L) ≤ (P.g : ℝ) * (N : ℝ) * L := by nlinarith only [hg50, hNL_nn]
      linarith only [hmaster, hphi_le, h60q, h2qm, hsave, hm, h5md, h2, hgNL, hNL_nn,
        show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
        show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
          1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
          ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
        show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) = -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]

private lemma log_base_gd_nonpos_le {N kept : ℕ} (P : SmallParams) {Sav1 : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL_100k : 100000 ≤ Real.log (N : ℝ)) (hD : (1000 : ℝ) ≤ (Dε : ℝ))
    (hm1p : (0 : ℝ) < (P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hm_lt5 : (P.m₁ : ℝ) < 5 * (N : ℝ) / Real.log (N : ℝ))
    (h5md : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) ≤ 25 * (P.d : ℝ) * (N : ℝ))
    (hsave1_nn : 0 ≤ Sav1)
    (hsave : Sav1 ≥ (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * Real.log (N : ℝ))
    (hkept_or_g : 4 / 5 * (N : ℝ) ^ 2 ≤ (kept : ℝ) ∨ (N : ℝ) / 25 ≤ (P.g : ℝ)) :
    5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) +
      1 / 5000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
      (Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)) ≤
      -(1 / 1000) * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
      1 / 2 * ((kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)) + 2 * (N : ℝ) * Real.log (N : ℝ) := by
  set L := Real.log (N : ℝ)
  have hNL_nn := mul_nonneg hNpos.le hLpos.le
  rcases hkept_or_g with hkp | hgb
  · have hkd_ge : 4 / 25 * (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
      rw [le_div_iff₀ hm1p]
      have h1 : (P.m₁ : ℝ) * L ≤ 5 * (N : ℝ) := (lt_div_iff₀ hLpos).mp hm_lt5 |>.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (P.d : ℝ) * (N : ℝ) by positivity)
      have h3 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
      nlinarith only [h2, h3]
    have hmd_sm : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 1 / 100 * (P.d : ℝ) * (N : ℝ) * L := by
      nlinarith only [h5md, hL_100k, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
    rcases le_or_gt (40 * (P.d : ℝ)) (P.g : ℝ) with hdg | hdg
    · have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
          -(1 / 20) * (P.g : ℝ) := by linarith only [hdg]
      have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
      linarith only [hsave, hm, hmd_sm, hkd_ge,
        show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
        show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
        show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
          1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
          ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
        show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) = -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]
    · have h1 : (1 / 5000 + 1 / 1000) * (P.g : ℝ) + 1 / 100 * (P.d : ℝ) ≤
          2 / 25 * (P.d : ℝ) := by linarith only [hdg]
      have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
      linarith only [hsave1_nn, hm, hmd_sm, hkd_ge, hNL_nn,
        show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
        show ((1 / 5000 + 1 / 1000) * (P.g : ℝ) + 1 / 100 * (P.d : ℝ)) * ((N : ℝ) * L) =
          1 / 5000 * (P.g : ℝ) * (N : ℝ) * L + 1 / 1000 * (P.g : ℝ) * (N : ℝ) * L +
          1 / 100 * (P.d : ℝ) * (N : ℝ) * L by ring,
        show 2 / 25 * (P.d : ℝ) * ((N : ℝ) * L) = 2 / 25 * (P.d : ℝ) * (N : ℝ) * L by ring]
  · have hd1 : (P.d : ℝ) ≤ (N : ℝ) / 1000 := (Nat.cast_le.mpr hd_lt.le).trans
      (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
    have h1 : 1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ)) ≤
        -(1 / 20) * (P.g : ℝ) := by linarith only [hd1, hgb]
    have hm := mul_le_mul_of_nonneg_right h1 hNL_nn
    have h3 : 25 * (P.d : ℝ) * (N : ℝ) ≤ 1 / 100 * (P.g : ℝ) * (N : ℝ) * L := by
      have t : 25 * (P.d : ℝ) ≤ 1 / 100 * (P.g : ℝ) * L := by
        nlinarith only [hd1, hgb, hL_100k, hNpos]
      nlinarith only [mul_le_mul_of_nonneg_right t hNpos.le]
    linarith only [hsave, hm, h5md, h3,
      show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
      show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity,
      show (1 / 5000 * (P.g : ℝ) - (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ))) * ((N : ℝ) * L) =
        1 / 5000 * (P.g : ℝ) * (N : ℝ) * L -
        ((1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * L + 2 * (N : ℝ) * L) by ring,
      show -(1 / 20) * (P.g : ℝ) * ((N : ℝ) * L) = -(1 / 20) * (P.g : ℝ) * (N : ℝ) * L by ring]

private lemma log_base_caseC_le {N kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL : 100000 * (Mth : ℝ) ≤ Real.log (N : ℝ))
    (hL_100k : 100000 ≤ Real.log (N : ℝ))
    (h10kL_N : 10000 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ))
    (h10kL1 : 10000 * Real.log (N : ℝ) ≤ (N : ℝ))
    (hN100k : (100000 : ℝ) ≤ (N : ℝ))
    (hD : (1000 : ℝ) ≤ (Dε : ℝ)) (hDpos : (0 : ℝ) < (Dε : ℝ))
    (hm1 : 1 ≤ P.m₁) (hm1p : (0 : ℝ) < (P.m₁ : ℝ)) (hm1_N : P.m₁ < N) (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hq_D : (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hq6 : (P.q : ℝ) ≤ (N : ℝ) / 1000000)
    (hm_lt5 : (P.m₁ : ℝ) < 5 * (N : ℝ) / Real.log (N : ℝ))
    (hgap_lo : ∀ m : ℕ, 1 ≤ m → (m : ℝ) < 9 / 20 * (N : ℝ) / Real.log (N : ℝ) →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2)
    (hgap_hi : ∀ m : ℕ, 11 / 20 * (N : ℝ) / Real.log (N : ℝ) < (m : ℝ) → m < N →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2)
    (hsave1_nn : 0 ≤ Sav1)
    (hsave : Sav1 ≥ (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * Real.log (N : ℝ))
    (hkept_or_g : 4 / 5 * (N : ℝ) ^ 2 ≤ (kept : ℝ) ∨ (N : ℝ) / 25 ≤ (P.g : ℝ))
    (hmaster : Real.log LHS ≤ phi N P.m₁ + 1 / 100 * (N : ℝ) * Real.log (N : ℝ) +
      60 * (P.q : ℝ) * Real.log (N : ℝ) +
      2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) +
      5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) +
      1 / 5000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
      (Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)))
    (hbase : IsBaseTuple N P)
    (hoffcrit : ¬ (9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ) ∧
      (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ) ∧
      (P.q : ℝ) ≤ 120 * Real.log (N : ℝ))) :
    Real.log LHS ≤ -(3 : ℝ) * (N : ℝ) * Real.log (N : ℝ) + Real.log (F0 N : ℝ) := by
  set L := Real.log (N : ℝ)
  set Sav := Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)
  have _ := hsave1_nn; have _ := hsave
  have h5md : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 25 * (P.d : ℝ) * (N : ℝ) := by
    have h1 : (P.m₁ : ℝ) * L ≤ 5 * (N : ℝ) := (lt_div_iff₀ hLpos).mp hm_lt5 |>.le
    nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) P.d)]
  have hgd_nonpos := log_base_gd_nonpos_le P hNpos hLpos hL_100k hD hm1p hd_lt hm1_D hm_lt5 h5md
    hsave1_nn hsave hkept_or_g
  have h60q : 60 * (P.q : ℝ) * L ≤ 1 / 100 * (P.q : ℝ) * (N : ℝ) := by
    have t : 6000 * L ≤ (N : ℝ) := by linarith only [h10kL1, hLpos]
    have m := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) P.q)
    linarith only [m, show (P.q : ℝ) * (6000 * L) = 6000 * ((P.q : ℝ) * L) by ring]
  have hoff_peak : (phi N P.m₁ - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2) →
      Real.log LHS ≤ -(3 : ℝ) * (N : ℝ) * L + Real.log (F0 N : ℝ) := fun hgap => by
    have h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * L ≤ 1 / 1000 * (N : ℝ) ^ 2 := by
      have h1 : (P.m₁ : ℝ) * L ≤ 5 * (N : ℝ) := (lt_div_iff₀ hLpos).mp hm_lt5 |>.le
      nlinarith only [mul_le_mul hq6 h1 (by positivity) (by positivity)]
    have h3NL : 6 * (N : ℝ) * L ≤ 1 / 1000 * (N : ℝ) ^ 2 := by
      have m := mul_le_mul_of_nonneg_left h10kL1 hNpos.le
      linarith only [m, sq_nonneg (N : ℝ),
        show (N : ℝ) * (10000 * L) = 10000 * ((N : ℝ) * L) by ring,
        show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    have h60q' : 60 * (P.q : ℝ) * L ≤ 1 / 1000 * (N : ℝ) ^ 2 := by
      have m := mul_le_mul_of_nonneg_right hq6 hNpos.le
      nlinarith only [h60q, m, sq_nonneg (N : ℝ)]
    dsimp only [Sav] at hmaster
    linarith only [hmaster, hgap, h2qm, h3NL, h60q', hgd_nonpos, mul_nonneg hNpos.le hLpos.le,
      sq_nonneg (N : ℝ), show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
      show (0 : ℝ) ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) by positivity]
  by_cases hm_pk : (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / L
  swap
  · push Not at hm_pk; exact hoff_peak (hgap_hi P.m₁ hm_pk hm1_N)
  by_cases hm_pk_lo : 9 / 20 * (N : ℝ) / L ≤ (P.m₁ : ℝ)
  swap
  · push Not at hm_pk_lo; exact hoff_peak (hgap_lo P.m₁ hm1 hm_pk_lo)
  have hphi_le : phi N P.m₁ ≤ Real.log (F0 N : ℝ) := phi_le_log_F0 hm1 hm1_N
  have h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * L ≤ 11 / 10 * (P.q : ℝ) * (N : ℝ) := by
    have h1 : (P.m₁ : ℝ) * L ≤ 11 / 20 * (N : ℝ) := (le_div_iff₀ hLpos).mp hm_pk
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) P.q)]
  have hd_only : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L - (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) ≤ 0 ∨
      (N : ℝ) / 25 ≤ (P.g : ℝ) := by
    rcases hkept_or_g with hkp | hgb
    · left
      have hkd : 4 / 25 * (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
        rw [le_div_iff₀ hm1p]
        have h1 : (P.m₁ : ℝ) * L ≤ 5 * (N : ℝ) := (lt_div_iff₀ hLpos).mp hm_lt5 |>.le
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (P.d : ℝ) * (N : ℝ) by positivity)
        have h3 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
        nlinarith only [h2, h3]
      nlinarith only [h5md, hkd, hL_100k, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le]
    · exact Or.inr hgb
  have hq_hi : 120 * L < (P.q : ℝ) := by
    by_contra hle; push Not at hle; exact hoffcrit ⟨hm_pk_lo, hm_pk, hle⟩
  rcases hbase with hlo | hhi | hq0 | hg_q | hg_m | hd_q
  · exact hoff_peak (hgap_lo P.m₁ hm1 hlo)
  · exact hoff_peak (hgap_hi P.m₁ hhi hm1_N)
  · exfalso; rw [hq0, Nat.cast_zero] at hq_hi; linarith only [hq_hi, hLpos]
  · exact log_base_caseC4_le P hNpos hLpos hL_100k hN100k hD hm1p hd_lt hm1_D hm_pk hphi_le
      h5md h60q h2qm hsave1_nn hsave hkept_or_g hd_only hmaster hq_hi hg_q
  · exact log_base_caseC56_le P hNpos hLpos hL hL_100k h10kL_N h10kL1 hN100k hD hDpos
      hm1p hd_lt hm1_D hq_D hm_lt5 hm_pk hm_pk_lo hphi_le h5md h60q h2qm hsave1_nn hsave
      hkept_or_g hmaster hq_hi (Or.inl hg_m)
  · exact log_base_caseC56_le P hNpos hLpos hL hL_100k h10kL_N h10kL1 hN100k hD hDpos
      hm1p hd_lt hm1_D hq_D hm_lt5 hm_pk hm_pk_lo hphi_le h5md h60q h2qm hsave1_nn hsave
      hkept_or_g hmaster hq_hi (Or.inr hd_q)

private lemma log_base_caseA_le {N a kept : ℕ} (P : SmallParams) {LHS Sav1 : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (hL_100k : 100000 ≤ Real.log (N : ℝ))
    (h10kL1 : 10000 * Real.log (N : ℝ) ≤ (N : ℝ))
    (hD : (1000 : ℝ) ≤ (Dε : ℝ))
    (hm1 : 1 ≤ P.m₁) (hm1p : (0 : ℝ) < (P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hq_D : (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ))
    (hq_a : (P.q : ℝ) ≤ (a : ℝ)) (ha_le : (a : ℝ) ≤ (N : ℝ))
    (hm_vlo : (P.m₁ : ℝ) ≤ (N : ℝ) / (10 * Real.log (N : ℝ)))
    (hgap : phi N P.m₁ - Real.log (F0 N : ℝ) ≤
      -(1 / 5) * (N : ℝ) ^ 2 * Real.log ((N : ℝ) / ((P.m₁ : ℝ) * Real.log (N : ℝ))))
    (hsave : Sav1 ≥ (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * Real.log (N : ℝ))
    (hkept_or_g : 4 / 5 * (N : ℝ) ^ 2 ≤ (kept : ℝ) ∨ (N : ℝ) / 25 ≤ (P.g : ℝ))
    (hkept_nn : 0 ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ))
    (hpre : Real.log LHS ≤ phi N P.m₁ + 1 / 100 * (N : ℝ) * Real.log (N : ℝ) +
      1 / 10000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) +
      2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) +
      5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) +
      (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) -
      Sav1 - (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)) :
    Real.log LHS ≤ -(3 : ℝ) * (N : ℝ) * Real.log (N : ℝ) + Real.log (F0 N : ℝ) := by
  set L := Real.log (N : ℝ)
  set c' := (N : ℝ) / ((P.m₁ : ℝ) * L)
  have hc'10 : 10 ≤ c' := by
    dsimp [c']; rw [le_div_iff₀ (by positivity)]
    have h0 := (le_div_iff₀ (show (0 : ℝ) < 10 * L by positivity)).mp hm_vlo
    linarith only [h0, show 10 * ((P.m₁ : ℝ) * L) = (P.m₁ : ℝ) * (10 * L) by ring]
  have hlogc : (2 : ℝ) ≤ Real.log c' :=
    (le_trans (by norm_num) log_ten_gt.le).trans (Real.log_le_log (by norm_num) hc'10)
  have hsm := mul_le_mul_of_nonneg_right
    (small_m1_inflation hNpos (Nat.one_le_cast.mpr hm1) (Nat.cast_nonneg (α := ℝ) P.q)
      hq_D (Nat.cast_nonneg (α := ℝ) P.g) (by linarith only [hL_100k]) hc'10) hNpos.le
  have hnn : 0 ≤ Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ ((P.g : ℝ) + 2) / (P.m₁ : ℝ) by positivity])
  have hinf_gen : ∀ u x : ℝ, u ≤ (N : ℝ) → 0 ≤ u → 0 ≤ x → x ≤ (P.g : ℝ) + 2 →
      (P.q : ℝ) * u * Real.log (1 + x / (P.m₁ : ℝ)) ≤
        3 * (N : ℝ) ^ 2 / (Dε : ℝ) * Real.log c' + 1 / 20 * (P.g : ℝ) * (N : ℝ) * L := by
    intro u x hu hu0 hx0 hx
    have hll : Real.log (1 + x / (P.m₁ : ℝ)) ≤ Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) :=
      Real.log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_right hx hm1p.le) 1)
    calc (P.q : ℝ) * u * Real.log (1 + x / (P.m₁ : ℝ))
        ≤ (P.q : ℝ) * u * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hll (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.q) hu0)
      _ ≤ (P.q : ℝ) * (N : ℝ) * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) P.q)) hnn
      _ = (P.q : ℝ) * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) * (N : ℝ) := by ring
      _ ≤ _ := hsm.trans (le_of_eq (by ring))
  have hinf1 := hinf_gen (P.q : ℝ) ((P.g : ℝ) + 2) (hq_a.trans ha_le)
    (Nat.cast_nonneg (α := ℝ) P.q) (by positivity) le_rfl
  rw [← sq] at hinf1
  have hinf2 := hinf_gen (a : ℝ) ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) ha_le
    (Nat.cast_nonneg (α := ℝ) a) (by positivity) (by
      dsimp [SmallParams.g]; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) P.r₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
        Nat.cast_nonneg (α := ℝ) P.wL, Nat.cast_nonneg (α := ℝ) P.w₂])
  have hinf3 := hinf_gen (a : ℝ) ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) ha_le
    (Nat.cast_nonneg (α := ℝ) a) (by positivity) (by
      dsimp [SmallParams.g]; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) P.c₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
        Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂])
  have hmL10 : (P.m₁ : ℝ) * L ≤ (N : ℝ) / 10 := by
    have h0 := (le_div_iff₀ (show (0 : ℝ) < 10 * L by positivity)).mp hm_vlo
    linarith only [h0, show (P.m₁ : ℝ) * (10 * L) = 10 * ((P.m₁ : ℝ) * L) by ring]
  have h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * L ≤ 1 / 5000 * (N : ℝ) ^ 2 := by
    have h2 : (P.q : ℝ) ≤ (N : ℝ) / 1000 := hq_D.trans
      (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
    have hm := mul_le_mul h2 hmL10 (by positivity) (by positivity)
    linarith only [hm, show (P.q : ℝ) * ((P.m₁ : ℝ) * L) = (P.q : ℝ) * (P.m₁ : ℝ) * L by ring,
      show (N : ℝ) / 1000 * ((N : ℝ) / 10) = 1 / 10000 * (N : ℝ) ^ 2 by ring]
  have h5md : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 1 / 2 * (P.d : ℝ) * (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hmL10 (Nat.cast_nonneg (α := ℝ) P.d)
    linarith only [hm, show (P.m₁ : ℝ) * L * (P.d : ℝ) = (P.m₁ : ℝ) * (P.d : ℝ) * L by ring,
      show (N : ℝ) / 10 * (P.d : ℝ) = 1 / 10 * ((P.d : ℝ) * (N : ℝ)) by ring]
  have h9D : 9 * ((N : ℝ) ^ 2 / (Dε : ℝ) * Real.log c') ≤
      1 / 100 * ((N : ℝ) ^ 2 * Real.log c') := by
    have h1 : (N : ℝ) ^ 2 / (Dε : ℝ) ≤ (N : ℝ) ^ 2 / 1000 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hD
    have hcl : 0 ≤ Real.log c' := by linarith only [hlogc]
    have hm := mul_le_mul_of_nonneg_right h1 hcl
    linarith only [hm, mul_nonneg (sq_nonneg (N : ℝ)) hcl,
      show (N : ℝ) ^ 2 / 1000 * Real.log c' = 1 / 1000 * ((N : ℝ) ^ 2 * Real.log c') by ring]
  have hgd_net : 1 / 10000 * (P.g : ℝ) * (N : ℝ) * L + 3 / 20 * (P.g : ℝ) * (N : ℝ) * L +
      1 / 2 * (P.d : ℝ) * (N : ℝ) - Sav1 - (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) ≤
      2 * (N : ℝ) * L := by
    rcases hkept_or_g with hkp | hgb
    · have hkd : 8 * (P.d : ℝ) * (N : ℝ) * L ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by
        rw [le_div_iff₀ hm1p]
        have m1 := mul_le_mul_of_nonneg_left hmL10
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
        have m2 := mul_le_mul_of_nonneg_right hkp (Nat.cast_nonneg (α := ℝ) P.d)
        linarith only [m1, m2,
          show (P.d : ℝ) * (N : ℝ) * ((P.m₁ : ℝ) * L) =
            (P.d : ℝ) * (N : ℝ) * L * (P.m₁ : ℝ) by ring,
          show (P.d : ℝ) * (N : ℝ) * ((N : ℝ) / 10) = 1 / 10 * ((N : ℝ) ^ 2 * (P.d : ℝ)) by ring,
          show 4 / 5 * (N : ℝ) ^ 2 * (P.d : ℝ) = 4 / 5 * ((N : ℝ) ^ 2 * (P.d : ℝ)) by ring]
      have hdNL : (P.d : ℝ) * (N : ℝ) ≤ (P.d : ℝ) * (N : ℝ) * L := by
        have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith only [hL_100k])
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
        linarith only [m, show (P.d : ℝ) * (N : ℝ) * 1 = (P.d : ℝ) * (N : ℝ) by ring]
      linarith only [hsave, hkd, hdNL, show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
        show (0 : ℝ) ≤ (P.d : ℝ) * (N : ℝ) * L by positivity]
    · have hD6 : (1000000 : ℝ) ≤ (Dε : ℝ) := million_le_Dε
      have hd_sm : (P.d : ℝ) ≤ (N : ℝ) / 1000000 := (Nat.cast_le.mpr hd_lt.le).trans
        (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6))
      have hdg : 5 * (P.d : ℝ) ≤ 1 / 100 * (P.g : ℝ) := by linarith only [hd_sm, hgb, hNpos]
      have hm := mul_le_mul_of_nonneg_right hdg (mul_nonneg hNpos.le hLpos.le)
      have hdNL : (P.d : ℝ) * (N : ℝ) ≤ (P.d : ℝ) * (N : ℝ) * L := by
        have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith only [hL_100k])
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.d) hNpos.le)
        linarith only [m, show (P.d : ℝ) * (N : ℝ) * 1 = (P.d : ℝ) * (N : ℝ) by ring]
      linarith only [hsave, hkept_nn, hm, hdNL,
        show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
        show (0 : ℝ) ≤ (P.d : ℝ) * (N : ℝ) * L by positivity]
  have h3NL : 3 * (N : ℝ) * L ≤ 1 / 100 * (N : ℝ) ^ 2 := by
    have m := mul_le_mul_of_nonneg_left h10kL1 hNpos.le
    linarith only [m, sq_nonneg (N : ℝ),
      show (N : ℝ) * (10000 * L) = 10000 * ((N : ℝ) * L) by ring,
      show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  have hc2 := mul_le_mul_of_nonneg_left hlogc (sq_nonneg (N : ℝ))
  change phi N P.m₁ - Real.log (F0 N : ℝ) ≤ -(1 / 5) * (N : ℝ) ^ 2 * Real.log c' at hgap
  linarith only [hpre, hinf1, hinf2, hinf3, h2qm, h5md, h9D, hgd_net, h3NL, hc2, hgap,
    sq_nonneg (N : ℝ), mul_nonneg hNpos.le hLpos.le,
    show 3 * (N : ℝ) ^ 2 / (Dε : ℝ) * Real.log c' =
      3 * ((N : ℝ) ^ 2 / (Dε : ℝ) * Real.log c') by ring,
    show -(1 / 5) * (N : ℝ) ^ 2 * Real.log c' = -(1 / 5) * ((N : ℝ) ^ 2 * Real.log c') by ring,
    show (N : ℝ) ^ 2 * 2 = 2 * (N : ℝ) ^ 2 by ring]

private lemma log_base_inf_lin_le {N a : ℕ} (P : SmallParams)
    (hLpos : 0 < Real.log (N : ℝ)) (hm1p : (0 : ℝ) < (P.m₁ : ℝ))
    (hq6 : (P.q : ℝ) ≤ (N : ℝ) / 1000000) (hq_a : (P.q : ℝ) ≤ (a : ℝ))
    (ha_le : (a : ℝ) ≤ (N : ℝ))
    (hm_gt10 : (N : ℝ) / (10 * Real.log (N : ℝ)) < (P.m₁ : ℝ)) :
    (P.q : ℝ) ^ 2 * Real.log (1 + ((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * Real.log (1 + ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) ≤
      1 / 10000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) +
      60 * (P.q : ℝ) * Real.log (N : ℝ) := by
  set L := Real.log (N : ℝ)
  have hll : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x / (P.m₁ : ℝ)) ≤ x / (P.m₁ : ℝ) := fun x hx => by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x / (P.m₁ : ℝ) by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (hll ((P.g : ℝ) + 2) (by positivity)) (sq_nonneg (P.q : ℝ))
  have h2 := mul_le_mul_of_nonneg_left (hll ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) (by positivity))
    (by positivity : 0 ≤ (P.q : ℝ) * (a : ℝ))
  have h3 := mul_le_mul_of_nonneg_left (hll ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) (by positivity))
    (by positivity : 0 ≤ (P.q : ℝ) * (a : ℝ))
  have hc_g : (P.c₁ : ℝ) + (P.wR : ℝ) + 1 ≤ (P.g : ℝ) + 2 := by
    dsimp only [SmallParams.g]; push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) P.r₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
      Nat.cast_nonneg (α := ℝ) P.wL, Nat.cast_nonneg (α := ℝ) P.w₂]
  have hr_g : (P.r₁ : ℝ) + (P.wL : ℝ) + 1 ≤ (P.g : ℝ) + 2 := by
    dsimp only [SmallParams.g]; push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) P.c₁, Nat.cast_nonneg (α := ℝ) P.r₂p,
      Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
  have hsum : (P.q : ℝ) ^ 2 * (((P.g : ℝ) + 2) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * (((P.c₁ : ℝ) + (P.wR : ℝ) + 1) / (P.m₁ : ℝ)) +
      (P.q : ℝ) * (a : ℝ) * (((P.r₁ : ℝ) + (P.wL : ℝ) + 1) / (P.m₁ : ℝ)) ≤
      3 * (P.q : ℝ) * (N : ℝ) * ((P.g : ℝ) + 2) / (P.m₁ : ℝ) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hm1p.le
    have hqN : (P.q : ℝ) ≤ (N : ℝ) := hq_a.trans ha_le
    have s1 : (P.q : ℝ) ^ 2 * ((P.g : ℝ) + 2) ≤ (P.q : ℝ) * (N : ℝ) * ((P.g : ℝ) + 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqN (Nat.cast_nonneg (α := ℝ) P.q)) (by positivity)
    have s2 : (P.q : ℝ) * (a : ℝ) * ((P.c₁ : ℝ) + (P.wR : ℝ) + 1) ≤
        (P.q : ℝ) * (N : ℝ) * ((P.g : ℝ) + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg (α := ℝ) P.q)) hc_g
        (by positivity) (by positivity)
    have s3 : (P.q : ℝ) * (a : ℝ) * ((P.r₁ : ℝ) + (P.wL : ℝ) + 1) ≤
        (P.q : ℝ) * (N : ℝ) * ((P.g : ℝ) + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg (α := ℝ) P.q)) hr_g
        (by positivity) (by positivity)
    linarith only [s1, s2, s3]
  have hNm : (N : ℝ) / (P.m₁ : ℝ) ≤ 10 * L := by
    rw [div_le_iff₀ hm1p]
    have h0 := (div_lt_iff₀ (show (0 : ℝ) < 10 * L by positivity)).mp hm_gt10
    linarith only [h0, show 10 * L * (P.m₁ : ℝ) = (P.m₁ : ℝ) * (10 * L) by ring]
  have hsplit : 3 * (P.q : ℝ) * (N : ℝ) * ((P.g : ℝ) + 2) / (P.m₁ : ℝ) =
      (3 * (P.q : ℝ) * (P.g : ℝ) + 6 * (P.q : ℝ)) * ((N : ℝ) / (P.m₁ : ℝ)) := by ring
  have hstep := mul_le_mul_of_nonneg_left hNm
    (show 0 ≤ 3 * (P.q : ℝ) * (P.g : ℝ) + 6 * (P.q : ℝ) by positivity)
  have hqg2 : 30 * (P.q : ℝ) * (P.g : ℝ) * L ≤ 1 / 10000 * (P.g : ℝ) * (N : ℝ) * L := by
    have hm := mul_le_mul_of_nonneg_right hq6
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.g) hLpos.le)
    linarith only [hm, show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
      show (P.q : ℝ) * ((P.g : ℝ) * L) = (P.q : ℝ) * (P.g : ℝ) * L by ring,
      show (N : ℝ) / 1000000 * ((P.g : ℝ) * L) =
        1 / 1000000 * ((P.g : ℝ) * (N : ℝ) * L) by ring]
  linarith only [h1, h2, h3, hsum, hsplit, hstep, hqg2,
    show (3 * (P.q : ℝ) * (P.g : ℝ) + 6 * (P.q : ℝ)) * (10 * L) =
      30 * (P.q : ℝ) * (P.g : ℝ) * L + 60 * (P.q : ℝ) * L by ring]

private lemma log_base_caseB_le {N : ℕ} (P : SmallParams) {LHS Sav : ℝ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hLpos : 0 < Real.log (N : ℝ))
    (h10kL1 : 10000 * Real.log (N : ℝ) ≤ (N : ℝ)) (hD : (1000 : ℝ) ≤ (Dε : ℝ))
    (hm1p : (0 : ℝ) < (P.m₁ : ℝ)) (hd_lt : P.d < P.m₁)
    (hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ)) (hq6 : (P.q : ℝ) ≤ (N : ℝ) / 1000000)
    (hm_vhi : 5 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ))
    (hgap_vhi : ∀ m : ℕ, 5 * (N : ℝ) / Real.log (N : ℝ) ≤ (m : ℝ) → m ≤ N / 3 →
      phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 2) * (m : ℝ) * (N : ℝ) * Real.log (N : ℝ))
    (hSav_nn : 0 ≤ Sav)
    (hSav_ge : (1 / 6 * (P.g : ℝ) - 4 * (P.d : ℝ) - 2) * (N : ℝ) * Real.log (N : ℝ) ≤ Sav)
    (hmaster : Real.log LHS ≤ phi N P.m₁ + 1 / 100 * (N : ℝ) * Real.log (N : ℝ) +
      60 * (P.q : ℝ) * Real.log (N : ℝ) + 2 * (P.q : ℝ) * (P.m₁ : ℝ) * Real.log (N : ℝ) +
      5 * (P.m₁ : ℝ) * (P.d : ℝ) * Real.log (N : ℝ) +
      1 / 5000 * (P.g : ℝ) * (N : ℝ) * Real.log (N : ℝ) - Sav) :
    Real.log LHS ≤ -(3 : ℝ) * (N : ℝ) * Real.log (N : ℝ) + Real.log (F0 N : ℝ) := by
  set L := Real.log (N : ℝ)
  have hm3 : P.m₁ ≤ N / 3 := by
    have h1 : (P.m₁ : ℝ) ≤ (N : ℝ) / 1000 := hm1_D.trans
      (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
    have h2 : 3 * P.m₁ ≤ N := Nat.cast_le.mp (show ((3 * P.m₁ : ℕ) : ℝ) ≤ (N : ℝ) by
      push_cast; linarith only [h1, hNpos])
    omega
  have hgap := hgap_vhi P.m₁ hm_vhi hm3
  have h5md : 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L ≤ 1 / 200 * (P.m₁ : ℝ) * (N : ℝ) * L := by
    have hd1 : (P.d : ℝ) ≤ (N : ℝ) / 1000 := (Nat.cast_le.mpr hd_lt.le).trans
      (hm1_D.trans (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD))
    have hm := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hm1p.le hLpos.le)
    linarith only [hm,
      show (P.m₁ : ℝ) * L * (P.d : ℝ) = (P.m₁ : ℝ) * (P.d : ℝ) * L by ring,
      show (P.m₁ : ℝ) * L * ((N : ℝ) / 1000) = 1 / 1000 * ((P.m₁ : ℝ) * (N : ℝ) * L) by ring]
  have h2qm : 2 * (P.q : ℝ) * (P.m₁ : ℝ) * L ≤ 1 / 500 * (P.m₁ : ℝ) * (N : ℝ) * L := by
    have hm := mul_le_mul_of_nonneg_right hq6 (mul_nonneg hm1p.le hLpos.le)
    linarith only [hm, show (0 : ℝ) ≤ (P.m₁ : ℝ) * (N : ℝ) * L by positivity,
      show (P.q : ℝ) * ((P.m₁ : ℝ) * L) = (P.q : ℝ) * (P.m₁ : ℝ) * L by ring,
      show (N : ℝ) / 1000000 * ((P.m₁ : ℝ) * L) =
        1 / 1000000 * ((P.m₁ : ℝ) * (N : ℝ) * L) by ring]
  have h60q : 60 * (P.q : ℝ) * L ≤ 1 / 10 * (N : ℝ) * L := by
    have hm := mul_le_mul_of_nonneg_right hq6 hLpos.le
    linarith only [hm, mul_nonneg hNpos.le hLpos.le,
      show (N : ℝ) / 1000000 * L = 1 / 1000000 * ((N : ℝ) * L) by ring]
  have hg_part : 1 / 5000 * (P.g : ℝ) * (N : ℝ) * L - Sav ≤
      1 / 100 * (P.m₁ : ℝ) * (N : ℝ) * L + 2 * (N : ℝ) * L := by
    rcases le_or_gt (P.g : ℝ) (30 * (P.m₁ : ℝ)) with h30 | h30
    · have hm := mul_le_mul_of_nonneg_right h30 (mul_nonneg hNpos.le hLpos.le)
      nlinarith only [hSav_nn, hm, show (0 : ℝ) ≤ (P.m₁ : ℝ) * (N : ℝ) * L by positivity,
        mul_nonneg hNpos.le hLpos.le]
    · have hd_m : (P.d : ℝ) ≤ (P.m₁ : ℝ) := Nat.cast_le.mpr hd_lt.le
      have h1 : 1 / 5000 * (P.g : ℝ) - 1 / 6 * (P.g : ℝ) + 4 * (P.d : ℝ) ≤ 0 := by
        linarith only [h30, hd_m]
      have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg hNpos.le hLpos.le)
      nlinarith only [hSav_ge, hm, show (0 : ℝ) ≤ (P.m₁ : ℝ) * (N : ℝ) * L by positivity,
        mul_nonneg hNpos.le hLpos.le]
  have hmNL : 5 * (N : ℝ) ^ 2 ≤ (P.m₁ : ℝ) * (N : ℝ) * L := by
    have h0 := (div_le_iff₀ hLpos).mp hm_vhi
    have hm := mul_le_mul_of_nonneg_right h0 hNpos.le
    linarith only [hm, show (P.m₁ : ℝ) * L * (N : ℝ) = (P.m₁ : ℝ) * (N : ℝ) * L by ring,
      show 5 * (N : ℝ) * (N : ℝ) = 5 * (N : ℝ) ^ 2 by ring]
  have hNL_n2 : (N : ℝ) * L ≤ 1 / 100 * (N : ℝ) ^ 2 := by
    have m := mul_le_mul_of_nonneg_left h10kL1 hNpos.le
    linarith only [m, sq_nonneg (N : ℝ),
      show (N : ℝ) * (10000 * L) = 10000 * ((N : ℝ) * L) by ring,
      show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  linarith only [hmaster, hgap, h5md, h2qm, h60q, hg_part, hmNL, hNL_n2, sq_nonneg (N : ℝ),
    show (0 : ℝ) ≤ (P.m₁ : ℝ) * (N : ℝ) * L by positivity, mul_nonneg hNpos.le hLpos.le]

lemma log_base_tuple_le {N : ℕ}
    (hL : 100000 * (Mth : ℝ) ≤ Real.log (N : ℝ))
    (hNL4 : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ))
    (hgaps :
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) < 9 / 20 * (N : ℝ) / Real.log (N : ℝ) →
        phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (N : ℝ) / (10 * Real.log (N : ℝ)) →
        phi N m - Real.log (F0 N : ℝ) ≤
          -(1 / 5) * (N : ℝ) ^ 2 * Real.log ((N : ℝ) / ((m : ℝ) * Real.log (N : ℝ)))) ∧
      (∀ m : ℕ, 11 / 20 * (N : ℝ) / Real.log (N : ℝ) < (m : ℝ) → m < N →
        phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 300) * (N : ℝ) ^ 2) ∧
      (∀ m : ℕ, 5 * (N : ℝ) / Real.log (N : ℝ) ≤ (m : ℝ) → m ≤ N / 3 →
        phi N m - Real.log (F0 N : ℝ) ≤ -(1 / 2) * (m : ℝ) * (N : ℝ) * Real.log (N : ℝ)))
    (P : SmallParams) (hm1 : 1 ≤ P.m₁)
    (hm1_ge : (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (P.m₁ : ℝ))
    (hm_sm : Dε * (P.m₁ + P.q) ≤ N) (hd_lt : P.d < P.m₁)
    (hr1_q : P.r₁ ≤ P.q) (hc1_q : P.c₁ ≤ P.q)
    (hvalid : P.r₂p ≤ P.q - P.r₁ ∧ P.wL + P.w₂ ≤ N - P.m₁ - P.q ∧ P.wR ≤ N - P.m₁ - P.q)
    (hbase : IsBaseTuple N P)
    (hoffcrit : ¬ (9 / 20 * (N : ℝ) / Real.log (N : ℝ) ≤ (P.m₁ : ℝ) ∧
      (P.m₁ : ℝ) ≤ 11 / 20 * (N : ℝ) / Real.log (N : ℝ) ∧
      (P.q : ℝ) ≤ 120 * Real.log (N : ℝ))) :
    let a := N - P.m₁ - P.q
    let kp := (P.r₂p + 4) / 5
    let fL := max ((P.wL + 2) / 3) P.w₂
    let fR := (P.wR + 2) / 3
    let bd := 2 * P.d + 1
    let kept := (a - bd - fL) * (a - bd - fR)
    let omitA := (fL - bd) * (a - bd - fR) + (a - bd) * (fR - bd)
    ((commonMul N P * (2 ^ (3 * N) * N ^ (2 * (kp + fL + fR)) *
      (P.m₁ + P.r₁ + P.wL + 1) ^ ((P.q - P.r₁ - kp) * a) *
      (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept)) : ℕ) : ℝ) ≤
      Real.exp (-(3 : ℝ) * (N : ℝ) * Real.log (N : ℝ)) * (F0 N : ℝ) := by
  intro a kp fL fR bd kept omitA
  set L := Real.log (N : ℝ)
  have hL_100k : 100000 ≤ L := by
    have : (1 : ℝ) ≤ (Mth : ℝ) := Nat.one_le_cast.mpr Mth_pos; nlinarith
  have hLpos : 0 < L := by linarith only [hL_100k]
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos hLpos 4) hNL4
  have h10kL_N : 10000 * L ^ 2 ≤ (N : ℝ) := by
    have t1 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_100k]
    have t2 := mul_le_mul_of_nonneg_right t1 (sq_nonneg L)
    linarith only [t2, hNL4, show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have h10kL1 : 10000 * L ≤ (N : ℝ) := by
    have t : L ≤ L ^ 2 := by nlinarith only [hL_100k]
    linarith only [t, h10kL_N]
  have hN100k : (100000 : ℝ) ≤ (N : ℝ) := by linarith only [h10kL1, hL_100k]
  have hN2 : 2 ≤ N := Nat.cast_le.mp (show (2 : ℝ) ≤ (N : ℝ) by linarith only [hN100k])
  have hD : (1000 : ℝ) ≤ (Dε : ℝ) := thousand_le_Dε
  have hDpos : (0 : ℝ) < (Dε : ℝ) := by linarith
  have hmq_le : (P.m₁ : ℝ) + (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ) := by
    rw [le_div_iff₀ hDpos]; exact_mod_cast (by linarith : (P.m₁ + P.q) * Dε ≤ N)
  have hm1_D : (P.m₁ : ℝ) ≤ (N : ℝ) / (Dε : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.q]
  have hq_D : (P.q : ℝ) ≤ (N : ℝ) / (Dε : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.m₁]
  have hm1_N : P.m₁ < N := Nat.cast_lt.mp (lt_of_le_of_lt hm1_D
    (by rw [div_lt_iff₀ hDpos]; nlinarith))
  have ha_eq : (a : ℝ) = (N : ℝ) - (P.m₁ : ℝ) - (P.q : ℝ) := by
    have hmqN : P.m₁ + P.q ≤ N := by
      have : (N : ℝ) / (Dε : ℝ) ≤ (N : ℝ) :=
        div_le_self hNpos.le (by linarith : (1 : ℝ) ≤ (Dε : ℝ))
      exact_mod_cast hmq_le.trans this
    rw [show a = N - (P.m₁ + P.q) by omega, Nat.cast_sub hmqN]; push_cast; ring
  have ha_ge : 99 / 100 * (N : ℝ) ≤ (a : ℝ) := by
    have : (N : ℝ) / (Dε : ℝ) ≤ (N : ℝ) / 1000 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
    linarith
  have ha_le : (a : ℝ) ≤ (N : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) P.m₁, Nat.cast_nonneg (α := ℝ) P.q]
  have hlogm_ge : 9 / 10 * L ≤ Real.log (P.m₁ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hm1_ge
    rw [Real.log_div hNpos.ne' (by positivity), Real.log_pow] at h1; push_cast at h1
    have h2 : Real.log L ≤ L / 20 := by
      have := Real.log_le_sub_one_of_pos (show 0 < L / 100 by positivity)
      rw [Real.log_div hLpos.ne' (by norm_num)] at this
      have : Real.log (100 : ℝ) < 10 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h := Real.exp_one_gt_d9
        have h5 : (100 : ℝ) < Real.exp 1 ^ (10 : ℕ) := by
          have : (2 : ℝ) ^ (10 : ℕ) ≤ Real.exp 1 ^ (10 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 10
          linarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
        rwa [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h5
      linarith
    linarith
  have hlogm_nn : 0 ≤ Real.log (P.m₁ : ℝ) := by linarith
  have hmd_pos : 1 ≤ P.m₁ - P.d := by omega
  have hF0_pos : (0 : ℝ) < (F0 N : ℝ) := Nat.cast_pos.mpr (F0_pos hN2)
  set LHS : ℝ := ((commonMul N P * (2 ^ (3 * N) * N ^ (2 * (kp + fL + fR)) *
    (P.m₁ + P.r₁ + P.wL + 1) ^ ((P.q - P.r₁ - kp) * a) *
    (P.m₁ - P.d) ^ kept * P.m₁ ^ (a ^ 2 - omitA - kept)) : ℕ) : ℝ)
  have hLHS_pos : 0 < LHS := by
    dsimp [LHS, commonMul]; push_cast; positivity
  rw [← Real.log_le_log_iff hLHS_pos (by positivity),
    Real.log_mul (by positivity) hF0_pos.ne', Real.log_exp]
  -- If `fL ≥ a` or `fR ≥ a`, cap: actually if `P.g ≥ N / 2`, `(a^2 - omitA)` already saves `N^2 L
  -- / 10`!
  -- Universal log expansion of `LHS`:
  have ha1 : 1 ≤ a := Nat.one_le_cast.mp (show (1 : ℝ) ≤ (a : ℝ) by linarith only [ha_ge, hN100k])
  have hlog_LHS := log_LHS_base_le P hNpos hLpos hm1 hd_lt hr1_q hc1_q hm1_N ha1
    hvalid.2.1 hvalid.2.2 ha_eq
  dsimp only at hlog_LHS
  have hlogm_le : Real.log (P.m₁ : ℝ) ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr hm1) (Nat.cast_le.mpr hm1_N.le)
  have hsave := log_base_save_gd_le P hNpos hLpos (by linarith only [hN100k]) hD hd_lt hm1_D
    hvalid.1 hvalid.2.1 hvalid.2.2 ha_ge ha_le hlogm_ge hlogm_le
  dsimp only at hsave
  have hkept_or_g : 4 / 5 * (N : ℝ) ^ 2 ≤ (kept : ℝ) ∨ (N : ℝ) / 25 ≤ (P.g : ℝ) := by
    by_cases hfg : (fL : ℝ) ≤ (N : ℝ) / 20 ∧ (fR : ℝ) ≤ (N : ℝ) / 20
    · left
      have hbd_s : (bd : ℝ) ≤ (N : ℝ) / 400 := by
        have hd_r : (P.d : ℝ) ≤ (P.m₁ : ℝ) := Nat.cast_le.mpr hd_lt.le
        have h1 : (N : ℝ) / (Dε : ℝ) ≤ (N : ℝ) / 1000 :=
          div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
        have hbd_r : (bd : ℝ) = 2 * (P.d : ℝ) + 1 := by simp [bd]
        linarith only [hd_r, hm1_D, h1, hN100k, hbd_r]
      have h1 : 9 / 10 * (N : ℝ) ≤ ((a - bd - fL : ℕ) : ℝ) := by
        have e1 : bd ≤ a := Nat.cast_le.mp (show (bd : ℝ) ≤ (a : ℝ) by
          linarith only [hbd_s, ha_ge, hNpos])
        have e2 : fL ≤ a - bd := Nat.cast_le.mp (show (fL : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
          rw [Nat.cast_sub e1]; linarith only [hfg.1, hbd_s, ha_ge, hNpos])
        rw [Nat.cast_sub e2, Nat.cast_sub e1]; linarith only [hfg.1, hbd_s, ha_ge]
      have h2 : 9 / 10 * (N : ℝ) ≤ ((a - bd - fR : ℕ) : ℝ) := by
        have e1 : bd ≤ a := Nat.cast_le.mp (show (bd : ℝ) ≤ (a : ℝ) by
          linarith only [hbd_s, ha_ge, hNpos])
        have e2 : fR ≤ a - bd := Nat.cast_le.mp (show (fR : ℝ) ≤ ((a - bd : ℕ) : ℝ) by
          rw [Nat.cast_sub e1]; linarith only [hfg.2, hbd_s, ha_ge, hNpos])
        rw [Nat.cast_sub e2, Nat.cast_sub e1]; linarith only [hfg.2, hbd_s, ha_ge]
      dsimp only [kept]; push_cast
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [hm, sq_nonneg (N : ℝ),
        show 9 / 10 * (N : ℝ) * (9 / 10 * (N : ℝ)) = 81 / 100 * (N : ℝ) ^ 2 by ring]
    · right
      have hsr : (fL : ℝ) + (fR : ℝ) ≤ (P.g : ℝ) + 2 := by
        exact_mod_cast (show fL + fR ≤ P.g + 2 by dsimp [fL, fR, SmallParams.g]; omega)
      have hgt : (N : ℝ) / 20 < (fL : ℝ) + (fR : ℝ) := by
        by_cases h1 : (fL : ℝ) ≤ (N : ℝ) / 20
        · have h2 : (N : ℝ) / 20 < (fR : ℝ) := lt_of_not_ge fun h2 => hfg ⟨h1, h2⟩
          linarith only [h2, Nat.cast_nonneg (α := ℝ) fL]
        · linarith only [not_le.mp h1, Nat.cast_nonneg (α := ℝ) fR]
      linarith only [hsr, hgt, hN100k]
  have hm1p : (0 : ℝ) < (P.m₁ : ℝ) := Nat.cast_pos.mpr hm1
  have hq_a : (P.q : ℝ) ≤ (a : ℝ) := by
    have h1 : (N : ℝ) / (Dε : ℝ) ≤ (N : ℝ) / 1000 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) hD
    linarith only [hq_D, h1, ha_ge, hNpos]
  have hov_fixed : 13 * (N : ℝ) + 18 * L + 2 * (P.m₁ : ℝ) * L ≤ 1 / 100 * (N : ℝ) * L := by
    have h1 : (P.m₁ : ℝ) ≤ (N : ℝ) / 1000 := hm1_D.trans
      (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD)
    have c1 := mul_le_mul_of_nonneg_right h1 hLpos.le
    have c2 := mul_le_mul_of_nonneg_left hL_100k hNpos.le
    have c3 : (18 : ℝ) ≤ 1 / 1000 * (N : ℝ) := by linarith only [hN100k]
    have c4 := mul_le_mul_of_nonneg_right c3 hLpos.le
    linarith only [c1, c2, c4,
      show (N : ℝ) / 1000 * L = 1 / 1000 * ((N : ℝ) * L) by ring,
      show (N : ℝ) * 100000 = 100000 * (N : ℝ) by ring,
      show (N : ℝ) * L = 1 * ((N : ℝ) * L) by ring]
  have hD6 : (1000000 : ℝ) ≤ (Dε : ℝ) := million_le_Dε
  have hq6 : (P.q : ℝ) ≤ (N : ℝ) / 1000000 := hq_D.trans
    (div_le_div_of_nonneg_left hNpos.le (by norm_num) hD6)
  have hov_g : 2 * (P.g : ℝ) * L + 2 * (P.q : ℝ) * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) * L ≤
      1 / 10000 * (P.g : ℝ) * (N : ℝ) * L := by
    have hrc : (P.r₁ : ℝ) + (P.c₁ : ℝ) ≤ (P.g : ℝ) := by
      dsimp [SmallParams.g]; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) P.r₂p, Nat.cast_nonneg (α := ℝ) P.wL,
        Nat.cast_nonneg (α := ℝ) P.wR, Nat.cast_nonneg (α := ℝ) P.w₂]
    have h1 : 2 * (P.q : ℝ) * ((P.r₁ : ℝ) + (P.c₁ : ℝ)) ≤
        2 / 1000000 * (P.g : ℝ) * (N : ℝ) := by
      have hm := mul_le_mul hq6 hrc (by positivity) (by positivity)
      linarith only [hm,
        show (N : ℝ) / 1000000 * (P.g : ℝ) = 1 / 1000000 * ((P.g : ℝ) * (N : ℝ)) by ring]
    have m1 := mul_le_mul_of_nonneg_right h1 hLpos.le
    have h2 : (2 : ℝ) ≤ 1 / 20000 * (N : ℝ) := by linarith only [hN100k]
    have m2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.g) hLpos.le)
    linarith only [m1, m2, show (0 : ℝ) ≤ (P.g : ℝ) * (N : ℝ) * L by positivity,
      show 2 * ((P.g : ℝ) * L) = 2 * (P.g : ℝ) * L by ring,
      show 1 / 20000 * (N : ℝ) * ((P.g : ℝ) * L) = 1 / 20000 * (P.g : ℝ) * (N : ℝ) * L by ring]
  have h6d : 6 * (P.d : ℝ) * L ≤ (P.m₁ : ℝ) * (P.d : ℝ) * L := by
    have h6m : (6 : ℝ) ≤ (P.m₁ : ℝ) := le_trans
      (by rw [le_div_iff₀ (sq_pos_of_pos hLpos)]; linarith only [h10kL_N, sq_nonneg L]) hm1_ge
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h6m (Nat.cast_nonneg (α := ℝ) P.d)) hLpos.le
  have hsave_nn : 0 ≤ ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) *
      Real.log (P.m₁ : ℝ) + ((min (a ^ 2) omitA : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) := by positivity
  have hkept_nn : 0 ≤ (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := by positivity
  -- Case A: `m₁ ≤ N / (10 * L)`!
  rcases le_or_gt (P.m₁ : ℝ) ((N : ℝ) / (10 * L)) with hm_vlo | hm_gt10
  · exact log_base_caseA_le P hNpos hLpos hL_100k h10kL1 hD hm1 hm1p hd_lt hm1_D hq_D hq_a ha_le
      hm_vlo (hgaps.2.1 P.m₁ hm1 hm_vlo) hsave hkept_or_g hkept_nn
      (by linarith only [hlog_LHS, hov_fixed, hov_g, h6d])
  -- Linearize `log (1 + x / m₁) ≤ x / m₁` for all `m₁ > N / (10 * L)`.
  have hinf_lin := log_base_inf_lin_le P hLpos hm1p hq6 hq_a ha_le hm_gt10
  set Sav := ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) *
      Real.log (P.m₁ : ℝ) +
    ((min (a ^ 2) omitA : ℕ) : ℝ) * Real.log (P.m₁ : ℝ) +
    (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ)
  have hmaster : Real.log LHS ≤ phi N P.m₁ + 1 / 100 * (N : ℝ) * L + 60 * (P.q : ℝ) * L +
      2 * (P.q : ℝ) * (P.m₁ : ℝ) * L + 5 * (P.m₁ : ℝ) * (P.d : ℝ) * L +
      1 / 5000 * (P.g : ℝ) * (N : ℝ) * L - Sav := by
    set Sav1 := ((P.r₁ : ℝ) + (P.c₁ : ℝ) + ((min (P.q - P.r₁) kp : ℕ) : ℝ)) * (a : ℝ) *
        Real.log (P.m₁ : ℝ) + ((min (a ^ 2) omitA : ℕ) : ℝ) * Real.log (P.m₁ : ℝ)
    have hSav_eq : Sav = Sav1 + (kept : ℝ) * (P.d : ℝ) / (P.m₁ : ℝ) := rfl
    have he1 : (2 * (P.g : ℝ) + 6 * (P.d : ℝ) + 18) * L =
        2 * (P.g : ℝ) * L + 6 * (P.d : ℝ) * L + 18 * L := by ring
    have he2 : 2 * (P.m₁ : ℝ) * (2 * (P.d : ℝ) + 1) * L =
        4 * (P.m₁ : ℝ) * (P.d : ℝ) * L + 2 * (P.m₁ : ℝ) * L := by ring
    linarith only [hlog_LHS, hSav_eq, he1, he2, hov_fixed, hov_g, h6d, hinf_lin]
  -- Case B: `m₁ ≥ 5 * N / L`.
  rcases le_or_gt (5 * (N : ℝ) / L) (P.m₁ : ℝ) with hm_vhi | hm_lt5
  · exact log_base_caseB_le P hNpos hLpos h10kL1 hD hm1p hd_lt hm1_D hq6 hm_vhi hgaps.2.2.2
      (add_nonneg hsave_nn hkept_nn) (by linarith only [hsave, hkept_nn]) hmaster
  -- Case C: `N / (10 * L) < m₁ < 5 * N / L`!
  exact log_base_caseC_le P hNpos hLpos hL hL_100k h10kL_N h10kL1 hN100k hD hDpos
    hm1 hm1p hm1_N hd_lt hm1_D hq_D hq6 hm_lt5 hgaps.1 hgaps.2.2.1 hsave_nn hsave hkept_or_g
    hmaster hbase hoffcrit


/-- Number of distinct `SmallParams` tuples with all coordinates `≤ N` is at most `(N + 1) ^ 9`. -/
lemma card_smallParams_image_le {N : ℕ} {α : Type*}
    (T : Finset α) (f : α → SmallParams)
    (hb : ∀ o ∈ T, (f o).m₁ ≤ N ∧ (f o).q ≤ N ∧ (f o).r₁ ≤ N ∧ (f o).c₁ ≤ N ∧
      (f o).r₂p ≤ N ∧ (f o).wL ≤ N ∧ (f o).wR ≤ N ∧ (f o).w₂ ≤ N ∧ (f o).d ≤ N) :
    (T.image f).card ≤ (N + 1) ^ 9 := by
  let g : SmallParams → Fin 9 → Fin (N + 1) := fun P i =>
    let v := match i.1 with
      | 0 => P.m₁ | 1 => P.q | 2 => P.r₁ | 3 => P.c₁ | 4 => P.r₂p
      | 5 => P.wL | 6 => P.wR | 7 => P.w₂ | _ => P.d
    if hv : v < N + 1 then ⟨v, hv⟩ else ⟨0, Nat.zero_lt_succ N⟩
  have hinj : Set.InjOn g ((T.image f : Finset SmallParams) : Set SmallParams) := by
    intro P₁ h₁ P₂ h₂ heq
    rcases Finset.mem_image.mp h₁ with ⟨o₁, ho₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨o₂, ho₂, rfl⟩
    rcases hP₁ : f o₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    rcases hP₂ : f o₂ with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
    have b₁ := hb o₁ ho₁; have b₂ := hb o₂ ho₂
    rw [hP₁] at b₁ heq; rw [hP₂] at b₂ heq
    have step : ∀ (k : Fin 9) {u v : ℕ}, u ≤ N → v ≤ N →
        (g ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ k =
          if h : u < N + 1 then ⟨u, h⟩ else ⟨0, Nat.zero_lt_succ N⟩) →
        (g ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ k =
          if h : v < N + 1 then ⟨v, h⟩ else ⟨0, Nat.zero_lt_succ N⟩) →
        u = v := fun k {u v} hu hv e₁ e₂ => by
      have hc := congr_arg Fin.val ((e₁.symm.trans (congr_fun heq k)).trans e₂)
      rwa [dif_pos (Nat.lt_succ_of_le hu), dif_pos (Nat.lt_succ_of_le hv)] at hc
    have e0 : a0 = c0 := step 0 b₁.1 b₂.1 rfl rfl
    have e1 : a1 = c1 := step 1 b₁.2.1 b₂.2.1 rfl rfl
    have e2 : a2 = c2 := step 2 b₁.2.2.1 b₂.2.2.1 rfl rfl
    have e3 : a3 = c3 := step 3 b₁.2.2.2.1 b₂.2.2.2.1 rfl rfl
    have e4 : a4 = c4 := step 4 b₁.2.2.2.2.1 b₂.2.2.2.2.1 rfl rfl
    have e5 : a5 = c5 := step 5 b₁.2.2.2.2.2.1 b₂.2.2.2.2.2.1 rfl rfl
    have e6 : a6 = c6 := step 6 b₁.2.2.2.2.2.2.1 b₂.2.2.2.2.2.2.1 rfl rfl
    have e7 : a7 = c7 := step 7 b₁.2.2.2.2.2.2.2.1 b₂.2.2.2.2.2.2.2.1 rfl rfl
    have e8 : a8 = c8 := step 8 b₁.2.2.2.2.2.2.2.2 b₂.2.2.2.2.2.2.2.2 rfl rfl
    subst e0 e1 e2 e3 e4 e5 e6 e7 e8; rfl
  calc (T.image f).card = ((T.image f).image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin 9 → Fin (N + 1)) := Finset.card_le_univ _
    _ = (N + 1) ^ 9 := by simp

end SmallM

end Mathoverflow357489

end
