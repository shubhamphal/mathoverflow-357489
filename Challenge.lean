module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Challenge definitions and theorems for MathOverflow 357489

Pure-Mathlib statement module for John C. Baez's conjecture (MathOverflow 357489, April 14, 2020)
that asymptotically almost all finite semigroups, up to isomorphism, are nilpotent of degree `3`,
together with its explicit exponential convergence rate, strict index-`3` nilpotency refinement,
equivalence-class variant (up to isomorphism and anti-isomorphism, OEIS A001423), and the
self-contained Kleitman-Rothschild-Spencer theorem (1976, OEIS A023814).
-/

@[expose] public section

namespace Mathoverflow357489

open Filter Topology

/-- Associativity of a binary operation on `Fin n`. -/
def Assoc {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := ∀ a b c, m (m a b) c = m a (m b c)

/-- Nilpotency of degree `3`: associativity together with a constant value for all triple
products. -/
def Nil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := Assoc m ∧ ∃ z, ∀ a b c, m (m a b) c = z

/-- The number of isomorphism classes of binary operations on `Fin n` with property `P`. -/
noncomputable def classes (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b))

/-- Two binary operations on `Fin n` are isomorphic. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- Reversed (opposite) binary operation on `Fin N`. -/
def flipOp {N : ℕ} (op : Fin N → Fin N → Fin N) : Fin N → Fin N → Fin N := fun a b => op b a

/-- Strict index-`3` nilpotency: `3`-nilpotent and non-null. -/
def StrictNil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop :=
  Assoc m ∧ ∃ z, (∀ a b c, m (m a b) c = z) ∧ ∃ a b, m a b ≠ z

/-- Equivalence of operations on `Fin n` up to isomorphism or anti-isomorphism. -/
def EquivOrAnti {n : ℕ} (m₁ m₂ : Fin n → Fin n → Fin n) : Prop :=
  Iso m₁ m₂ ∨ Iso m₁ (flipOp m₂)

/-- Number of equivalence classes up to isomorphism and anti-isomorphism (OEIS A001423). -/
noncomputable def equivClasses (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} => EquivOrAnti m₁.1 m₂.1)

/-- Number of labelled `3`-nilpotent semigroups on `Fin n`. -/
noncomputable def labelledNil3 (n : ℕ) : ℕ := Nat.card {m : Fin n → Fin n → Fin n // Nil3 m}

/-- Number of labelled semigroups on `Fin n` (OEIS A023814). -/
noncomputable def labelledSemigroups (n : ℕ) : ℕ := Nat.card {m : Fin n → Fin n → Fin n // Assoc m}

/-- MathOverflow 357489 (Baez's conjecture, OEIS A027851). -/
theorem mathoverflow_357489 :
    Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) := by
  sorry

/-- Quantitative exponential convergence rate for MathOverflow 357489. -/
theorem eventually_classesNonNil3_div_le : ∀ᶠ n : ℕ in atTop,
    ((classes n Assoc - classes n Nil3 : ℕ) : ℝ) / (classes n Nil3 : ℝ) ≤
      Real.exp (-(1 / 3) * (n : ℝ)) := by
  sorry

/-- Strict index-`3` nilpotent isomorphism classes have asymptotic density `1`. -/
theorem classesStrictNil3_tendsto_one :
    Tendsto (fun n : ℕ => (classes n StrictNil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) := by
  sorry

/-- `3`-nilpotent equivalence classes (OEIS A001423) have asymptotic density `1`. -/
theorem equivClassesNil3_tendsto_one :
    Tendsto (fun n : ℕ => (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ)) atTop (𝓝 1) := by
  sorry

/-- Self-contained Kleitman-Rothschild-Spencer theorem (1976, OEIS A023814). -/
theorem labelledNil3_tendsto_one :
    Tendsto (fun n : ℕ => (labelledNil3 n : ℝ) / (labelledSemigroups n : ℝ)) atTop (𝓝 1) := by
  sorry

/-- Quantitative exponential rate for labelled non-`3`-nilpotent semigroups. -/
theorem eventually_labelledNonNil3_div_le : ∀ᶠ n : ℕ in atTop,
    ((labelledSemigroups n - labelledNil3 n : ℕ) : ℝ) / (labelledNil3 n : ℝ) ≤
      Real.exp (-(4 / 5) * (n : ℝ)) := by
  sorry

end Mathoverflow357489

end
