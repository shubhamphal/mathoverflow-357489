# Almost All Finite Semigroups Are Nilpotent of Degree 3 (MathOverflow 357489)

Complete, self-contained Lean 4 formalization and companion AMS LaTeX paper
(`paper/mathoverflow_357489.tex`, `paper/mathoverflow_357489.pdf`) resolving
[MathOverflow Question 357489](https://mathoverflow.net/questions/357489) (asked by John C. Baez on
April 14, 2020) and the fifty-year semigroup-theory folklore conjecture that asymptotically almost
all finite semigroups, up to isomorphism, are nilpotent of degree `3`.

## Main Results

Let `classes n P` denote the number of isomorphism classes of binary operations on `Fin n`
satisfying `P` (so `S(n) = classes n Assoc` is OEIS `A027851`), `equivClasses n P` the number of
equivalence classes up to isomorphism and anti-isomorphism (so `E(n) = equivClasses n Assoc` is
OEIS `A001423`), and `labelledSemigroups n` the number of associative binary operations on `Fin n`
(OEIS `A023814`). Write `Nil3 m` for `Assoc m ∧ ∃ z, ∀ a b c, m (m a b) c = z` and `StrictNil3 m`
for `Assoc m ∧ ∃ z, (∀ a b c, m (m a b) c = z) ∧ ∃ a b, m a b ≠ z`.

All proofs are completely self-contained over 13 selective Mathlib imports, with zero `sorry`, zero
custom axioms, zero `decide` or `native_decide`, and strictly standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `Mathoverflow357489.mathoverflow_357489`:
  `Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1)`.
- `Mathoverflow357489.eventually_classesNonNil3_div_le`:
  `∀ᶠ n : ℕ in atTop, ((classes n Assoc - classes n Nil3 : ℕ) : ℝ) / (classes n Nil3 : ℝ) ≤ Real.exp (-(1 / 3) * (n : ℝ))`.
- `Mathoverflow357489.classesStrictNil3_tendsto_one`:
  `Tendsto (fun n : ℕ => (classes n StrictNil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1)`.
- `Mathoverflow357489.equivClassesNil3_tendsto_one`:
  `Tendsto (fun n : ℕ => (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ)) atTop (𝓝 1)`.
- `Mathoverflow357489.labelledNil3_tendsto_one` and
  `Mathoverflow357489.eventually_labelledNonNil3_div_le`:
  first-principles formalization of the Kleitman-Rothschild-Spencer theorem (1976) with explicit
  exponential decay `Real.exp (-(4 / 5) * (n : ℝ))`.

## Repository Layout

- `Mathoverflow357489/LabelledStructure.lean` (7,495 lines): core definitions `Assoc` and `Nil3`,
  combinatorial fiber and digraph independent-set lemmas, sharp asymptotics and off-peak gaps of
  `F0 N`, two-sided greedy compression for large complements, and small-complement nine-parameter
  stratification, Stage-2 separating frames, and seven-fiber bounds.
- `Mathoverflow357489.lean` (4,614 lines): Stirling estimates, the `d = 0` constant-action lemma,
  pure-core and enriched tight peak bounds, the quantitative Kleitman-Rothschild-Spencer theorem,
  orbit-stabilizer weighting, two-tier automorphism rigidity, and the main theorems.
- `Challenge.lean` (94 lines) and `Solution.lean` (3 lines): pure-Mathlib challenge module and
  solution entry point verified with `comparator` (`comparator.json`).
- `paper/mathoverflow_357489.tex` and `paper/mathoverflow_357489.pdf`: self-contained 14-page AMS
  LaTeX article aligned with the Lean 4 declarations.
- `formalization.yaml`: Palomar `v0.4` metadata manifest.

## Build and Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb formalization.yaml
python3 scripts/check-lean-sources.py
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under Apache-2.0 (`LICENSE`).
