<!-- markdownlint-disable MD013 -->

# Set-theoretic fiber descent

AuthorityEffect: None.

This note develops the fiber-descent theorem for supplied reports that the primitive-difference walk's phase-E notes and `J011` record as targets. The walk directory `experiments/projection_obstruction` is not in this working tree. Its papers and step notes remain readable at the pinned revision [`13f5b5b`](https://github.com/dbccpage/omega_codex/tree/13f5b5b248095eb2c63ad176ac8c1c916311d074/experiments/projection_obstruction). The statements here are not theorems of papers 010, 020, 050, 060, or 070, and publishing this note does not close the walk or rewrite paper 010. The Theory of Finite Quantum Mechanics monograph (Band 006, [`010_theory_of_finite_quantum_mechanics`](../../006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/paper.md)) instantiates the fiber-law failure on the population report of `(3, ±4)/5` in its §3.2. Those two states share populations `(9/25, 16/25)`. The rotation with rows `(3/5, -4/5)` and `(4/5, 3/5)` sends them to `(49/625, 576/625)` and `(1, 0)`. The monograph's executable witness is `rotation_population_witness` in [`code/python/wdp_generator_crosswalk_control.py`](../../006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/code/python/wdp_generator_crosswalk_control.py).

## Standing setup

The terms are a carrier `X`, two distinguishable marks when the note uses them, a zero relation or a primitive difference, a supplied report `p : X → M`, a section `i : M → X` with `p ∘ i = id` only when one is supplied, and a supplied one-step map `T : X → X`. Graphs, norms, cohomology, observers, and quantum structure are not terms of this note.

The fiber relation of `p` — `x ~_p y` iff `p x = p y` — is always an equivalence. A supplied report is extra data: nothing forces a carrier to carry one, and no report is derived from the marks.

## The fiber-descent theorem

**Theorem 1 (factorization criterion; Derived [prose], mechanized on origin/main).** Let `p : X → M` and `T : X → X` be supplied. There is a map `T̄ : M → M` with `T̄ ∘ p = p ∘ T` if and only if `T` carries each `p`-fiber into a single `p`-fiber:

`p x = p y  implies  p (T x) = p (T y).`

When the fiber law holds, `T̄` is unique on the image of `p`, and unique on all of `M` exactly when `p` is surjective.

*Proof.* If `T̄` exists and `p x = p y`, then `p (T x) = T̄ (p x) = T̄ (p y) = p (T y)`, so the fiber law holds. Conversely, suppose the fiber law holds and `m = p x` for some `x`; define `T̄ m := p (T x)`. The fiber law makes the value independent of the chosen preimage, so `T̄` is well defined on the image of `p`, and `T̄ (p x) = p (T x)` holds by construction. Any other `T̄'` with the same property satisfies `T̄' (p x) = p (T x) = T̄ (p x)` for every `x`, so `T̄'` and `T̄` agree on the image of `p`; if `p` is surjective, the image is all of `M` and the two functions are equal. ∎

*Lean receipt (origin/main).* [`fm/lean/Math/WitnessedDifference/Descent.lean`](../../../../fm/lean/Math/WitnessedDifference/Descent.lean) mechanizes the split-surjective case, not the section-free reading of Theorem 1. `function_descends_iff_fiber_constant` assumes a section `sect` with `present (sect value) = value` for every value, and concludes `FactorsThrough present target ↔ FiberConstant present target`. `factor_unique_of_surjective` assumes `Function.Surjective` and does not assume a section; uniqueness is then on the whole presentation. `obstruction_empty_iff_fiber_constant`, `obstruction_empty_iff_factors`, `section_factorization_iff`, `section_factorization_all_sections`, and `presentation_descent_signature` assume `[DecidableEq Output]`. Where a section appears, they assume that section. The module header states that no selected section is treated as canonical. These declarations do not give a unique total map on marks outside the image of a non-surjective report.

**Theorem 2 (a selected map is not descent; Derived [prose], mechanized on origin/main).** If a section `i` is supplied, the selected map `S := p ∘ T ∘ i` always exists. It satisfies `S ∘ p = p ∘ T` — equivalently, `S` is the descended map of Theorem 1 — exactly when the fiber law holds. In particular, writing down some map on `M` is always possible and settles nothing about descent.

*Proof.* `S` is a composition of given maps, so it exists. If the fiber law holds, then for every `x`, `p (i (p x)) = p x`, so `x` and `i (p x)` share a fiber, and the fiber law gives `p (T (i (p x))) = p (T x)`; hence `S (p x) = p (T (i (p x))) = p (T x)` and `S ∘ p = p ∘ T`. Conversely, if `S ∘ p = p ∘ T`, then `p x = p y` gives `p (T x) = S (p x) = S (p y) = p (T y)`, which is the fiber law. ∎

*Lean receipt (origin/main).* `section_factorization_iff` states `target = target ∘ sect ∘ present ↔ ¬ ∃ x y, present x = present y ∧ target x ≠ target y` for each section, and `section_factorization_all_sections` states that one section's factorization transfers to every section — the selected map is never privileged.

**Proposition 3 (the derived class map; Derived [prose] on recorded receipts).** Let a primitive difference be supplied and let `ZeroRel` be its zero relation. When `ZeroRel` is an equivalence, the class map `q : X → Q` of the quotient is surjective and satisfies `q x = q y` iff `ZeroRel x y`. No section of `q` is determined by the data: distinct collapse sections exist whenever the quotient identifies two marks, and a fiber residual does not supply split data. A supplied report `p` is separate from `q` unless it happens to equal it.

*Receipt.* The recorded candidate Lean run (`J011_receipt.md`, readable at the pinned pre-retirement revision) checks `pdProj_surjective`, `pdProj_eq_iff_zeroRel`, `mini_section_not_unique`, `mini_split_not_from_fiberPD`, `mini_factor_iff`, `mini_unique_tbar_iff`, and `mini_four`, with punchline axioms `{propext, Quot.sound}` and no `sorry`, `admit`, or `Classical.choice`. That run is a local receipt, not an origin/main close, and this note does not re-run it.

## Six predicates that stay six

The walk separates six leftover predicates, and Theorems 1 and 2 explain the separation on the descent side; the remaining words concern the selected map and its composition. On `X = Bool × Bool`, `M = Bool`, `p (a, b) = a`, and `i (a) = (a, false)`:

| Word | What it asks | Separating model |
| --- | --- | --- |
| escape | `T (i m)` differs from `P (T (i m))`, where `P = i ∘ p` | toggle the hidden bit; fibers still descend |
| descent failure | no `T̄` with `T̄ ∘ p = p ∘ T` | the section is fixed and off-section points leak across fibers |
| projected motion | `S` is not the identity | flip the reported bit; no escape |
| composition defect | `S_uv` differs from `S_u ∘ S_v` | the hidden bit carries the next report; selected maps fail to compose |
| literal invariance | `T` stays on the image of `i` | fails in the escape model; holds in the descent-failure model |
| observational zero | the escape residual is zero for the declared test | one recorded direction: if the zero relation is total, the escape residual is observationally zero even though `T(i m)` and `P(T(i m))` differ. The converse is not claimed |

The same finite carrier separates the four dynamical models at once (`mini_four` in the receipt). This page does not recompute the tables.

## Countermodels

The walk's finite models stay countermodels, not proofs of host theorems.

- On `X = Bool × Bool` with `T (a, b) = (a, ¬ b)`, nonzero escape sits beside exact descent of `p ∘ T`.
- A model in which every selected point is fixed and an off-section pair in one fiber blocks any descended map separates descent failure from escape.
- A model with projected motion and zero escape separates projected motion from projection escape.
- For `T (a, b) = (b, ¬ a)`, with selected maps `S_1 (a) = false` and `S_2 (a) = ¬ a`, the walk records `S_2 ≠ S_1 ∘ S_1`: an ambient action and a selected section do not by themselves give semigroup descent.

## Boundary

Factorization through `p` is not the repair seminorm `Φ` of paper 010, not the payload relation of paper 060 Theorem 3.5, and not the coordinatewise `ℓ¹` theorem of paper 020. Exact descent of an action forces the discrete composition defect to vanish; the converse is not claimed. A smooth coefficient `K_{Π,A}` is a different object. The quantum instantiation in the TFQM monograph §3.2 keeps the monograph's own tags and scope fences; this note does not import quantum terms.
