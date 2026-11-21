# DER-12703 · A ruler that varies, or only a coordinate change

Milestone 7, item 4 of [the ten milestone plan](../../08_spine/milestones/top_ten_milestones.md). Register of what is missing: [README](README.md). Source of the question: [schrodinger_from_terms.md §6](../../10_quantum_intake/schrodinger_from_terms.md).

## Statement

In lean4/WitnessedDifference/RulerTransport.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integer tables, read mod p for a kernel z^{c(x,u)}; a formal identity, not a theory of gravity). Terms (ruler_presentation_terms, OWE-10707): the permitted presentation changes of a step cost c(x, u) are one relabelling sigma of the sites applied to both ends of the step, onsite terms f(x) and h(u), and a constant; that these and only these leave the dynamics the same is the term. Loop readout: plaq c x y u v = c(x,u) - c(x,v) - c(y,u) + c(y,v), the mixed second difference over two sources and two targets. (1) The readout does not see onsite terms or a constant (plaq_onsite), and under a relabelling sigma on both ends it is carried along, plaq of the relabelled cost at (x,y,u,v) being the old readout at (sigma x, sigma y, sigma u, sigma v) (plaq_relabel). (2) For c = k phi(x) psi(u) the readout is k (phi x - phi y)(psi u - psi v) (plaq_bilinear): source and target coordinates phi and psi may differ, and T = psi o phi^-1 is the transport data. The translation-invariant quadratic a(u - x)^2 + b(u - x) + e has readout -2a (x - y)(u - v), bilinear with phi = psi and T = 1 (plaq_quadratic). (3) Every permutation of Z/3 is affine (z3_all_affine); the PR #293 site permutation (0, 2, 1, 3, 4) on Z/5 is not (z5_witness_not_affine). Rust (code/rust/checks/checks_g02/src/ruler_transport.rs) shows that the class of T in the double cosets Aff(p) \ Sym(p) / Aff(p) is recovered from the readout alone and is unchanged by every permitted change (random checks at p = 5 and 7), counts the classes exactly (p = 3: one class of 6; p = 5: 20 and 100; p = 7: 42, 294, 588, 588, 882, 882, 1764), puts every relabelled quadratic in the trivial class and the PR #293 witness x sigma(y) in the other p = 5 class, and shows that relabelling source and target separately would erase the class (so the invariant exists only because one sigma acts on both ends). At p = 5 all 144 dephased mass-keeping tables of PR #293 are bilinear, so their transport is defined: 24 lie in the trivial class and 120 in the other. The 480 self-composing representatives of PR #293's census (k u(x)u(y) + c u(y)^2 + d u(y)) all lie in the trivial class, and their dephased parts are exactly those 24: on that census, self-composition at p = 5 admits only transported relabellings and onsite terms, and the place-dependent costs it allows are coordinate changes, not a varying ruler. Seven statement mutations fail to compile. Not claimed: that a nontrivial class is a gravitational field, a curvature or a metric; any readout over several steps (OWE-10708); a classification for primes above 7; that PR #293's census of self-composers is re-derived here (it is used as stated).

## Axiom dependencies

From the receipt `dag/derivations/03_finite_obstruction/gravity/evidence/ruler_transport_lean.json`, toolchain leanprover/lean4:v4.33.0: 6 theorems; `plaq_relabel` uses no axioms, `z3_all_affine` and `z5_witness_not_affine` use `propext`, the rest use `propext` and `Quot.sound`.

## Finite check

`code/rust/checks/checks_g02/tests/test_ruler_transport.rs` (8 tests: census, witness, quadratics, invariance, separate relabelling, refusal, p = 5 mass keepers, p = 5 self-composers); `code/rust/checks/checks_g09/tests/test_ruler_transport_mutations.rs` holds 7 statement mutations that must fail to compile.

## What this is and is not

| | |
| --- | --- |
| Derived, on the terms | A readout, the class of `T = ψ∘φ⁻¹` in `Aff(p)\Sym(p)/Aff(p)`, that the permitted changes cannot move; "only a coordinate change" is its trivial class. At p = 5 every self-composer of PR #293 is in that class. |
| Assumed | Which changes are permitted (OWE-10707); PR #293's census of the 480 self-composers, used as stated. |
| Missing | A loop over several steps (OWE-10708); primes above 7; any reading as curvature (IMG-08). |

Answer to item 4 at p = 5: failing to be a translation-invariant quadratic was, for every self-composing kernel, only a coordinate change. The nontrivial class (120 of 144 dephased mass keepers, including the witness `x·σ(y)`) holds mass keepers that do not self-compose.
