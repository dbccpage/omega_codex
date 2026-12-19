# Primitive Axiomatics Lean 4 Formalization

This directory contains the Lean 4 formalization of the finite-core obstruction calculus theorems from *Primitive Axiomatics of Finite Obstruction Calculus* (Paper 006 / FOC-006).

## Modules

| File | Claim | Theorem | Axioms |
|---|---|---|---|
| `TriangleReplay.lean` | S7, §1.6 worked example | `triangle_replay_closure_constant`, `triangle_d1_d0_eq_zero`, `triangle_replay_certificate` | `{propext, Quot.sound}` |
| `KappaWellDefined.lean` | E4, §1.3 descent well-defined | `kappa_well_defined` | None (pure core) |
| `ExactSequence.lean` | E5, §1.3 exact sequence | `kernel_range_exact_by_construction` | None (pure core) |
| `ClosureRatioBound.lean` | E7, §1.3 closure ratio | `closure_ratio_bound` | `{propext}` |
| `ObserverPassivity.lean` | I1 / O1, §1.7 passivity | `observer_passivity` | None (pure core) |
| `ObserverFamilyPoset.lean` | I5 / O4, §1.7 observer poset | `observer_kernel_preorder`, `observer_same_kernel_equivalence` | None (pure core) |
| `GrammarBound.lean` | I7 / O6, §1.7 grammar bound | `grammar_bound`, `grammar_collision_of_card_lt`, `not_injective_of_card_lt` | `{propext, Classical.choice, Quot.sound}` |
| `ConstructorIncrement.lean` | K2 / S6, §1.9 initiality boundary | `confluent_increment_initiality`, `confluent_system_hom_factorization`, `unconstrained_initiality_fails` | `{Classical.choice, Quot.sound}` |
| `Core.lean` | Root module | Imports all constituent modules | Standard foundational whitelist |

## Building

Requires Lean 4 (`v4.34.0-rc1`):

```bash
lake build
```
