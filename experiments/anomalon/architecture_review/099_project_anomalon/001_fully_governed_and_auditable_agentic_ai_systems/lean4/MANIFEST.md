# GAP-007 Lean manifest

`AuthorityEffect: None.` Package `governed_swarm`, toolchain `leanprover/lean4:v4.34.0`, no Mathlib, no `require`.
Two default-target libraries: `GovernedSwarm` (root module `GovernedSwarm.lean`, which imports
`GovernedSwarm.Basic`) and `CompositionalAssurance` (five modules, moved from PO-002 at the GAP-007
merge; bytes unchanged by the move). No `sorry`, `admit`, or user `axiom` in these sources.

What these declarations are: `GovernedSwarm` is a status-identity lemma over a three-constructor enum;
it does not model the Python perimeter. `CompositionalAssurance` proves statements about Boolean,
integer and abstract pointed-map kernels (gluing-defect values, the sample identity, carrier-collision
non-factorization, the blind-spot criterion as a statement about abstract predicates, per-summand
evaluated-path-kernel identities). Which paper claims they support, and which they do not, is stated
in the claim ledger; a row here is not a claim status.

Build: `lake build` in this directory (both libraries), exit 0 on 2026-09-22 (Lean 4.34.0, Lake 5.0.0).
Axiom census: `#print axioms` per declaration via `lake env lean` on an uncommitted scratch file;
full text in `AXIOM_REPORT_CompositionalAssurance.txt`.

| Declaration | Source file | Axioms |
| --- | --- | --- |
| `untrusted_proposal_not_admitted` | `GovernedSwarm/Basic.lean` | none |
| `isAdmitted` | `GovernedSwarm/Basic.lean (def)` | none |
| `CompositionalAssurance.bool_and_elim` | `CompositionalAssurance/AgentComposition.lean` | none |
| `CompositionalAssurance.canonical_pair_defects` | `CompositionalAssurance/AgentComposition.lean` | none |
| `CompositionalAssurance.baseline_monitors_cannot_separate` | `CompositionalAssurance/AgentComposition.lean` | none |
| `CompositionalAssurance.extra_probe_separates_pair` | `CompositionalAssurance/AgentComposition.lean` | none |
| `CompositionalAssurance.gluingDefect_values` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.ngd_iff_localGreen_globalRed` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.zdr_iff_agreement` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.pgd_iff_localRed_globalGreen` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.sample_identity_step` | `CompositionalAssurance/Basic.lean` | `propext`, `Quot.sound` |
| `CompositionalAssurance.sample_identity` | `CompositionalAssurance/Basic.lean` | `propext`, `Quot.sound` |
| `CompositionalAssurance.cancellation_witness_net_zero` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.cancellation_witness_has_ngd` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.cancellation_witness_has_pgd` | `CompositionalAssurance/Basic.lean` | none |
| `CompositionalAssurance.carrier_collision_blocks_factorization` | `CompositionalAssurance/CarrierCollision.lean` | none |
| `CompositionalAssurance.carrier_collision_blocks_quotient_descent` | `CompositionalAssurance/CarrierCollision.lean` | `Quot.sound` |
| `CompositionalAssurance.collision_forces_ngd` | `CompositionalAssurance/CarrierCollision.lean` | none |
| `CompositionalAssurance.epkLocal_factors` | `CompositionalAssurance/EvaluatedPathKernel.lean` | none |
| `CompositionalAssurance.epk_factorization_under_G3` | `CompositionalAssurance/EvaluatedPathKernel.lean` | `propext` |
| `CompositionalAssurance.epk_residual_decomposition` | `CompositionalAssurance/EvaluatedPathKernel.lean` | `propext` |
| `CompositionalAssurance.epk_residual_zero_iff_defect_zero` | `CompositionalAssurance/EvaluatedPathKernel.lean` | `propext` |
| `CompositionalAssurance.soundness_of_trivial_intersection` | `CompositionalAssurance/MasterSoundness.lean` | none |
| `CompositionalAssurance.trivial_intersection_of_soundness` | `CompositionalAssurance/MasterSoundness.lean` | none |
| `CompositionalAssurance.master_soundness_criterion` | `CompositionalAssurance/MasterSoundness.lean` | none |
| `CompositionalAssurance.blind_spot_witnesses_false_green` | `CompositionalAssurance/MasterSoundness.lean` | none |

Counts: 26 declarations censused (2 GovernedSwarm, 24 CompositionalAssurance). 20 use no axioms; 6 use axioms within `{propext, Quot.sound}`. `Classical.choice` is not used by any of them.
