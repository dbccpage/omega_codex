# LGGR II Lean claim map

The source is [LGGRII.lean](../lean4/LGGRII.lean). From the paper directory
run `lean -DwarningAsError=true lean4/LGGRII.lean` with Lean 4.35.0.
[The declaration audit](lean_axioms.txt) lists each dependency reported by
`#print axioms`. Of 53 public theorems, 50 use no axioms and three use
only `Quot.sound`. The counts exclude anonymous examples.

The first ten rows use namespace `LGGR`. Each claim concerns the supplied
inputs. A Boolean flag cannot verify the external facts it denotes.

| ID | Declarations | What follows |
|---|---|---|
| M1 | `orgDelta_range`, `orgDelta_positive_one_iff` | Global minus local product takes values −1, 0, 1. Only global pass with local rejection gives +1. |
| M2 | `orgDelta_is_negative_one_iff` | −1 means local pass and global rejection. |
| M3 | `weak_boundary_sufficiency_does_not_force_factorization`, `uniform_recovery_gives_decoder`, `decoder_without_third_bit_recovery` | The stored third bit can recover a global rejection despite two local passes. Uniform recovery supplies one decoder. Other decoders can succeed even when that bit fails. |
| M4 | `product_sufficiency_iff_evaluator_factorization`, `product_without_recovery` | The equivalence uses recovery. A stored 1 can match the local product while the true global bit is 0. |
| M5 | `three_binary_defects_sum_can_leave_binary_range`, `orgDelta_telescope` | Three independent −1 values sum to −3. Differences along a compatible chain telescope. |
| M6 | `orgDelta_zero_iff`, `zero_defect_does_not_imply_all_pass` | Zero is agreement and includes joint rejection. |
| M7 | `copied_bit_zero_iff`, `copied_bit_failing_peer` | With a copied bit the product agrees exactly when the global bit is false or the peers all pass. Observed equality alone gives no provenance. |
| M8 | `boundary_carrier_mixing_blocks_quotient_factorization`, `quotient_factorization_iff` | A quotient decoder exists exactly when the global verdict is constant on each joint report. |
| M9 | `boundary_carrier_mixing_forces_lggr`, `mixing_without_local_green` | A mixed pair with a shared report and local acceptance contains a negative defect. If the local product is always false the defect cannot be negative. |
| D1 | `governancePrerequisitesSatisfied`, `conjunction_requires_all_three` | Conjunction of three flags, also available as `certifiedClosurePossible`. |
| D2 | `OrganizationalExample.checkedAgreement_iff`, `OrganizationalExample.passingAgreement_iff` | Checked agreement permits joint rejection. Passing agreement requires both verdicts and all flags to be true. |
| J1 | `JointRepairExample.eachUnitNonempty`, `eachPairIntersects`, `tripleIntersectionEmpty` | Three supplied finite action sets intersect pairwise and have empty total intersection. |
