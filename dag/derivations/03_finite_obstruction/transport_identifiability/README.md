# DER-9162 · Generator freedom and calibrated transport identifiability

[Atlas claim](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9162) → [DAG DER-9162](../../../derivation_dag.json) → this derivation → [Lean](../../../../fm/lean/Math/WitnessedDifference/TransportIdentifiability.lean) and [Rust checks](../../../../code/rust/checks/checks_g09/tests/test_transport_identifiability.rs).

## Source and reconstruction

The user supplied the [primitive transport audit](sources/primitive_transport_audit.md) and a [follow-up summary](sources/transport_summary.md). The [source manifest](sources/manifest.json) binds their original bytes, the original Rust source, the uncompiled Mathlib proposal, and its separately reported reference calculation. The original 1,005-assertion receipt is source evidence, not a native replay receipt. No external repository revision applies to these supplied files.

This slice reconstructs the algebra in the pinned Lean core using TFQ-0617's existing `FiniteHermitianization.Q`, `GaussianRat`, multiplication, conjugation and norm. It does not install Mathlib or accept proposition definitions as theorems. The adapted Rust tests use independently implemented 2x2 and 3x3 matrices and exact reduced `i128` rationals, with checked arithmetic. New enumeration tests check four independently chosen matrix entries and bounded readout fibres. Neither language performs a physical experiment.

## Supplied inputs and claim boundary

The integer lists (1,1) and (1,2) supply totals 2 and 3. A potential obstruction additionally requires shared endpoints, one consistent edge-label function, and the endpoint-difference reconstruction equation. The diamond equations telescope to the contradiction 2=3. Distinct endpoints admit the explicit tree potential checked in Rust.

The transport model additionally supplies:

- the constructive rational field and its two-dimensional plane;
- proper orthogonal transport, with determinant +1 and the standard pairing;
- factorization of each path's transport through its recorded integer total;
- composition `F(m+n)=F(m)F(n)` and normalization `F(0)=I`;
- a preparation represented by e0, component reference vectors, and an exact calibration identifying their readouts with the displayed rational scalars.

Rationals and their plane are infinite carriers. Finite descriptions and bounded tests do not derive these carriers from a mark. The Lean `Transport` object accepts composition and normalization as fields; reversal is derived. The association between integer labels and actual operations remains supplied. No recombination detector, probability rule, physical phase law, continuum dynamics or observation cost is selected here. OWE-05 remains `OPEN_PROOF_OBLIGATION`; IMG-03 remains `PLANNED_STAGE`.

## Derivation

A `Rotation` is a unit Gaussian-rational pair (a,b), encoding the matrix R(a,b)=[[a,-b],[b,a]]. `so2_classification` checks that every rational matrix [[a,b],[c,d]] satisfying M^T M=I and det(M)=1 has b=-c and d=a, with a*a+c*c=1. Thus the pair carrier covers the full stated proper orthogonal matrix class. This uses exact rational equalities, not a supplied classification assumption.

Pair multiplication is (a,b)(c,d)=(ac-bd,ad+bc); conjugation is (a,-b). The imported norm multiplication identity supplies closure, and this slice checks identity, associativity, commutativity, inverse and cancellation. Natural powers are recursive products. Negative integer powers are conjugates of positive powers. The two-sided successor recurrence has a unique solution: forward induction handles nonnegative integers, while cancellation and backward induction handle negatives. Applying this uniqueness to the shifted power functions gives the full integer addition law. Therefore every admitted generator has an actual representation, and every supplied representation equals the one constructed from F(1).

Composition and cancellation give F(-r)=F(r)^T and F(r)^T F(s)=F(s-r). Consequently the two recorded totals yield F(2)^T F(3)=F(1). This identifies a group element without selecting its value. The generators R(3/5,4/5) and R(5/13,12/13) give different relative overlaps with identical totals. Even the identity generator is admissible: the integer potential obstruction can be sent to identity by the supplied representation.

Once the first component is calibrated to 3/5, the unit equation gives (b-4/5)(b+4/5)=0. The constructive rational field has no zero divisors, so precisely the two concrete rotations R(3/5,4/5) and R(3/5,-4/5) remain. Both are admitted, and their signed second components differ.

Conjugation commutes with every integer power. It preserves the first component, so the two branches have the same first-component history for every integer, not just on a finite test window. `no_first_history_decoder` excludes a function from that entire history to the signed second component across all admitted generators. A second component of +4/5 selects the plus branch; more generally, matching both components identifies the generator and hence the entire transport.

The resolving readout is `pairing e1 (A e0)` in the fixed calibrated reference. It is not an absolute handedness claim. Proper frame conjugation leaves a planar rotation unchanged. Reflection conjugates the generator and also reflects both marked references; the resulting readout is invariant. Holding e1 fixed while changing the branch instead reverses the signed result. The Lean module checks these identities; it does not formalize a general quotient construction or claim to select a physical reference.

For the supplied plus branch, the total-2 and total-3 first columns are (-7/25,24/25) and (-117/125,44/125). These are conditional predictions of the admitted composition rule. The Lean equality-comparison theorem also identifies the coarse case: equality of the full transported first columns at totals 2 and 3 holds exactly when F(1)=I. Operational equality detection remains an admission.

## Exact Lean and Rust correspondence

The namespace is `WitnessedDifference.TransportIdentifiability`. The [source-bound receipt](evidence/lean.json) covers all 38 named theorems, including algebraic helpers. The statement census is recorded in [evidence/execution/lean_census.txt](evidence/execution/lean_census.txt). The allowed axiom set is `propext` and `Quot.sound`; no `Classical.choice`, `sorryAx`, new axiom or unproved proposition is used to discharge a theorem.

| Claim | Lean theorem(s) | Rust test(s) |
|---|---|---|
| Matched-endpoint obstruction | `diamond_obstruction` | `graph_cycle_is_an_exact_obstruction_receipt` includes the different-endpoint control |
| Proper matrix classification | `so2_classification` | `direct_matrix_enumeration_classifies_so2_and_the_calibrated_fibre` |
| Every generator extends; generator determines representation | `power_add`, `generator_freedom`, `generator_determines_transport`, `same_generator_same_transport` | `exact_integer_representation_instances_and_relative_identity`; direct matrix enumeration |
| Reversal and relative transport | `transport_reverse`, `relative_transport`, `relative_two_three`, `overlap_is_relative_first` | direct matrix enumeration; `transpose_is_not_inverse_without_orthogonality`; `dropping_composition_breaks_discrepancy_factorization` |
| Same records, different overlap | `fixed_records_different_overlap` | `identical_records_have_different_overlap_and_interference_predictions` |
| Exactly two calibrated branches | `calibrated_branches`, `second_readings_differ` | direct matrix enumeration; `calibration_and_all_tested_same_reference_moments_preserve_sign_ambiguity` |
| All-integer first-channel ambiguity | `power_inverse`, `all_first_readings_equal`, `no_first_history_decoder` | same-reference moments for n=-8..8 |
| Resolving observation | `calibrated_readouts`, `signed_component_resolves`, `both_components_determine_transport` | `calibrated_detector_pair_is_injective_on_bounded_rational_circle` |
| Equality comparator | `equality_comparison_iff_identity` | direct matrix enumeration |
| Reference and frame discipline | `proper_frame_preserves_generator`, `passive_reflection_preserves_readout` | `proper_frame_example_and_reflection_conjugacy`; `passive_reflection_preserves_a_calibrated_second_component` |
| Conditional held-out values | `calibration_predicts_square_cube` | `held_out_composition_predictions_are_exact_falsification_targets` |

Additional Rust controls exhibit failure of first-column identification in dimension three or without determinant +1, unknown detector gain, norm-only readout and non-generator aliasing. These are finite countermodels, not additional universal Lean statements. The coherent/separate quadratic readout comparison in the adapted source remains conditional; interference is not a conclusion of the transport theorems.

The 14-test replay checks all 52,870 independently selected matrices with common denominator d=1..6 and each entry numerator in [-d,d]. Twelve distinct proper rotations survive; all 972 (rotation,r,s) comparisons with r,s=-4..4 match relative powers and overlaps. A separate integer-circle enumeration with d=1..40 gives 52 distinct generators and all 2,704 ordered comparisons of the two readouts. The six named generators also satisfy the representation laws on n,m=-4..4. These bounded domains are evidence for the implementation, not replacements for quantified Lean statements.

## Relationship to existing claims

[TFQ-0617](../../06_wdp/tfq_0617_wdp_qs03_finite_hermitianization_sesquilinear_pairing.md) is the formal dependency for rational arithmetic and Gaussian operations. [DER-173](../../06_wdp/notes/wdp_relative_phase_witness.md) already separates phase-sensitive amplitude readouts from magnitude reports; this slice adds the actual integer representation, its free generator and the all-integer calibration obstruction. [DER-9161](../bell_fragment_boundary/README.md) concerns compatibility of probability-fragment boundaries. That positivity obstruction is a different claim and is not a dependency of this proof. The new slice supplies no bridge from transport calibration to the Bell preparation or measurement rules.

## Replay and evidence

From the repository root:

```text
lake build
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.TransportIdentifiability --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_transport_identifiability -- --nocapture
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --bin audit_wdp_derivation_papers
```

[Validation](evidence/validation.json) records the actual run results and source hashes. The [audit entry](../der_9162_transport_identifiability.md) places this nested package in the full derivation-paper audit. Historical DAG receipts and source bytes remain unchanged. Adding the Lake target changes the Lakefile digest; only the two active operational Unpointed receipt bindings are refreshed, followed by their required S3/S4 replays.
