# Constructive rational gates on the original input domains

**15 repaired propositions and 15 repaired proofs pass the constructive allowlist. Zero of the 15 historical signatures pass.** Lean 4.33.0 reports the following dependencies when the proposition and the proof are checked independently.

| Declarations audited | Count | Axioms of each proposition | Axioms of each proof |
| --- | ---: | --- | --- |
| Original gates at their public names | 15 | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` |
| Repaired gates in `Reasoning.GradeOne.RationalGates` | 15 | `propext, Quot.sound` | `propext, Quot.sound` |
| Equivalences with the complete original propositions | 15 | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` |
| Agreements with the historical arithmetic, string operations and gate functions | 12 | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` |

Each row below links its original declaration, constructive theorem and equivalence proof. All fifteen original rows remain open under the constructive allowlist.

| Obligation | Historical source | Constructive theorem | Complete signature agreement |
| --- | --- | --- | --- |
| OWE-4640 | [Lifts line 221](../../../../lean4/tfqm/Imported/OperatorLifts/Lifts.lean#L221) | [guardrail_rejects_before_primary](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L20) | [guardrail_rejects_before_primary_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L7) |
| OWE-4643 | [Lifts line 233](../../../../lean4/tfqm/Imported/OperatorLifts/Lifts.lean#L233) | [primary_decrease_accepts](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L27) | [primary_decrease_accepts_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L12) |
| OWE-4644 | [Lifts line 240](../../../../lean4/tfqm/Imported/OperatorLifts/Lifts.lean#L240) | [primary_increase_rejects](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L36) | [primary_increase_rejects_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L17) |
| OWE-4645 | [Lifts line 249](../../../../lean4/tfqm/Imported/OperatorLifts/Lifts.lean#L249) | [secondary_increase_rejects](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L41) | [secondary_increase_rejects_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L22) |
| OWE-4649 | [Regulate line 137](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L137) | [collapsed_pair_passes](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L68) | [collapsed_pair_passes_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L27) |
| OWE-4650 | [Regulate line 174](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L174) | [deletion_shaped_passes](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L88) | [deletion_shaped_passes_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L32) |
| OWE-4653 | [Regulate line 186](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L186) | [lift_accepts](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L101) | [lift_accepts_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L37) |
| OWE-4654 | [Regulate line 181](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L181) | [lift_rejects](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L97) | [lift_rejects_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L42) |
| OWE-4655 | [Regulate line 197](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L197) | [lower_xi_in_score_tie](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L134) | [lower_xi_in_score_tie_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L47) |
| OWE-4657 | [Regulate line 207](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L207) | [name_orders_exact_tie](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L141) | [name_orders_exact_tie_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L52) |
| OWE-4658 | [Regulate line 190](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L190) | [outside_eps_loses](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L128) | [outside_eps_loses_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L57) |
| OWE-4659 | [Regulate line 129](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L129) | [ratio_infinite_rejects](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L63) | [ratio_infinite_rejects_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L62) |
| OWE-4660 | [Regulate line 153](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L153) | [ratio_positive_admits](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L77) | [ratio_positive_admits_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L67) |
| OWE-4661 | [Regulate line 143](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L143) | [ratio_positive_rejects](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L71) | [ratio_positive_rejects_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L72) |
| OWE-4662 | [Regulate line 167](../recovered_sources/papers_lean_recovery/018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean#L167) | [tearing_after_descent](../../../../lean4/Reasoning/GradeOne/RationalGates/Constructive.lean#L83) | [tearing_after_descent_iff](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean#L77) |

## What the proofs establish

The input types are the historical `Rat`, `Gate` and `Scored`. The rational embedding carries the original signed numerator and positive denominator into the repository's ordered quotient `Q`. Theorems `lt_q` and `le_q` identify its order with the original order for every rational. Both propositions and both proofs use exactly `propext, Quot.sound`. The arithmetic agreement proves that addition, subtraction, multiplication and the half-weight used by the lift have the same rational values. [Rational embedding and order](../../../../lean4/Reasoning/GradeOne/RationalGates/Rational.lean) · [Arithmetic agreement](../../../../lean4/Reasoning/GradeOne/RationalGates/Agreement.lean#L18)

For every Lean string, decoding its actual UTF-8 bytes gives a scalar list that encodes back to those bytes. For every scalar list encoding the string, decoding returns that list. Ordering two such lists gives Unicode scalar lexicographic order, including prefixes, embedded NULs and supplementary-plane characters. The propositions `scalars_of_encoding`, `scalars_encode` and `nameLT_of_encoding` have no axioms. Each proof uses exactly `propext, Quot.sound`. Agreement with Lean's historical `String.toList` and `String.instLT` includes `Classical.choice`. [Constructive decoding and ordering](../../../../lean4/Reasoning/GradeOne/RationalGates/Unicode.lean#L64) · [Historical string agreement](../../../../lean4/Reasoning/GradeOne/RationalGates/Agreement.lean#L32)

The six function equalities cover every input to `admits`, `ratioAdmits`, `passesGuards`, `liftAdmitted`, `better` and `select2`, including negative or fractional tolerances wherever the functions accept a `Rat`. They preserve guard order, strict and inclusive threshold comparisons, and the selected `Scored` record. The per-declaration equivalences rewrite both hypotheses and conclusions with these equalities. They retain the primary-decrease hypothesis on OWE-4640 and the strict name-order hypothesis on OWE-4657. [Function agreement](../../../../lean4/Reasoning/GradeOne/RationalGates/Agreement.lean#L39) · [Signature agreement](../../../../lean4/Reasoning/GradeOne/RationalGates/SignatureAgreement.lean)

## Replay

Run from the repository root with `leanprover/lean4:v4.33.0` (Lean commit `d8b18978322de05a8f3dba51ef03cf5461676c17`). The historical sources, toolchain pin and original receipt match baseline `bb729bda59a7a25071440f5d85a99ef2e1c3296a`. The follow-up audit on main at `635100b54` records the dependency paths through rational normalization, exact division and UTF-8 decoding. [Original proof wrappers](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean) · [Independent original signatures](../../../../lean4/Reasoning/GradeOne/Remaining/OriginalGateSignatures.lean) · [Dependency paths](../../../../lean4/Reasoning/GradeOne/Remaining/RationalGateChoiceAudit.lean)

```sh
lake -f dag/derivations/integration/constructive_rational_gates/lakefile.toml build +RationalGatesAudit
```

The original `Rat` type and `Rat.blt` both print an empty axiom set. The audit runs `#print axioms` on each proposition obtained with `type_of%` and on each proof. It also checks the original proof wrappers. Elaboration fails if a repaired declaration uses an axiom outside the allowlist, or if the pinned historical dependency set changes. [Audit source](RationalGatesAudit.lean)

The repository's original-host checker reproduced the historical receipt for all 15 declarations, including its source and import hashes, the worksheet assignments and the theorem dependency sets. [Historical receipt](../agent3_grade_one_fixtures/OriginalRationalGates.json) · [Rust checker](../../../../code/rust/src/checks/checks_g02/src/bin/check_grade_one_original_hosts.rs)

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_grade_one_original_hosts
```
