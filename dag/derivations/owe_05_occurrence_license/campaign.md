# OWE-05 · What the occurrence receipt can establish

An accepted indexed report transfers to every occupant of an intended carrier X when its supplier exhibits a covering map and binds the reports along it. The resulting occurrence is unique in `Prop`. The first missing source term remains a rule licensing the supply of that interpreted carrier and report from the presented mark. On the interface exposing only the exact frame and scope labels, no classifier for existence of an occurrence can work for every carrier. [Proofs](../../../lean4/WitnessedDifference/OccurrenceCoverage.lean) · [OWE-05 and its six tasks](../integration/grade5_directed_search/jobs.json)

## Outcomes

| Task | Result | Test or boundary |
| --- | --- | --- |
| 05-A | Source trace. DER-9148 accepts the supplied bytes. DER-9149 introduces X and its Boolean report as arguments, and takes exactly one occupant per fiber as a term. DER-9150 introduces an executable endpoint as data. | The first unresolved arrow is from receipt to a complete, bound report on the intended carrier. The owner does not construct X from the frame. |
| 05-B | Kernel checked. `frame_and_scopes_do_not_classify` exhibits the obstruction using Bool and Unit with the same bytes and scope labels. Bool admits an unordered occurrence and Unit admits none. | `visible_license_separates` gives the positive control for the expanded observation family. At the same scope, the identity Bool report is licensed and the constant singleton report fails. |
| 05-C | Kernel checked. `accepted_index_transfers_license` lifts each x through the supplied surjection and applies indexed uniqueness. `covered_index_has_unique_occurrence` composes that result with DER-9149. | `omitted_occupant` duplicates a false report at an unseen third occupant. `misbound_report` covers both occupants and misreports the second. No injection premise is required. |
| 05-D | Kernel checked. `no_swap_equivariant_selector` uses the actual Boolean carrier relabelling. Complementing (false, true) gives its swapped representative, which is the same unordered occurrence. An equivariant returned Bool would equal its own complement. | On the stronger input of an accepted labelled finite table and its index, `indexedEndpoint` computes the requested endpoint by finite search. `indexedEndpoint_reports` proves the returned value has the requested report when the entries are bound to X. This lookup does not require coverage. Transferring uniqueness to all of X does. DER-9150 can also take the endpoint as supplied data. |
| 05-E | Kernel and finite checks. The ablations below distinguish frame recognition, scope equality, an offered table, fiber existence and uniqueness, external coverage and binding. | In a finite panel with sizes 1–4, 692 interpretations of the two accepted orderings yield four with both coverage and binding. All four have unique fibers on X. |
| 05-F | Kernel checked. `triangle_distinct` and `triangle_no_local_collapse` exhibit one common three-occupant filling respecting links defined by equality of its endpoints. | `triangle_has_no_boolean_coloring` refutes a global Bool colouring. `triangle_partners_do_not_descend` would send occupant 0 to both 1 and 2. |

## Where the terms enter

Source revision `b63540dbaca7801b252254c701a081850af6f84a` supplies the following declarations.

- DER-9148's `receive_exact` characterizes a function on a supplied byte list. Actual arrival and framing are upstream. [BoundaryReceipt.lean, lines 12–29](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/WitnessedDifference/BoundaryReceipt.lean#L12-L29)
- DER-9143's `inscription_underdetermines_floor` compares the raw string. DER-9149 puts frame, scope equality and the two report fibers into `Licensed`. Its indexed checker ranges over `Fin bits.length`. A supplier of the bridge must identify X and provide the table interpretation, coverage proof and report-binding proof. The new theorem checks the implication on these terms. [FirstThings.lean, lines 54–62](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/WitnessedDifference/FirstThings.lean#L54-L62) · [ReceiptAdmission.lean, lines 8–37 and indexed checker below](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/WitnessedDifference/ReceiptAdmission.lean#L8-L73)
- DER-9150's `CertifiedPair` supplies an endpoint function and its correctness proof. Complement preserves the unordered occurrence. The incidence theorem relates existence of a common filling to absence of a collapsed local pair. [Pair and endpoint data](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/WitnessedDifference/ReceiptPartnerIncidence.lean#L11-L30) · [Complement and incidence](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/WitnessedDifference/ReceiptPartnerIncidence.lean#L88-L147)

## Ablations and strict challenge

| Term removed | Fixture | Outcome |
| --- | --- | --- |
| Exact frame | Empty frame, equal scopes, [false,true] | Indexed receipt refuses. |
| Scope match | Mark bytes, scopes 0 and 1, [false,true] | Indexed receipt refuses. |
| Table supplied | Mark bytes, no offered table | Indexed receipt refuses. |
| Per-occupant totality | A supplied partial report on Fin 3 reads [some false, some true, none]. | `partial_report_omits_third` proves both defined fibers are singletons and the third occupant is unread. Two reported fibers do not exhaust this carrier. |
| Fiber existence | [false] | The true fiber has no occupant. |
| Fiber uniqueness | [false,true,false] | Both values occur. The two false entries invalidate uniqueness. |
| Coverage of X | Index images 0,1 in X of size 3, report [false,true,false] | Indexed receipt accepts, all indexed readings agree, and the actual false fiber has two occupants. |
| Report binding | Index images 0,1 in X of size 2, report [false,false], offered bits [false,true] | Indexed receipt accepts and covers X. Its true report disagrees with the actual table. |

For the Rust panel, the comparison class consists of every Boolean report on a numbered carrier of size 1 through 4, each of the two accepted bit strings, and every map from its two indices into the carrier. The frame and scopes are fixed. Exactly four configurations meet both transfer terms. No minimality is claimed for this panel. [Rust test](../../../code/rust/src/checks/checks_g07/tests/test_occurrence_coverage.rs)

OWE-02's S1 ledger supplies a type, a relation and a designated off-diagonal related pair. Its source separates the related-pair input (A24) and irreflexivity (A25), from which `irrefl_witness_ne` proves distinctness. The linked `offdiag_nonempty_iff` is a classification on an already fixed Bool carrier. In `oriented_edge_does_not_cover`, the sole directed edge of Fin 3 runs from 0 to 1. It is irreflexive and its endpoints are distinct, yet 2 is outside the pair and no pair covers this carrier. [Ledger A24–A25](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/1_admission_ledger.md#L41-L42) · [Generic witness](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/PrimitiveDifference.lean#L16-L21) · [Fixed-carrier classification](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/TorsorAndOperations.lean#L24-L48)

Both OWE-02 and DER-58 point to OWE-05 by `motivates_bridge`. DER-58's `inscription_distinct_marks_apart` distinguishes `Inscription.empty` from `Inscription.nest Inscription.empty` in its supplied syntax. That syntax also has a doubly nested constructor value. No rule in this theorem interprets the received bytes as exhaustive occupants of X. [DER-58 marks](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/lean4/WitnessedDifference/FoundationalBridges.lean#L7-L23)

A hostile reading tries to use the singleton as a model of the whole DER-9149 licence. It fails the true-fiber existence term. DER-56 starts its sixteen-relation comparison on Bool and DER-800 supplies a free orbit. DER-14100 compares a stated class of alternatives. DER-9155 supplies split-cycle charts. None of these starting points furnishes the missing receipt-to-carrier rule. If an earlier source supplies a stronger shared observation, check that rule in both interpretations and rerun the comparison. The countermodel here covers precisely the frame/scope interface. [OWE-05 and its incoming edges](https://github.com/dbccpage/omega_codex/blob/b63540dbaca7801b252254c701a081850af6f84a/dag/derivation_dag.json)

## Replay

```sh
lake build +WitnessedDifference.OccurrenceCoverage:olean
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --no-default-features --features grp_c --test test_occurrence_coverage
```

The Lean 4.33.0 module checks fifteen theorems. The two observation theorems require no axioms. `triangle_distinct`, `triangle_has_no_boolean_coloring` and `triangle_partners_do_not_descend` report only `propext`. Each of the remaining ten reports `propext` and `Quot.sound`. The Rust target passed one test covering all 692 configurations. This slice provides proof and fixture evidence while the original semantic licence remains open.
