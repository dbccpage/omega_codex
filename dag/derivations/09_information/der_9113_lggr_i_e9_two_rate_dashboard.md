# DER-9113: LGGR Volume I E9 two-rate dashboard insufficiency

The exact source witness uses these ordered lists of (left, right, global) Boolean verdicts:

- Clean: (true, true, true), (false, false, false).
- Cancelling: (true, true, false), (false, false, true).

| List | Length | Local pass | Global pass | Signed sum | EGD | NGD | PGD | ZDR |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Clean | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 2 |
| Cancelling | 2 | 1 | 1 | 0 | 2 | 1 | 1 | 0 |

All eight source conclusions are retained: equal length, local count, global count and signed sum; different EGD, NGD, PGD and ZDR counts. Their normalized local/global rates are both 1/2 because the common length is positive. Equal rates do not determine the defect packet. Empty-list enumeration below concerns counts, not rates with a zero denominator.

## Exact preservation and Omega proof reuse

The read-only LGGR source is pinned at `5a132051a6ca5f44eed0d3e72c964d524b04208f`. Current remote Omega main is `0fe1da579f0bb67baf650fe6ee79447f995c61bc`; this PR is stacked on E8 at `6974cc5bd894cb365505d22b7101ad5906928902`. [Custody](der_9113/evidence/source_custody.json) binds both archived root editions, source leaves, manuscript, ledger, exact fixture, adapters and executable inputs. The full source leaf's two definitions and five proof terms, and the complete root statement/delegation, remain unchanged after LF normalization in the [active module](../../../lean4/WitnessedDifference/LggrITwoRateDashboard.lean). No proof term is replaced.

Current Omega already has exactly these lists as `sampleD` and `sampleC`, respectively. Its `dashboard_rates_countermodel` lists cancelling before clean. Two exact map equalities establish the source fixture identities. The second derivation proves the common length by reflexivity and reverses the other seven equality/inequality conclusions through E1's class-count, E2's pass/signed-count and E6's EGD-count adapters. It does not substitute a shorter or partly matching counterexample.

All nine active declarations are axiom-free: five source leaf proofs, the root delegation, two exact maps, and the complete Omega-to-source counterexample. [Full types](der_9113/evidence/theorem_types.txt) and the [source-bound receipt](der_9113/evidence/lean.json) record all statements and dependencies. The existential source claims concerning EGD alone and the full partition are retained alongside the stronger named eight-part witness.

## Independent checks and complete pair comparison

The [Rust kernel](../../../code/rust/math/information_theory/information/lggr_two_rate_dashboard.rs) combines E8's Boolean class counts with E6's independently computed nonzero-defect counts, refusing disagreements between their class and signed totals. It retains all eight actual profile values. The [named fixture](der_9113/evidence/fixture.tsv) records the original ordered verdict triples; Rust generates its text from the actual constants and checks equality. Lean separately compares the ordered three-Boolean tuples with the source definitions.

The [comparison table](der_9113/evidence/comparison.tsv) contains 73 profile rows for every ordered list of lengths zero through two, followed by 5,329 ordered pair rows. The [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9113/Evidence/E9Oracle.lean) recalculates all eight profile values in both the source and Omega encodings before checking all eight equality/inequality bits for each pair. Checking counts first prevents an identical equality pattern from concealing wrong numerical values. There are 72 complete witness pairs and 729 equal dashboards in this bounded census; no minimality or arbitrary-size enumeration claim follows.

Tests also retain empty counts, a negative signed singleton, list reversal, doubled occurrence multiplicity and partial collisions. Sixteen corruptions cover the four defect counts, a negative sign, each of the eight named-witness conclusions, coverage and profile/pair identity. Eighteen [Lean mutants](../../../code/rust/checks/checks_g09/tests/test_lggr_two_rate_dashboard.rs) exercise every root conjunct, both fixture definitions, exact Omega maps, the bridge and all five source proofs; each false variant is rejected and the original compiles.

[Execution](der_9113/evidence/numerical_execution.json), [raw log](der_9113/evidence/numerical_execution.txt), [validation](der_9113/evidence/validation.json), [author review](der_9113/evidence/author_review.md) and [custody](der_9113/evidence/source_custody.json) distinguish source preservation, mathematical proof, bounded numeric replay and publication status. The successful numerical run has recording disabled. Its initial failed oracle elaboration is recorded in validation, with the source type left unchanged.

## Boundary

The supplied Boolean verdicts, finite-list carrier and Lean host are admitted. DER-9113 depends on OWE-01, DER-162, DER-9105, DER-9106, DER-9110 and DER-9112. The exact witness establishes insufficiency of the displayed count/rate dashboard; it does not establish empirical evaluator adequacy, nonbinary behavior or minimality. Publication migration and remote-main integration remain separate. The PR stays unmerged and LGGR deletion is disabled.
