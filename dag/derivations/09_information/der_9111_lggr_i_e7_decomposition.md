# DER-9111: LGGR Volume I E7 additive decomposition

For every finite list of Boolean evaluation triples, including the empty list and repeated occurrences, the published claim is the conjunction

`EGD = NGD + PGD` and `EGD + ZDR = length`.

The guarded complement `EGD = length - ZDR` and count bounds follow. Natural subtraction alone is weaker as a check on supplied counts: `0 = 1 - 2` in Lean's naturals, yet `0 + 2 ≠ 1`. A consistent count record still does not establish which traces produced it.

## Source and exact correspondence

The read-only LGGR source is pinned at `5a132051a6ca5f44eed0d3e72c964d524b04208f`. [Custody](der_9111/evidence/source_custody.json) binds the published manuscript, ledger, complete root edition, source leaves, active adapters and exact comparison table. The earlier Omega archived root edition remains unchanged alongside the exact LGGR edition. No paper or historical receipt is rewritten.

Current remote Omega main is `0fe1da579f0bb67baf650fe6ee79447f995c61bc`; the E6 parent PR is pinned at `34548d1240cf423b2f55c46d8d5bf4655145e087`. The existing [Omega evaluator defect module](../../../lean4/WitnessedDifference/EvaluatorGluingDefect.lean) supplies `egd_eq_ngd_add_pgd`, `defect_kinds_partition_length` and `egd_eq_length_sub_zdr`. E1 transports all three class predicates and counts; E6 transports the exact source EGD count. These dependencies derive both source conjuncts, the independent subtraction corollary and all four count bounds. This is full statement correspondence, not placement based on similar terminology.

The original source leaf has four theorems. Its pointwise proof and subtraction proof term are retained unchanged after LF normalization, as is the complete root statement/delegation. Two original count inductions elaborate with `Classical.choice`; only their active proof terms are replaced, using the unchanged statements through the existing Omega identities. [Historical replay](../../../lean4/DerivationSources/N09Information/Der9111/Evidence/LegacyProofAudit.lean) retains all four original proof texts. Its [actual audit](der_9111/evidence/legacy_proof_audit.txt) has one axiom-free declaration and three using `propext`, `Classical.choice`, `Quot.sound`; it is outside the active registry. The retained active subtraction proof loses its transitive classical dependency because its partition dependency is replaced constructively.

The active [Lean module](../../../lean4/WitnessedDifference/LggrIDecomposition.lean) has eleven declarations: three axiom-free and eight using only `propext` and `Quot.sound`. [Full types](der_9111/evidence/theorem_types.txt) and [source-bound receipt](der_9111/evidence/lean.json) make the exact statements and dependencies inspectable.

## Rust and evidence

The [Rust implementation](../../../code/rust/math/information_theory/information/lggr_decomposition.rs) reuses the independently computed signed occurrence counts from E6, checks both additive equations, and rejects subtraction underflow and addition overflow. Tests cover hand-specified singletons, empty input, cancellation, repeated traces, all ZDR forms, every ordered list of lengths zero through five, reversal and every concatenation split. A supplied consistent `usize::MAX` count record is accepted without claiming an actual slice of that size.

The comparison reuses the exact [E6 table](der_9110/evidence/comparison.tsv), SHA-256 `1f3357760b6a4502c469b5d04151892a1093524a72648e8110d2ed162e4ae2f9`, at parent `34548d1240cf423b2f55c46d8d5bf4655145e087`. Each run freshly regenerates the Rust table, checks equality to the preserved bytes, validates every row with the new Rust checker, and runs the [E7 Lean oracle](../../../lean4/DerivationSources/N09Information/Der9111/Evidence/E7Oracle.lean). It recalculates source and Omega counts, signed sums, occurrence flags, both identities and the guarded complement. All 37,449 rows agree. This bounded executable result does not replace the arbitrary-list Lean theorem.

Twelve corrupted tables exercise omitted defect classes, signed cancellation, the empty partition, truncated subtraction, swapped classes, balanced but wrong traces, deduplication, signed values, occurrence flags, omitted coverage and identity/order. Twelve [Lean statement mutants](../../../code/rust/checks/checks_g09/tests/test_lggr_decomposition.rs) are rejected; the original compiles. The [numerical execution](der_9111/evidence/numerical_execution.json), [validation](der_9111/evidence/validation.json), [author review](der_9111/evidence/author_review.md) and [custody](der_9111/evidence/source_custody.json) distinguish these checks.

## Boundary

Supplied Boolean verdicts, finite lists and Lean core are admitted; no empirical evaluator adequacy, nonbinary generalization or weighted-kernel theorem is inferred. DER-9111 depends on OWE-01, DER-162, DER-9105 and DER-9110. This is a separately reviewed, unmerged PR slice. Remote-main integration and complete publication migration remain separate; LGGR deletion is disabled.
