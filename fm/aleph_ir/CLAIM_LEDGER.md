# Claim ledger — MUSE-IR-001

AuthorityEffect: None. Evidence classes: kernel-checked (Lean replay),
executable construction, finite exhaustive, arithmetic/syntactic lead,
supplied (not recomputed). Toolchain: Lean 4.35.0, toolchain-upgraded
vs Astra's 4.33.0 pilot unless stated.

| # | Claim | Class | Evidence | Does not establish |
|---|---|---|---|---|
| IR-01 | 39-file pilot pairs/laws/adjudication reproduce byte-identically under 4.35.0 (29 pairs 5/7/1/1/15; 42 hits 18/15/7/1/1; 12 rfl axiom-free) | kernel-checked + executable | baseline run outputs, byte diffs vs supplied TSVs/logs; regression 19/19 | 4.33.0 behaviour; corpus prevalence/recall |
| IR-02 | Record count 2,414 vs Astra 2,415: +4 thm = FiniteDistinction source drift (identified by name); −5 def = toolchain helper-emission effect (not decl-identified) | executable | pinned-bytes compile/export diff; 38/39 blobs match pin | Identity of the 5 defs |
| IR-03 | Detector recovers all 42 pilot law hits and exactly 29 cross pairs on pilot IR; +63 reconstruction and +19 certificate leads are extensions beyond pilot shapes | executable (syntactic leads) | detect run on decl.jsonl, 0 pilot hits missing | That extra leads satisfy complete law contracts |
| IR-04 | Failed `rfl` ⇒ unresolved, never inequivalence; `sorryAx` demotes; axioms recorded per edge | executable tests | verify tests incl. separated predicates, Classical.choice capture | Semantic adequacy of caller-supplied statements |
| IR-05 | Incompatible law joins refused (operation/substitution/relation mismatch raises) | executable tests | detect tests, classifier-N + decoder-M case | That all compatible joins are mathematically valid |
| IR-06 | Hot-bucket cutoff recorded `incomplete=true` with total/emitted/omitted | executable tests | detect tests | Completeness of any truncated bucket |
| IR-07 | LLR append obstruction finite model: [7],[8] merged at [0], append 7 separates; 0 of 729 word functions is an append decoder | finite exhaustive | obstruction tests | General append theorem (owned by PartitionAppendObstruction.lean, supplied) |
| IR-08 | Partition refinement returns coarsest stable refinement, ≤ \|X\|−b₀ strict passes, distinguishing word per split | executable vs brute force | 150 seeded random instances | Infinite carriers; partial transitions without policy |
| IR-09 | Joint-intersection fiber test catches three-way lawful-response failure pair tests miss | executable construction | obstruction tests | General lawful-response theory |
| IR-10 | Inventory resume idempotent; changed digest invalidates; pinned≠checked toolchain ⇒ unsupported | executable tests | inventory tests on synthetic tree | Corpus-scale performance (~185k files untested) |
| IR-11 | Index: multi-owner preserved, dedup, bounded keyset queries, rollback crash-safety, stale retained on invalidation | executable tests | index tests; pilot ingest 2,569 records | Concurrent-writer behaviour |
| IR-12 | ExportIR superset extraction: 2,569 records incl. ctor/recursor/inductive from pilot oleans, 2.6 s | executable | coordinator integration run | `quot` kind (compiles, unexercised); proof bodies (flag off) |
| IR-13 | Evaluation: normalized-tree finds 5/13 bridges, name-search 2 false promotions, replay 0 false promotions, stale-toolchain evidence never promoted | executable on pilot ground truth | evaluate + regression table | Held-out recall; other corpora |
| IR-14 | Adversarial fixtures (changed hypothesis, reversed implication, reordered args, universe diff, empty domain, altered literal, toolchain mismatch, wrapper, same-name) compile and behave as asserted | kernel-checked fixtures + executable | 9 fixtures under 4.35.0, 15 tests | Detector behaviour on untested adversarial shapes |
| IR-15 | LLR functionality owners mapped; LLR unmodified | supplied + fetched listing/README | baseline report §5 | Typed occurrence selection body (file not in 39, headline only) |
| IR-16 | Astra pilot numbers at 4.33.0 (2,415 records etc.) | supplied | Aleph_IR_NF.md, pilot TSVs | — (not recomputed at 4.33.0; out of scope per toolchain decision) |

Open: corpus inventory dry run, detector quadratic in-bucket scoring,
law-lead precision sample, hold-out evaluation, typed occurrence owner.
See IMPLEMENTATION_STATUS.md.
