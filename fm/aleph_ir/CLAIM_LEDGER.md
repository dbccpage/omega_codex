# Claim ledger — MUSE-IR-001 + MUSE-IR-002 remediation

AuthorityEffect: None. Evidence classes: kernel-checked (Lean replay),
executable construction, finite exhaustive, arithmetic/syntactic lead,
supplied (not recomputed). Toolchain: Lean 4.35.0, toolchain-upgraded
vs Astra's 4.33.0 pilot unless stated.

| # | Claim | Class | Evidence | Does not establish |
|---|---|---|---|---|
| IR-01 | 39-file pilot pairs/laws/adjudication reproduce byte-identically under 4.35.0 (29 pairs 5/7/1/1/15; 42 hits 18/15/7/1/1; 12 rfl axiom-free). Review: reported, independent replay outstanding. MUSE-IR-002: raw-byte sha256 comparison + pinned manifest; strict regression fails on missing evidence (27/27 strict pass locally) | kernel-checked + executable | baseline outputs; tests/reproduction_manifest.json; run_regression.py --strict | 4.33.0 behaviour; corpus prevalence/recall; independent replay by reviewer |
| IR-02 | Record count 2,414 vs Astra 2,415: +4 thm = FiniteDistinction source drift (identified by name); −5 def = toolchain helper-emission effect (not decl-identified) | executable | pinned-bytes compile/export diff; 38/39 blobs match pin | Identity of the 5 defs |
| IR-03 | Detector recovers all 42 pilot law hits and exactly 29 cross pairs on pilot IR; +63 reconstruction and +19 certificate leads are extensions beyond pilot shapes | executable (syntactic leads) | detect run on decl.jsonl, 0 pilot hits missing | That extra leads satisfy complete law contracts |
| IR-04 | Failed `rfl` ⇒ unresolved, never inequivalence; `sorryAx` demotes; axioms recorded per edge. MUSE-IR-002: relation-specific class requires validated edge contract (structural shape checker); proved-but-mismatched statement = `kernel-checked-statement`, not promoted (And.intro counterexample test). Env digest is a labelled partial replay fingerprint, provenance-binding use prohibited | executable tests + kernel-checked fixtures | verify tests; test_remediation_slice_b.py (14) | Contracts beyond implemented shapes (conservative demotion); complete environment binding |
| IR-05 | Incompatible law joins refused for implemented compatibility predicates only | executable tests | detect tests, classifier-N + decoder-M case | Compatibility notions not implemented; validity of compatible joins |
| IR-06 | Hot-bucket cutoff recorded `incomplete=true` with total/emitted/omitted — emission bound, not computational bound (in-bucket scoring still quadratic) | executable tests | detect tests | Completeness of truncated bucket; bounded runtime |
| IR-07 | LLR append obstruction finite model: [7],[8] merged at [0], append 7 separates; 0 of 729 word functions is an append decoder | finite exhaustive | obstruction tests | General append theorem (owned by PartitionAppendObstruction.lean, supplied) |
| IR-08 | Partition refinement returns coarsest stable refinement, ≤ \|X\|−b₀ strict passes, distinguishing word per split | executable vs brute force | 150 seeded random instances | Infinite carriers; partial transitions without policy |
| IR-09 | Joint-intersection fiber test catches three-way lawful-response failure pair tests miss | executable construction | obstruction tests | General lawful-response theory |
| IR-10 | Inventory resume key = source digest + revision + package + pinned/checked toolchain + imports + closure digest; two-pass discovery/resolution; toolchain/dependency changes invalidate transitively; quoted identifiers parsed. (Pre-remediation claim incorrect across environment changes — review P1, fixed) | executable tests | TestInventoryResumeKey (4 acceptance tests) | Corpus-scale performance (~185k files untested) |
| IR-11 | Index schema v2: recursive content-keyed immutable expr DAG (Resolve(Persist(e))=e tested, 300 generated trees, both insertion orders); environment-qualified identities per relation; invalidation propagates to derived evidence; active replacement after stale. (Pre-remediation persistent DAG + evidence identity incorrect — review P0/P1, fixed; v1 DBs refused, re-ingest) | executable tests | test_remediation_slice_a.py (15); pilot ingest 2,569 records | Concurrent-writer behaviour; checked_edge identity excludes axiom audit (same theorem/env dedups to first) |
| IR-12 | ExportIR superset extraction: 2,569 records incl. ctor/recursor/inductive from pilot oleans, 2.6 s. MUSE-IR-002: shared versioned schemas; end-to-end source→compile→ExportIR→index→detect→verify→checked_edge→evaluate test passes without manual conversion | executable | integration run; test_schemas_e2e.py (12) | `quot` kind (compiles, unexercised); proof bodies (flag off); third-corpus derivation untested |
| IR-13 | Evaluation on pilot ground truth: normalized-tree 5/13 bridges, name-search 2 false promotions, replay 0 false promotions, stale-toolchain evidence never promoted. MUSE-IR-002: evaluator consumes exporter/verifier schemas directly (source_file/level_params, class/relation) | executable on pilot ground truth | evaluate + regression; e2e test | Held-out recall; other corpora; conditional/propositional scored UNRESOLVED (recorded decision) |
| IR-14 | Adversarial fixtures (9 shapes) compile and behave as asserted; MUSE-IR-002: tests exercise shipped ExportIR.lean by default, not external pilot exporter | kernel-checked fixtures + executable | 9 fixtures under 4.35.0, 15 tests | Detector/exporter behaviour on untested adversarial shapes |
| IR-15 | LLR functionality owners mapped; LLR unmodified | supplied + fetched listing/README | baseline report §5 | Typed occurrence selection body (file not in 39, headline only) |
| IR-16 | Astra pilot numbers at 4.33.0 (2,415 records etc.) | supplied | Aleph_IR_NF.md, pilot TSVs | — (not recomputed at 4.33.0; out of scope per toolchain decision) |

Open: corpus inventory dry run, detector quadratic in-bucket scoring,
law-lead precision sample, hold-out evaluation, typed occurrence owner,
independent pilot replay, complete environment binding, checked_edge
axiom-audit identity. CI failures on PR #1273 appear unrelated
(missing TypeScript/Rust paths; PR touches only fm/aleph_ir/) but base
equivalence is unestablished — not claimed. See
IMPLEMENTATION_STATUS.md and REMEDIATION_LOG.md.
