# Omega Codex source audit handoff for Claude

Please independently review the findings and proposed import decisions in this package, correct unsupported conclusions, and return a prioritized report for discussion with the user and Codex. The main question is which existing mechanisms Omega should reuse, which small adaptations are justified, and which sources should remain references. The current recommendation is to repair a concrete certificate-input defect within its existing owner before considering a new joint-table normalizer.

The package contains source-discovery records, close reviews, a proposed epic, four verbatim simplex YAML references with their source license, and one executable diagnostic. It adds no mathematical implementation. Follow the repository's [AGENTS.md](../../../../AGENTS.md) and [CONTRIBUTING.md](../../../../CONTRIBUTING.md): agree the source, assumptions, intended result, checks and open questions before a new reconstruction slice; preserve archives and manifests; do not merge without the user's instruction. This handoff does not approve a reconstruction slice.

**Read these first, in order:**

1. [Latest epic](epic.json), including the round-three ownership findings and priorities. `epic_round1.json` and `epic_round2.json` preserve earlier proposals.
2. [Round-three close reviews](normal_forms_close_review_round3.json), then [round two](normal_forms_close_review_round2.json). Each record gives the exact source hash, reading extent, findings, and import decision.
3. [Certificate-length reproduction](omega_certificate_length_reproduction.json) and its [diagnostic script](reproduce_omega_certificate_lengths.py).
4. [Curated positive reviews](curated_relevant_files.json), [coverage index](audit_index.json), and [remaining queue](remaining_review_queue.json). Consult the per-source files for the underlying screening decisions and preserved earlier assessments.

**Coverage and evidence limits**

The inventory contains 22,077 file records across six source roots. Most received automated content screening; binary/generated artifacts were inventoried, and specified cache/dependency directories were excluded. Three subagents and the primary agent performed the review; Opus was unavailable. Do not describe this as forty Opus agents or exhaustive close reading.

The two focused normal-form passes contain 35 and 37 reviews, respectively: 72 total. Their combined file-level dispositions are 18 candidates for adaptation after slice agreement, 14 cases for reusing existing work, 32 references, and 8 exclusions from import. These counts are files, not approved projects. The broader curated list contains 114 positive review records, including earlier and library reviews. Some reviews cover explicit sections rather than whole files. Another 4,136 positive automated selections are queued; the queue excludes already reviewed excerpts and is not a count of fully validated papers.

`relevant: 1` means useful to the declared investigation, not correct, executable, novel, or ready to import. A relevant source may receive `do_not_import` because it provides a useful counterexample or warning. A zero is not a deletion instruction. Summaries and relevance explanations appear only for positive current records; historical assessments can retain earlier decisions.

The recorded validation rehashed all 22,077 inventoried source files and the reference copies. This is custody/record validation, not proof checking. No legacy Rust or Lean build, theorem axiom census, or external literature verification was performed. The only new runtime finding is the three-case diagnostic against current Omega Python code below.

Two corrections and data-reading cautions matter:

- **Duplicate count correction:** earlier chat summaries overstated the cross-library duplication. The saved inventories show 6,102 shared SHA-256 groups covering 6,102 CODA paths, not all 6,130 CODA files. `libraries/duplicates.json` has 6,130 duplicate groups in total; 28 are within one root only. The remaining 28 CODA paths have no byte-identical `.ana` counterpart in this snapshot. Do not deduplicate on filename alone.
- **Library decisions have two layers:** `libraries/semantic_reviews.json` is a separate ten-record supplement. Six `.ana` sources are positive there but remain zero in the original automated screen: BNF quotients (`LIB-019312`), optimizer quotient (`LIB-020718`), category notes (`LIB-019004`), categorical naming (`LIB-020697`), sheaf planning (`LIB-020776`), and capability sheaves (`LIB-020978`). Prefer the stated semantic assessment for those files and preserve the screening history. Reconciliation into one explicit current-decision view is an audit-maintenance candidate.

**Source custody and access**

| Source | Revision or custody | Requested root |
|---|---|---|
| Omega baseline | `23625844698e11754968b147eaed837790862152` | This repository |
| Simplex normal forms | `e7320e8286ae761a2475ddbdccdfdd98ff9c75f8` | `C:\Users\a343o\source\repos\simplex-normal-forms` |
| Anomalon | `159abc216f9e25d29409569a7c3c2b47da30019e` | `lean4`, `omega_engine/crates_rs`, `omega_engine/moscow/govt/intelligence_community/special_access_programs/cognitive_warfare/documentation`, and `omega_engine_library/coda_library/markdown` under `C:\Users\a343o\source\repos\anomalon` |
| Additional library | Unversioned; per-file SHA-256 | `C:\.ana\library` |

The two source repositories had clean tracked-file status at audit start; untracked cleanliness was not checked. Per-file hashes identify the bytes actually reviewed. Most legacy sources are **not** bundled here. If they are unavailable in your environment, mark source verification unavailable rather than treating our summary as an independent reread. The libraries contain local transcriptions whose publication metadata and claims require primary-source verification before use in a reconstruction.

**Concrete findings to verify**

| Finding and owning source | Evidence and present recommendation |
|---|---|
| Current Omega `code/python/src/wdp/obstruction.py`, `verify_quotient_certificate` | The dimension check at baseline line 404 covers cochain, weights and residual, but subsequent indexing uses potential and dual without checking their lengths. A two-vertex, one-edge zero certificate is accepted; replacing either vector with `()` raises `IndexError`. This was executed and saved. Propose a narrow repair in this owner with typed refusal and valid-control regressions; no second quotient-L1 solver is needed. |
| Joint table orbit in Anomalon `omega_linear_algebra/src/pair_table_canonical.rs` and companion tests | Strongest new-normalizer candidate: apply one shared permutation to every table and decoration, choose a deterministic representative, and replay the returned permutation. Omega already has single-table orbit code in `scripts/check_pair_excess_counts.py`. Check the extension gap rather than porting a crate. An `n!` budget is not a total scalar-work or allocation bound; automorphisms may give multiple witnesses for the same representative. |
| Root gauge conventions | Omega's Python `genesis_bridges/gauge_and_transport.py` uses a root-row convention; its Lean `WitnessedDifference/RootGaugeNormalization.lean` uses a root-column convention. Both can be valid gauge choices, but their outputs must not be silently identified. Declare the convention and adapter law. |
| Exact Hodge ownership | Omega already preserves exact rational Hodge implementations in the DDC `cochain.py` and prime-algorithm `oe_prime_algorithms.py` archives, plus a numerical complex SVD implementation in the projection-obstruction atlas. Exact paths, hashes and inspected ranges are in `anomalon_code/close_review_round3.json` under `omega_owning_source_checks`. Reconcile owners first. Rust's solver/checker/packet offer useful chain-law, membership, orthogonality, reconstruction, budget and carrier-binding checks. Unique components do not imply unique potential coordinates. |
| Hodge claims in legacy sources | The simplex verifier checks reconstruction and dot products without all required operator/subspace checks. `Level17HodgeDecomposition.lean` does not prove the general direct-sum claim suggested by its header: inspect the actual limited integer-coordinate statements. No full formal Hodge theorem was checked in this audit. |
| Rational quotient and binary switching contracts | Useful fixed-order specifications, but their cited evaluator/test files are missing from the simplex checkout. Keep RREF quotient sections, Euclidean Hodge decomposition, and quotient-L1 minimization distinct. Integer-image membership also differs from rational-span membership. The standard's `qualifies_as_true_normal_form: false` flag concerns its relational-schema profile and does not itself refute a mathematical canonicalizer. |
| BSS cohomology language | A cycle-sum map used as `d1` detects nonclosed sign patterns; such patterns are not elements of `ker(d1)/im(d0)`. Separate the repair quotient/cycle-parity obstruction from the claimed cohomology class. See `simplex_normal_forms/contracts_close_review_round2.json`. |
| Smith normal form | The homology `i128` kernel has unchecked signed-minimum arithmetic and jagged-input assumptions. Do not port it wholesale. A separate BigInt implementation already carries transformation witnesses. If integer torsion is needed, verify shape, divisibility, unimodularity and `U*A*V=D` within a separately agreed scope. |
| Meron cancellation | The Rust certifier is a stronger adaptation reference than the simplex verifier: it checks duplicate IDs, involution structure, signed sums and observable pairing. Its finite nonnegative-sum scope permits zero weights or an empty positive sector; that is not the MIC contract's strict-positivity task. Ignored fixture tests are not passing evidence. |
| Quotient and certificate labels | `omega_types/quotient.rs` validates a partition, not the stronger congruence/minimality/stabilization claims suggested by labels. `quotient_mass.rs` can label a supplied nonnegative scalar as an induced norm without computing that norm. DTOs, hashes and `machine_checked` strings do not substitute for mathematical verification. |
| Quantum quotient comparisons | Phase-blind projection also forgets positive scale unless normalization is fixed. Trace-zero and all-Hermitian repair spaces are different tasks. Exact primal/dual comparisons and independent expected-contract binding are useful mechanisms; lab coverage remains an admitted premise. See `anomalon_code/certificates_close_review_round3.json`. |
| Simplex IR, relational and composition code | Recorded static gaps include duplicate/string-coerced row IDs, a fabricated transport collision, empty-dependency fallback, unsealed loss ledgers, authority inferred from supplied outcome flags, collision-prone composite keys, and reconstruction obtained from original rows rather than independent output. MVD budget exhaustion can be reported like a saturated negative. SQL lowering/installation has empty-determinant and transaction-boundary gaps. Preserve the exact scope in the round-two/three source records; avoid wholesale import. |
| Schema validation | A set-based “exactly four pillars” check admits duplicates; nonempty route lists/maps do not establish domain equality. The current YAML schema has a duplicate key. Model shape validation does not bind verification labels to proofs. The source LICENSE says Apache-2.0 while project metadata says MIT; preserve the mismatch rather than silently resolving it. |

**Proposed review output from Claude**

Return a findings report with one row per confirmed, narrowed, rejected, or unverifiable claim. Give the source path and revision/hash, inspected lines, the actual statement or behavior, any reproduction performed, its limits, and the proposed disposition. Distinguish your new evidence from this audit's static reasoning and recorded execution.

Prioritize (1) the reproduced certificate-input defect, (2) whether joint-table normalization adds a useful bounded task, (3) existing Hodge/quotient ownership and certificate gaps, and (4) audit-data consistency and selected remaining candidates. Challenge the epic's priorities if the source warrants it. For a proposed reconstruction, state source, admissions, intended result, checks, dependencies and open questions. Preserve historical receipts and original source copies. Do not infer general mathematics, physical witnessing, consciousness, or universal minimality from these bounded records.

**Verification and rerun instructions**

From the repository root, `python research/source_relevance_audit_2026_11_09/verify_handoff.py` checks the packaged manifest, parses JSON, and validates current-record relevance shape. It requires only the standard library and does not need the legacy source trees. On this Windows checkout, use `.\.venv\Scripts\python.exe` in place of `python`.

The diagnostic command is `python -B research/source_relevance_audit_2026_11_09/reproduce_omega_certificate_lengths.py`. It executes current Omega code and rewrites its diagnostic JSON. **It deliberately expects the existing bug**, so it is not an acceptance test for a fix: after a repair, use new tests that expect typed refusals and preserve this historical observation. Run on a disposable review checkout if you want to keep the package manifest unchanged.

The discovery scanners and `assemble_audit.py` depend on the original absolute Windows source paths. They regenerate reports and overlays. Do not run them casually on a checkout lacking those roots, or interpret a missing source as irrelevance. `verify_handoff.py` is the portable package check; `validation.json` is the recorded full-source validation snapshot. Earlier metadata saying “no commit/push/PR” describes the audit phase before this authorized publication.

**Files supplied**

Every published file is listed below; [handoff_manifest.json](handoff_manifest.json) supplies its exact byte size and SHA-256. The manifest excludes itself to avoid circular hashing. Generated Python caches remain local and are not part of the handoff. No pre-existing repository source file is changed by this package.

| File | Purpose |
|---|---|
| [CLAUDE_REVIEW_HANDOFF.md](CLAUDE_REVIEW_HANDOFF.md) | Review brief, findings, limits, and complete file list (this document). |
| [anomalon_code/anomalon_lean4.json](anomalon_code/anomalon_lean4.json) | Per-file inventory, relevance decisions, and positive summaries. |
| [anomalon_code/anomalon_rust.json](anomalon_code/anomalon_rust.json) | Per-file inventory, relevance decisions, and positive summaries. |
| [anomalon_code/audit_code.py](anomalon_code/audit_code.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [anomalon_code/certificates_close_review_round3.json](anomalon_code/certificates_close_review_round3.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [anomalon_code/close_review_round2.json](anomalon_code/close_review_round2.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [anomalon_code/close_review_round3.json](anomalon_code/close_review_round3.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [anomalon_code/coverage.json](anomalon_code/coverage.json) | Source coverage and screening totals. |
| [anomalon_code/recommendations.json](anomalon_code/recommendations.json) | Supporting audit findings, candidates, or proposals; consult current epic for priority. |
| [anomalon_code/refinement_review.json](anomalon_code/refinement_review.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [anomalon_code/validation.json](anomalon_code/validation.json) | Recorded validation results and their scope. |
| [apply_close_reviews.py](apply_close_reviews.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [assemble_audit.py](assemble_audit.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [audit_index.json](audit_index.json) | Source coverage, decisions, and artifact index. |
| [cognitive_documentation/audit_cognitive_documentation.py](cognitive_documentation/audit_cognitive_documentation.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [cognitive_documentation/findings_and_proposals.json](cognitive_documentation/findings_and_proposals.json) | Supporting audit findings, candidates, or proposals; consult current epic for priority. |
| [cognitive_documentation/relevant_files.json](cognitive_documentation/relevant_files.json) | Supporting audit findings, candidates, or proposals; consult current epic for priority. |
| [cognitive_documentation/review.json](cognitive_documentation/review.json) | Per-file inventory, relevance decisions, and positive summaries. |
| [curated_relevant_files.json](curated_relevant_files.json) | Consolidated positive close-review records. |
| [epic.json](epic.json) | Current proposed work and acceptance conditions; no slice approval. |
| [epic_round1.json](epic_round1.json) | Preserved first-round epic. |
| [epic_round2.json](epic_round2.json) | Preserved second-round epic. |
| [handoff_manifest.json](handoff_manifest.json) | Sizes and SHA-256 for every other published package file. |
| [libraries/ana_library.json](libraries/ana_library.json) | Per-file additional-library inventory and screening. |
| [libraries/candidates.json](libraries/candidates.json) | Supporting audit findings, candidates, or proposals; consult current epic for priority. |
| [libraries/coda_markdown.json](libraries/coda_markdown.json) | Per-file CODA inventory and screening. |
| [libraries/duplicates.json](libraries/duplicates.json) | Hash-based duplicate groups, both within and across roots. |
| [libraries/screen_libraries.py](libraries/screen_libraries.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [libraries/screen_summary.json](libraries/screen_summary.json) | Source coverage and screening totals. |
| [libraries/semantic_reviews.json](libraries/semantic_reviews.json) | Ten library close reviews, separate from original screening. |
| [normal_form_standards_close_review_round2.json](normal_form_standards_close_review_round2.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [normal_forms_close_review.json](normal_forms_close_review.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [normal_forms_close_review_round2.json](normal_forms_close_review_round2.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [normal_forms_close_review_round3.json](normal_forms_close_review_round3.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [omega_certificate_length_reproduction.json](omega_certificate_length_reproduction.json) | Recorded three-case Omega certificate diagnostic. |
| [remaining_review_queue.json](remaining_review_queue.json) | Positive automated candidates still awaiting close review. |
| [reproduce_omega_certificate_lengths.py](reproduce_omega_certificate_lengths.py) | Executable bounded diagnostic; expects the observed defect. |
| [schema_close_review_round3.json](schema_close_review_round3.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [simplex_normal_forms/audit_simplex.py](simplex_normal_forms/audit_simplex.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [simplex_normal_forms/close_review_round2.json](simplex_normal_forms/close_review_round2.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [simplex_normal_forms/close_review_round3.json](simplex_normal_forms/close_review_round3.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [simplex_normal_forms/contracts_close_review_round2.json](simplex_normal_forms/contracts_close_review_round2.json) | Source-level findings, review extent, evidence limits, and dispositions. |
| [simplex_normal_forms/copy_manifest.json](simplex_normal_forms/copy_manifest.json) | Provenance and hashes for the four verbatim YAML references and license. |
| [simplex_normal_forms/findings.json](simplex_normal_forms/findings.json) | Supporting audit findings, candidates, or proposals; consult current epic for priority. |
| [simplex_normal_forms/proposed_epic.json](simplex_normal_forms/proposed_epic.json) | Supporting audit findings, candidates, or proposals; consult current epic for priority. |
| [simplex_normal_forms/reference_copies/LICENSE](simplex_normal_forms/reference_copies/LICENSE) | Verbatim source license. |
| [simplex_normal_forms/reference_copies/contracts/_golden_nfs/normal_form_contract_schema.yaml](simplex_normal_forms/reference_copies/contracts/_golden_nfs/normal_form_contract_schema.yaml) | Verbatim YAML reference; not an implemented Omega contract. |
| [simplex_normal_forms/reference_copies/contracts/_golden_nfs/standard.yaml](simplex_normal_forms/reference_copies/contracts/_golden_nfs/standard.yaml) | Verbatim YAML reference; not an implemented Omega contract. |
| [simplex_normal_forms/reference_copies/contracts/nf.change.rational_quotient.yaml](simplex_normal_forms/reference_copies/contracts/nf.change.rational_quotient.yaml) | Verbatim YAML reference; not an implemented Omega contract. |
| [simplex_normal_forms/reference_copies/contracts/nf.change.sign_switching.yaml](simplex_normal_forms/reference_copies/contracts/nf.change.sign_switching.yaml) | Verbatim YAML reference; not an implemented Omega contract. |
| [simplex_normal_forms/review.json](simplex_normal_forms/review.json) | Per-file inventory, relevance decisions, and positive summaries. |
| [simplex_normal_forms/validation.json](simplex_normal_forms/validation.json) | Recorded validation results and their scope. |
| [simplex_normal_forms/verify_audit.py](simplex_normal_forms/verify_audit.py) | Audit generation or validation utility; inspect source-root requirements before running. |
| [validation.json](validation.json) | Recorded validation results and their scope. |
| [verify_handoff.py](verify_handoff.py) | Portable package hash, JSON, and relevance-shape verifier. |
