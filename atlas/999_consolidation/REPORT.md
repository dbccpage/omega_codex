# atlas/999_consolidation vs the atlas tree — consolidation report

**Base:** live main `dcf97bc1703a846237c51de9a7107deaf392af33`, re-pinned
2026-12-27 (Jeremy's pins `6fe70d1f`/`d8dfa9a9` treated as content
references). All 32 source files were downloaded and blob-verified against
the base. Atlas inventory: 12,924 files across all top-level `atlas/`
folders (walk completed with retries; no folder left unwalked). Byte-identity
test: **no** 999 blob appears anywhere else in `atlas/` — every duplication
below is content-level, established by diff/search evidence per section.

**Final counts (32 files):** fully duplicate in atlas **2** · fully absorbed
into new papers **9** · held **21**. Deletions are ledgered only
(`DELETION_LEDGER.md`), never executed.

## 1. 999 census (32 files, ~13.3 MB)

| File | Size | What it is |
|---|---|---|
| all.svg / ancestry.svg / bridges.svg / map.svg | 1.46 MB / 84 KB / 21 KB / 46 KB | Generated claim-graph visualizations ("Complete map of institutional knowledge transfer", "Why three symbols require two fixed bits", "Open bridges…") |
| archive_index.html | 506 KB | Generated "LGGR source index" page |
| map.html / map.png | 2.40 MB / 187 KB | Interactive claim-graph viewer page + render |
| viewer.js / viewer.css / viewer.html.in | 18 KB / 8 KB / 5 KB | Claim-graph viewer application (reads embedded graph/claims/terms/obligations/receipts) |
| claim_map.csv / mergedyaml.yaml | 79 KB / 377 KB | The IK-CLM claim crosswalk dataset — three renderings of one dataset with mergedjson: mergedyaml is the fullest form (110 claims + 12 obligations IK-OBL-* + 272 terms IK-TERM-*; despite the extension it is concatenated JSON arrays, not YAML); claim_map.csv is its 15-column flat projection (110 rows) |
| mergedjson.json | 4.42 MB | 76 concatenated JSON documents (not one JSON doc): 67 receipt/audit/manifest objects (schemas incl. `lean-build-receipt/3`, `rust-checker-receipt/2`, `cogwar-research-dag/1`) + 9 arrays carrying the same 110 IK-CLM claims in ID blocks, an 18-record paper/edition hash register, and 238 archived LGGR claim records |
| mergedmarkdown.md | 2.90 MB | Generated concatenation of ~260 cognitive-warfare corpus documents (195 distinct titles; a ~48-document AST/Institutional-Dark-Age block is triplicated). Embedded `Repo File:` manifests name source homes under `atlas/archive/100_cognitive_warfare/…` and `dag/derivations/…` — paths that no longer exist in atlas |
| mergedlean.lean | 203 KB | Concatenated experiment Lean: 234 theorem + 211 def + 26 structure + 36 inductive, 200 `#print axioms`, 28 mid-file imports, 17 namespaces; the `Experiment.InstitutionalCorrectionModel` block appears twice |
| mergedpython.py | 488 KB | Concatenated Python corpus (24 `__main__` blocks, ~49 scripts: anomalon_pedagogy S1–S9 migrations, fiber sweeps, the map/archive-index generators, institutional-reasoning tests…) |
| mergedrust.rs | 177 KB | Concatenated Rust lifted from the `inquiry_boundary` crate (25 `#[test]`s; would not compile standalone as merged) |
| network.mjs / replay.mjs / browser_check.cjs / run_controls.sh | 13 / 11 / 6 / 5 KB | Experiment controls: GF(2) evaluator, replay receipt checker, Playwright check, PR #1513 fail-closed controls runner |
| claims.md | 10 KB | Programme claim ledger: ACT-01…ACT-06, GOV-01, REC-01, ECON-01/02, INT-01, INST-01, LIM-01, INTG-01 + milestone ledger INS-01…CW-DAG-01 |
| research_core.md | 19 KB | Canonical manuscript "Actors, intuition, institutions, and witnessed decisions" (§§1–10, prose proofs §§3, 5) |
| institution.md | 30 KB | Executable institutional reasoning: run guide, removed Python API record, lifecycle, evidence, Engine contract v1, delivery record, pre-publication review |
| sources.md | 11 KB | Source custody (ORPNI/LEVIN notes w/ SHA-256, pinned repos) + prior-art comparison |
| can intelligence stick and grow.md | 8 KB | Programme framing: conceptual spine, Genesis-to-Reality crosswalk, next falsifiable step |
| crosswalk_19l57g1.md | 4 KB | Terminology crosswalk to the 19L57G1 finite core; lemma L0 |
| derivation_unit_taxonomy.md | 3 KB | Derivation-unit definition; six classes |
| perception_divergence.md | 12 KB | Institutional vs actor perception divergence: finite model, 15 Lean theorems, Rust checker, Challenger instance (A0–A8) |
| lggr.md | 48 KB | 3-in-1 concatenation: ANA-005 paper + LGGR monograph index + ANA-005 README |
| hidden_chord_square.md | 1 KB | Link-preserving pointer stubs to the chord-square records DER-338/339/340/342 |
| mergedtext.txt | 53 KB | Three pieces concatenated without separators: draft report "Cognitive Warfare Exploit Matrix & Architectural Threat Report" (§§1–6), a raw Lean `#print axioms` output block, and an "Institutions That Can Know" summary document |
| map.html (detail) | — | Built viewer instance: embedded graph of 725 nodes / 1,040 edges / 110 claims / 272 terms / 12 obligations / 10 receipts; archive_index.html is the matching static index of 238 registered LGGR source spans (custody OWE-8114…8121) |

## 2. Per-section match table (atlas test)

| 999 content | Atlas match | Evidence |
|---|---|---|
| lggr.md Part A (paper §§1–6, Stages A–D) | **DUPLICATE** — `atlas/ANA-098-LGGR-IX/paper.md` | Full diff: 46/190 lines differ, all header/link-path edits; `local_false_green_iff`, Stage A–D structure identical |
| lggr.md Part B (monograph index, Vols I–IX) | **DUPLICATE in substance** — `atlas/ANA-090…097-*/paper.md` per volume; series links in `ANA-098-LGGR-IX/README.md` | Vol. VII declaration list verified name-for-name in `ANA-096-LGGR-VII/paper.md`; index-as-document found nowhere else (search total 1 = the 999 file) but it is an index of surviving papers, not new substance |
| lggr.md Part C (ANA-005 README) | **DUPLICATE in substance** — Part B tables + `ANA-098-LGGR-IX/README.md` | Reading-order and level tables restate the index/README |
| hidden_chord_square.md (all 3 stubs) | **DUPLICATE** — `ANA-098-LGGR-IX/paper.md` §3 Stages A–D | File's own text: content "maintained in paper.md", stubs kept only so links resolve |
| claims.md (ACT-*/ECON-*/…/CW-DAG-01) | **NO MATCH in atlas** | Code search: `ACT-01` in atlas only in 999 files; `CW-DAG-01` total 1 repo-wide (999 claims.md). COGOPS/002's ledger uses none of these IDs |
| research_core.md §§1–10 | **NO MATCH in atlas** | Title/claim search negative in atlas; COGOPS/002 paper is a different, rewritten manuscript (no ACT IDs, no policy-iff-fibers statement, no 585-case test) |
| institution.md (all sections) | **NO MATCH in atlas** | Engine contract v1, delivery record, review exist in no atlas file (search + COGOPS/002 comparison) |
| sources.md | **NO MATCH in atlas** | ORPNI/LEVIN custody table found only in 999 (atlas scope) |
| can intelligence stick and grow.md | **NO MATCH in atlas** | Search negative in atlas |
| crosswalk_19l57g1.md | **NO MATCH in atlas** | `knows_family_iff_joint` in atlas only in 999 files |
| derivation_unit_taxonomy.md | **NO MATCH in atlas** | `derivation_candidate` in atlas only in the 999 file |
| perception_divergence.md | **NO MATCH in atlas** | In atlas, only 999 + a change-log mention; its Lean/Rust homes are outside atlas (see §5) |
| mergedtext.txt — piece 1: Exploit Matrix report §§1–6 | **NO MATCH in atlas** | Title phrase repo-total 1 (999); "Synchronous Masquerade" passage also in `experiments/pedagogy/…` (outside atlas) |
| mergedtext.txt — piece 2: `#print axioms` output (ObserverBridge, ProcessWitnessEdition, SituatedInquiry, WarrantAndDeception) | Receipt data, no atlas home | Carried into COGOPS/008 as supplied receipt text (ledger X9) |
| mergedtext.txt — piece 3: "Institutions That Can Know" summary | **DUPLICATE in substance** — summary of `atlas/ANA-006-COGOPS/002_institutions_that_can_know/paper.md` | Carried into COGOPS/008 only because it is part of the source file; ledgered X10 as a summary with no independent claim |
| claim_map.csv / mergedyaml.yaml (IK-CLM-0001…0110) | **NO MATCH in atlas** (dataset) | `IK-CLM-0001` in atlas only inside 999 files; the mapped papers (LGGR I–VIII, COGOPS/002, CW 000–014) exist in atlas, the crosswalk dataset does not |
| mergedmarkdown.md (~260 docs) | **MIXED / NOT ESTABLISHED** | Sampled: Hector's-box documents survive in `atlas/ANA-006-COGOPS/005_…/docs/`; APS/CAND documents not located in atlas; per-document coverage not proven → no deletion |
| mergedlean / mergedpython / mergedrust | **NO byte/declaration-identical atlas owner established** | Concatenations of experiment code; rule: code dies only on identity with a named owner — not met |
| mergedjson.json (76 records) | Data, not prose | Receipts/records; no paper disposition applies |
| Visualizations + viewer + controls (11 files) | Generated artifacts/tooling | Render or operate on the claim graph / LGGR sources; not paper material |

## 3. New papers created (staged)

Next free COGOPS numbers at base were 006–008 (folder holds 000–005).

| Paper | Sources absorbed | Notes |
|---|---|---|
| `atlas/ANA-006-COGOPS/006_actors_intuition_institutions_and_witnessed_decisions/` (paper.md 75,570 B + paper_claim_ledger.md) | research_core, can-intelligence, institution, crosswalk, taxonomy, sources, claims | Coverage machine-checked (COVERAGE_LEDGER.md); ledger statuses carried unchanged and labelled source-stated — nothing re-run |
| `atlas/ANA-006-COGOPS/007_institutional_vs_actor_perception_divergence/` (paper.md + ledger D1–D7) | perception_divergence | Assumptions A0–A8 ledgered as supplied/stylized, as the source itself states |
| `atlas/ANA-006-COGOPS/008_cognitive_warfare_exploit_matrix/` (paper.md + ledger X1–X10) | mergedtext.txt (all three pieces) | Report claims labelled **ASSERTED**; the axiom-output piece ledgered as supplied receipt text (X9); the Institutions summary ledgered as a summary of COGOPS/002 (X10) |

## 4. Held files (21) — not deleted, with reasons

- **Generated corpus aggregate:** `mergedmarkdown.md` — per-document atlas coverage mixed and unproven (§2).
- **Data / receipts:** `mergedjson.json` (76 JSON records), `claim_map.csv`, `mergedyaml.yaml` (IK-CLM crosswalk dataset; no atlas home, not paper prose).
- **Code (rule: identity with a named owner or it stays):** `mergedlean.lean`, `mergedpython.py`, `mergedrust.rs`, `network.mjs`, `replay.mjs`, `browser_check.cjs`, `run_controls.sh`.
- **Viewer application:** `viewer.js`, `viewer.css`, `viewer.html.in`.
- **Generated visualizations/indexes:** `all.svg`, `ancestry.svg`, `bridges.svg`, `map.svg`, `map.html`, `map.png`, `archive_index.html`.

## 5. Findings the parent/Jeremy should see

1. **Out-of-atlas twins.** The atlas test governs the brief, but most of the
   "unique" institutional package also exists outside atlas at
   `dag/derivations/cw_migration/source/documentation/programme/` —
   crosswalk and taxonomy identical modulo CRLF; `can intelligence…` is that
   folder's README, identical modulo CRLF; sources/perception differ only in
   link paths; institution.md differs by the four `wo_008` notes, which exist
   only in the 999 copy (and are preserved in COGOPS/006 Part III). If Jeremy
   wants repo-level (not atlas-level) uniqueness to govern, COGOPS/006 is a
   second home for that package and the 999 deletions in ledger §B should be
   re-pointed at the dag/ survivors instead.
2. **Broken links in atlas.** `atlas/ANA-098-LGGR-IX/paper.md` and
   `README.md` link to `../ANA-005-LGGR/…` (paper, monograph index,
   LGGR_ALEPH spine) — that folder does not exist in atlas at base, and the
   LGGR_ALEPH spine files (`LGGR_MATHEMATICAL_CORE.md`, crosswalk,
   verification receipt, `lggr_controls.py`) were found nowhere in atlas.
   The 999 `lggr.md` is a copy of that folder's paper+index+README, not the
   owner; deleting it (§A) does not repair the links.
3. **Evidence discipline.** All statuses in the new ledgers are
   source-stated/supplied as labelled; this pass ran no Lean, Rust, or
   experiment checks. `claims.md`'s own scope note (finite Python evidence,
   conditional Lean statements, empirical premises unverified) is carried
   into COGOPS/006's ledger header.
