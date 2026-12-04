# 03 — Subject Taxonomy, Multi-Domain Extensions & Estate Crosswalks

- **AuthorityEffect:** None.
- **Primary sources:** [`dag/taxonomy/README.md`](../../dag/taxonomy/README.md), [`operations/dag/taxonomy/catalogue.py`](../../operations/dag/taxonomy/catalogue.py), [`dag/taxonomy/subject_systems.json`](../../dag/taxonomy/subject_systems.json), [`dag/taxonomy/vocabulary.json`](../../dag/taxonomy/vocabulary.json), [`dag/taxonomy/summary.json`](../../dag/taxonomy/summary.json), [`dag/v2/schemas/taxonomy_extension.schema.json`](../../dag/v2/schemas/taxonomy_extension.schema.json).

---

## 1. Purpose: Subject Classification Without Folder Silos

[`dag/taxonomy/`](../../dag/taxonomy/README.md) stores the controlled-vocabulary topic registries, statement review ledgers, and generated TSV crosswalks across `dag/derivation_dag.json` and the physical repository—without requiring physical folders to mirror every subject hierarchy (a single claim can span mathematics, physics, and computer science, and one Lean/Rust file can support multiple DAG nodes). Its executable Python generator, comparison script, and unit tests live in [`operations/dag/taxonomy/`](../../operations/dag/README.md).

The catalogue records the LF-normalized SHA-256 of its derivation graph as `dag_sha256_lf` in the generated summary. A change to a reviewed statement makes `catalogue.py generate` and `check` fail on the affected claim until its statement review is renewed. [Current catalogue summary](../../dag/taxonomy/summary.json)

---

## 2. Pluggable Subject Systems & Vocabulary Extensions

[`subject_systems.json`](../../dag/taxonomy/subject_systems.json) and [`vocabulary_extensions/*.json`](../../dag/taxonomy/vocabulary_extensions/) conform to [`dag/v2/schemas/taxonomy_extension.schema.json`](../../dag/v2/schemas/taxonomy_extension.schema.json). Seven subject systems are registered:

| `system` | `domain` | `code_pattern` | `cross_domain_default_edge` | Vocabulary Coverage |
|---|---|---|---|---|
| `MSC2020` | Mathematics | `^[0-9]{2}(?:[A-Z](?:[0-9]{2})?)?$` | `derives` | `76` entries in `vocabulary.json` |
| `PhySH` | Physics | `^[0-9a-f-]{36}$` | `motivates_bridge` | `7` entries in `vocabulary.json` |
| `PhilPapers` | Philosophy | `^[a-z0-9-]+$` | `motivates_bridge` | `6` entries in `vocabulary.json` |
| `ACM_CCS` | ComputerScience | `^[0-9]{8}$` | `derives` | `3` entries in `vocabulary_extensions/cs_acm_ccs.json` |
| `IEEE` | Engineering | `^[A-Za-z0-9._:/-]+$` | `motivates_bridge` | `3` entries in `vocabulary_extensions/engineering_ieee.json` |
| `MeSH` | Medicine | `^(?:[DCGM][0-9]{6,9}\|[A-Z][0-9]{2}(?:\.[0-9]{3})*)$` | `motivates_bridge` | `3` entries in `vocabulary_extensions/medicine_mesh.json` |
| `ATLA` | Theology | `^[A-Za-z0-9._:/-]+$` | `motivates_bridge` | `3` entries in `vocabulary_extensions/theology_atla.json` |

Each node carries one **primary** subject and zero or more **secondary** subjects, plus a **claim_role** (e.g., construction, characterization, impossibility result, countermodel, verification procedure, open obligation) and a **descriptive_slug** (`^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$`). Notice the distinction between **subject** and **method**: using Lean 4 to verify a Gauss–Bonnet identity makes Lean the evidence method for a geometry claim, whereas proving soundness of a finite proof checker belongs under mechanization of proofs (`MSC2020 68V15` / `03B35`).

---

## 3. Review Governance & Comparison Bases

[`dag/taxonomy/summary.json`](../../dag/taxonomy/summary.json) records exact review coverage across all `4,802` canonical nodes:

- **`topic_review` states:**
  - `statement-reviewed` (`4,433`): Direct human/source review of the claim statement, binding `reviewed_statement_sha256`, primary/secondary subjects, descriptive slug, and rationale in [`reviews.json`](../../dag/taxonomy/reviews.json).
  - `identical-claim-text` (`335`): Inherits classification along an unqualified affirmative discharge edge whose source, target, normalized text, and edge-note SHA-256 are pinned in [`inherited_discharges.json`](../../dag/taxonomy/inherited_discharges.json).
  - `reviewed-catalogue-record` (`34`): Bundled or diffuse registration with no single primary subject, keeping its intake role and rationale.
- **`review_comparison` bases (`reviewed_against`):**
  1. `recorded-discharge` (`674`): Requires an affirmative discharge link and binds the edge note's SHA-256.
  2. `shared-lean-declarations` (`72`): Shares registered Lean file, module, and declaration set while classifying each statement on its own terms (`OWE-7115` vs. `DER-16203`).
  3. `original-host-replay` (`36`): Links an open native obligation (`OWE-4595`) to a classical-host replay (`DER-24595`) without closing the native obligation.
  4. `priced-obligation-counterexample` (`12`): Links a priced obligation (`OWE-4603`) to a checked countermodel.
  5. `recorded-correction` (`2`): Preserves primary-source corrections (`OWE-6037`, `OWE-6091`) beside historical intake wording.

### Naming Conventions Checked by `catalogue.py`

- **Derivations:** `der_<number>_<topic>.md` or `owe_<number>_<topic>.md` (or a folder of the same stem with `README.md`).
- **Lean 4:** `PascalCase` filenames and import directories (`lean4/...`).
- **Rust:** `snake_case` module filenames and `UpperCamelCase` types (`code/rust/...`).

---

## 4. Inventory & Crosswalk Files in `dag/taxonomy/`

| File | Key & Purpose |
|---|---|
| [`dag_subjects.tsv`](../../dag/taxonomy/dag_subjects.tsv) | Claim-first master table (`4,802` rows): joins `dag_id` to `bucket`, `status_detail`, `dag_layer`, `source_stage`, `claim_role`, `topic_review`, `primary`, `secondary`, `descriptive_slug`, `reviewed_against`, `review_comparison`, and `rationale`. |
| [`subject_claims.tsv`](../../dag/taxonomy/subject_claims.tsv) | Subject-first reverse index: keyed by `(system, code, subject_key)` listing each assigned claim's role, descriptive derivation stem, and registered `document_references`, `lean_sources`, `rust_sources`, `rust_checks`, and `registered_receipts`. |
| [`artifact_references.tsv`](../../dag/taxonomy/artifact_references.tsv) | The 4,774 registered role/path rows include 4,689 tracked directly, 79 verified Lean relocations, two located Lean sources with different receipt digests, and four missing recorded paths. Each row gives its role, current path, resolution, and DAG IDs. |
| [`file_estate.tsv`](../../dag/taxonomy/file_estate.tsv) & [`estate_folders.tsv`](../../dag/taxonomy/estate_folders.tsv) | Inventory of 263,016 tracked file paths across eight roots, including papers, fixtures, and other non-source material. The Lean estate includes `fm/lean` and `lean4` with their distinct physical paths. The other roots are `dag/derivations`, `code/rust`, `atlas/archive`, `experiments`, `normal_forms`, and `education`. File rows give DAG registration, naming style below the root, and reviewed subjects. |
| [`derivation_folders.tsv`](../../dag/taxonomy/derivation_folders.tsv) | Derivation-only folder rollup (`tracked_files_below`, `referenced_files_below`, `dag_ids_linked_below`). |
| [`source_ids.tsv`](../../dag/taxonomy/source_ids.tsv) & [`source_stage_topics.json`](../../dag/taxonomy/source_stage_topics.json) | Tracks the pinned embedded TFQM source graph (`1,026` source nodes, `609` with stage context) and maps TFQM stage names to controlled subjects without equating raw ID collisions with claim identity. |
| [`lean_source_bindings.tsv`](../../dag/taxonomy/lean_source_bindings.tsv) & [`lean_migration_binding_audit.tsv`](../../dag/taxonomy/lean_migration_binding_audit.tsv) | The live table records the source named in the DAG, its current path, the receipt’s path and digest, and the observed Git digest. Of 968 rows, 851 match directly, 104 match through documented relocations, and 13 have different source bytes. The migration audit records earlier comparisons. |
| [`normal_form_sources.tsv`](../../dag/taxonomy/normal_form_sources.tsv) | Binds normal-form retirement obligations to source YAML and archived JSON SHA-256 hashes under `normal_forms/`. |
| [`atlas_relocations.tsv`](../../dag/taxonomy/atlas_relocations.tsv) | Audits the `33` Atlas summaries relocated into `dag/derivations/.../atlas_summaries/` with identical Git blobs. |
| [`inventory_comparison.json`](../../dag/taxonomy/inventory_comparison.json) & [`inventory_path_differences.tsv`](../../dag/taxonomy/inventory_path_differences.tsv) | Path reconciliation against historical directory inventories (`compare_inventory.py`). |

---

## 5. How Taxonomy Flows Into `dag/v2/`, PostgreSQL & Queries

1. **Migration (`migrate_v1_to_v2.py`):** Embeds each claim's `subjects[]`, `claim_role`, and `taxonomy_review` (including `reviewed_statement_sha256` and `slug`) directly into every `DagNodeV2` JSON file under `dag/v2/nodes/`.
2. **Rust gate (`dag_v2_gate`):** Check #9 (`TAXONOMY_REVIEW_CURRENT`) validates every `SubjectRef` against `subject_systems.json` + `vocabulary_extensions/*.json` patterns and verifies `reviewed_statement_sha256 == node.statement_sha256` whenever a statement review is present.
3. **PostgreSQL ingestion (`PostgresGitDagSync`):**
   - Populates `omega_memory.subject_systems` from `dag/taxonomy/subject_systems.json` (failing closed if existing metadata differs without explicit versioning).
   - Populates `omega_memory.claim_versions` (`primary_subject_key`, `primary_subject_code`, `claim_role`, `descriptive_slug`, `subject_taxonomy` JSONB) and updates the stored weighted `fts_doc` `TSVECTOR` (giving weight `A` to `claim_id`, `code`, `primary_subject_code`, `descriptive_slug`, and `title`).
   - Populates `omega_memory.claim_subjects` with every `primary` and `secondary` subject row, indexed by `(subject_key, claim_version)` and `(subject_code, claim_version)`.
4. **Subject-scoped retrieval (`omega_memory.py`):**
   - `get-result <descriptive_slug>` resolves a claim directly by its taxonomy slug.
   - `search <query> --subject <filter>` and `work-queue --subject <filter>` call `omega_memory.hybrid_search_claims_filtered(...)` (or the `eligible_claims` CTE in `PostgresResearchMemoryStore`), which filters by `descriptive_slug`, `primary_subject_key/code`, `claim_subjects` key/system/code/label substring, or hierarchical code prefixes (`MSC2020`, `ACM_CCS`, `MeSH`) **inside** both `fts` and `vec` CTEs before `LIMIT` so higher-ranked results in unrelated fields never crowd out matches in the requested subject.

## 6. Trace a claim to its Lean and Rust sources

Run the crosswalk from the repository root with Git, Python 3.11 or later, and PyYAML. Python 3.12 is commonly used here. The selected commit supplies the crosswalk data, including in a sparse checkout. A TFQM record also cites a historical Git revision for its original ledger. The trace checks that ledger when the object is locally available.

```sh
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --summary
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --atlas-claim TFQ-0324
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --tfqm-record TFQ-1014
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --dag-id TFQ-0323 --dag-id TFQ-0324
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --source code/rust/math/mub/cube_fibers.rs
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --pair MUB-11
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --pair TFQ-0324 --postgres
python operations/dag/taxonomy/source_crosswalk.py --revision HEAD --summary --postgres
```

`--tfqm-record` selects an imported derivation record. It reports both anchored ledger rows, their recorded and physical line numbers, the cited derivation document, and the source graph's linked nodes. The TFQM record and the master Atlas claim named `TFQ-0324` have separate registrations. `--postgres` reports `no_native_nodes` for this imported selection. [TFQM landing](../../dag/derivations/integration/tfqm/atlas_landing/README.md)

At `e1cb1b12`, all 1,078 records have an integrated document. In the original ledger, 834 document citations pin a repository revision. Another 244 use historical relative targets whose paths differ from the displayed source path. Those links remain marked `unverified_relative_target`. Of 1,407 linked-node references across the records, 1,145 resolve to structured imported nodes and 262 retain their historical identifier without an imported node row.

For the 128 integrated links to the pinned Omega revision `52412a99`, `cited_edition_status` compares the cited Git blob with the current document. At `e1cb1b12`, 27 documents retained the cited bytes and 101 had changed. All 128 current paths were present.

For imported TFQM records, `source_homes` lists the Lean sources whose ownership rows explicitly name the record or one of its linked TFQM node IDs. Each row checks the registered current path, Git blob and source digest and reports its governance binding. For `TFQ-1014`, this finds the rational-plane proof at `fm/lean/sciences/physics/quantum/GleasonRationalPlane.lean` and identifies the two TFQM contract files and separate mathematics module by their recorded roles. The upstream source spellings remain visible in `source_locators`. [Lean source register](../../fm/lean/SourceTaxonomy.tsv)

| Question | Evidence to inspect |
| --- | --- |
| Which paper claim is registered? | `atlas_links` retains the master ledger, its own map revision, and the recorded primary, claim-specific or contextual relation. A reviewed experiment claim carries its own ledger path and ID. |
| What does the DAG claim, and on which terms? | Each node returns its statement, statement digest, `holds_on`, reviewed subjects and typed artifacts. The `document_reference` rows locate its derivation and other cited documents. |
| Where do the source bytes live? | Each typed locator carries the recorded spelling, resolved physical location and available digest evidence. A Rust check may pin its execution receipt. The summary counts primary Lean proofs and Rust implementations by their explicit roles on each node. |
| Which governance record covers those bytes? | `current` and `relocated` require matching active contract and score payloads. The report lists candidate envelopes for ambiguous, invalid or stale bindings. A missing binding gives the next governance review a concrete source. |
| Do the programs agree on the stated terms? | A reviewed pair names declarations, source digests, evidence, terms and a counterexample or control. Inspect its scope and run the cited checks before extending its result. [Pair records](../../operations/dag/taxonomy/reviewed_language_pairs.json) |
| Is the native data published? | `--postgres` compares the commit with its sealed local PostgreSQL edition, including native statements, subject assignments, review and artifact locators. A missing edition, difference or selection with no native nodes returns a nonzero status. [Database guide](../../apps/codex_search/atlas/README.md) |

At `989e849756e9dfb976a74e56076a57766b768463`, 422 of 4,802 native nodes recorded both a primary Lean proof and a Rust implementation. Of these, 397 had a matching DAG source digest and a binding to governance for at least one file on each side. A further 562 had a primary Lean proof and a Rust check with no registered Rust implementation.

For `TFQ-0324`, the reviewed Lean result concerns Boolean validity and a supplied section. Rust evaluates the corresponding finite tables. The mixed-fiber control detects a section that fails to recover validity on the opposite input. For the experiment-ledger claim `MUB-11`, the cited Lean/Rust replay checks both exact moments on all 462 six-entry histograms. Its native DAG registration and governance remain open. A completed L4D assessment additionally requires evidence for each of the five scoring gates. [Scoring rubric](../../experiments/pfp/SCORING.md)
