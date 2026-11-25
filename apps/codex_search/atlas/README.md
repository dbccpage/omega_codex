# Derivation packets

Start a derivation slice from an indexed Git snapshot. The exporter reads committed bytes. The SQLite database holds multiple snapshots, so the same index can also show what changed between two commits. Run these commands at the repository root.

```sh
python apps/codex_search/atlas/export_vertex_ai_markdown.py --revision HEAD
python apps/codex_search/atlas/omega_memory.py build-db --export-dir apps/codex_search
python apps/codex_search/atlas/omega_memory.py build-packet "OWE-51 DER-52" --token-budget 3000
```

Use the packet as the initial research prompt. Read its terms, evidence state, scope exclusions, and missing-evidence warnings together. The default is 3,000 **estimated** tokens. Use 2,500–4,000 for a slice. The packet measures its serialized output using the larger of two estimates based on whitespace words and UTF-8 bytes. When space is tight, an exact match keeps its claim, supplier statements, and typed links in a compact form. `omitted_count` records every budget omission and the output names omissions that fit. Narrow the question to one claim when necessary. Use `get-result ID` for the complete stored record.

To read a source, use the packet’s snapshot revision, repository path, and both endpoints of its line span. Use the values from the selected passage or card. A canonical card or asserted prose section is preferred. A `dag_statement` span points directly to the claim’s statement in the committed DAG. A `registered_mention` identifies a source line that names the claim.

```sh
python apps/codex_search/atlas/omega_memory.py fetch-source PATH --revision COMMIT --start-line FIRST --end-line LAST
```

## Choose a slice

```sh
python apps/codex_search/atlas/omega_memory.py work-queue --limit 0
python apps/codex_search/atlas/omega_memory.py work-queue --queue Q4 --subject 68Q45 --limit 10
python apps/codex_search/atlas/omega_memory.py search "quotient" --subject 68Q45 --limit 8
python apps/codex_search/atlas/omega_memory.py get-dependencies DER-52 --depth 2 --term-cluster
```

Result cards and bounded packets include the reviewed subject classifications from [dag/taxonomy/dag_subjects.tsv](../../../dag/taxonomy/dag_subjects.tsv) (`MSC2020`, `PhySH`, `PhilPapers` codes, claim role, and descriptive slug). Pass `--subject` with a controlled code (such as `68Q45` or `03B`), vocabulary key (`quantum-channels`), or subject label to scope `search` or `work-queue`, or look up a claim by its descriptive slug with `get-result`.

The work queues are disjoint. The first matching row below determines the assignment. Counts cover the entire snapshot. The limit bounds the displayed IDs in each queue.

| Queue | When a card enters | Work |
| --- | --- | --- |
| Q4 | Its effective status is open or priced open | Start the research prompt from the obligation packet and its recorded counterexamples. |
| Q1 | A registered Rust path is missing or an existing Lean source lacks a receipt | Correct the path or run its scoped receipt procedure locally. |
| Q2 | Its gated execution was recorded under Python | Port the original assertions to the registered Rust suite and record its actual run. |
| Q3 | A derived result lacks verified Lean evidence or a current Rust receipt | Use its packet to select the specific proof or executable check. |

The dependency command follows incoming DAG links and discharge links to the selected depth. A term cluster contains the target and up to nine related claims. It prefers the largest overlap with the target terms, then the group with the most members. Each member holds on every reported shared term. Repeat `--term TERM` to choose the overlap yourself. The output gives the size of the cone and the number of matching claims before truncation.

## Edit one active claim

When touching an active derivation dossier, give each edited claim a single heading such as `# DER-52: Local compatibility`. Follow it with five populated, bold fields in this order.

1. **Statement**
2. **Holds On (Terms)**
3. **Discharges / Extends**
4. **Counterexamples / Excluded Scope**
5. **Lean / Rust / Receipt Pointers**

Record a failed approach where it belongs. Write one sentence beginning with `countermodel:` to describe the example and one beginning with `obstructs:` to state precisely which inference it defeats. The exporter attaches the text, Git blob digest, and exact source line to the claim. Preserve any distinction between a finite computation and a theorem. Historical editions and generated ledgers retain their source wording. The worked example is the [active DER-52 section](../../../dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md).

After committing the slice, repeat the export and database build above. Check the edited heading and compare the indexed revisions.

```sh
python apps/codex_search/atlas/omega_memory.py check-card DER-52 dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md
python apps/codex_search/atlas/omega_memory.py embedding-delta --from-snapshot PREVIOUS_COMMIT --snapshot CURRENT_COMMIT --limit 25
```

The delta groups active section and chunk texts by `embedding_text_sha256`. It reports the counts of new, reused, and retired text hashes, with one indexed record ID per displayed new hash. Increase the limit to the reported new count to enumerate every changed text. Line numbers, section ordinals, and Git revisions stay in the source records. An insertion above an unchanged section updates its citation while preserving its embedding text. To compare with an index made by the older location-based exporter, export both revisions with the current format first. Existing vectors can be reused wherever their original text hash still matches. All six steps run locally.

## Hosted PostgreSQL preflight and Gemini workflow

Before enabling or updating hosted PostgreSQL / Supabase sync (`supabase_research_memory_schema.sql`), verify upgrading a populated pre-taxonomy database and re-applying the schema a second time (plus negative-control schema mutations):

```sh
uv run --offline --python 3.12 --with pgserver --with "psycopg[binary]" python apps/codex_search/atlas/verify_postgres_schema_migration.py --ephemeral
```

For the multi-store Gemini workflow across PostgreSQL, FTS, vector stores, `atlas/archive/`, indexed Lean/Rust sources, and Anomalon's Omega Engine, see [GEMINI_RESEARCH_MEMORY_WORKFLOW.md](../GEMINI_RESEARCH_MEMORY_WORKFLOW.md).
