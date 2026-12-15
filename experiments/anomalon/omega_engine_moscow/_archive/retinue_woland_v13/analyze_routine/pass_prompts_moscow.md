# Pass 1–4 Prompt Pack — Moscow/Woland Corpus Condensation

Copy-paste prompts for the multi-pass pipeline over the `omega_codex_1` / `anomalon` estate.
Each pass has ONE locked prompt. Do not rephrase between batches — schema drift across
passes is the #1 failure mode of multi-pass work. Estimated corpus numbers the prompts
were sized for: 2,622 files, ~24.5M raw tokens, ~1,312 markdown docs (~3.6M tokens),
~75–90 content batches at ~30–40k tokens each.

Companion files: `pass0_corpus_extract.py` (Pass 0, no LLM), `pass0_sample_output/` (demo
run on the four high-level docs you supplied: 3,430 path citations found, 2,475 resolved
against `master_file_list.tsv`, 955 flagged).

---

## Pass 0 (no LLM): run before any model call

```bash
python pass0_corpus_extract.py \
    --root C:\Users\a343o\source\repos\omega_codex_1 \
    --manifest master_file_list.tsv \
    --outdir out_pass0 --token-budget 30000
```

This produces `corpus_extract.jsonl` (per-file signals: front-matter keys, headings,
markers, claim IDs, wf refs, components, worlds, receipts, cited paths), `batches.tsv`
(batch membership), `path_check.tsv` (every path cited in prose vs the manifest sha256
universe), and `rollup.md`. The LLM passes consume these; they do not re-derive them.
Feed `rollup.md` to the model first as ground truth for what exists.

---

## STATE — carry into every pass (paste fresh each time, never rely on chat history)

```
CORPUS: 2,622 files / 85.6 MB / ~24.5M tokens. 1,312 .md, 336 data/receipt JSON,
238 notebooks, 198 py + 146 rs + 93 lean, 77 svg. Dominant roots:
experiments/anomalon/000_oepfp (1,074 files), experiments/anomalon/architecture_review
(721), code/rust (~180), education series 000_oepfp..009_oeops.

CONVENTIONS (treat as schema, not prose):
- Front-matter: AuthorityEffect, GenesisEffect, authorized_by, Terms (holds_on / supplies_terms / Receipt).
- Closing section: "Claim Hygiene Summary" (supports / does-not-support / narrowest claim / next test needed).
- Markers: [ABSENT_ON_DISK] [HISTORICAL_PATH_MOVED] [NONE_DIRECT] [EXTERNAL_ANOMALON].
- Registries: OP-nn, WS-nn, K-nn, OBS-nn, CHAL-nn, LOSS-nn, D-wo_005-1, PFP-IG-nn, RQ-*, DX1.
- Workflows: wf01–wf57 + wf0001–wf0005; woland stage list INTAKE→PROPOSE→CHECK→CRITIQUE→INTEGRATE→MINE→SEAL.
- 7 components: operating_system, pfp, woland, operads, eis, pciv, cog_ops. Worlds A/B/C.
- Receipt contract: status sealed|incomplete|refused, input_sha256, cost_usd integer 0, authorized_by null.
- Host-verified vs unverified: host_*_receipt.json / exit_code / hv_keys=[] = UNVERIFIED.

CONFIRMED NEGATIVE CONTROLS (must survive every merge verbatim):
WF52 0/24 live runs error-free (best 88/100); WF53 zero delivery delta
(pfp_eis_pciv_regulated == direct_with_public_checks); GUEST_SHOWCASE_V1RC null
holdout delta; R2–R4 −0.001 in-prompt LGGR vs +0.268 host enforcement;
COPP-v2-COMPACT 14.30x lexical-only pass; World-B sandbox IsolationUnavailable.

DESCRIPTION LEVELS (assign every doc):
L0 = master map / architecture    L1 = component spec or review
L2 = workflow / stage / family    L3 = run evidence (receipts, ledgers, request/response)
L4 = education / reference / education-series levels 00–10

OPEN QUESTIONS SO FAR: (running list, updated each pass)
CONFIRMED PATTERNS: (>=2 batches, with evidence file lists)
CANDIDATE PATTERNS: (1 batch, unconfirmed)
```

---

## PASS 1 — per-batch extraction (temperature 0, one call per batch)

```
You are analyzing batch {Bxxx} of ~{TOTAL}. Members are listed in the attached
corpus_extract rows / raw files. Your job: classify every file and extract
claims WITH evidence. This is extraction, not summarization.

Output ONLY a JSON object matching this schema exactly. No prose outside JSON.

{
  "batch": "{Bxxx}",
  "files_seen": 0,
  "documents": [{
    "path": "repo-relative, forward slashes",
    "doc_role": "spec|review|plan|receipt|run_log|ledger|education|outline|source_map|decision|report|readme|code|other",
    "description_level": "L0|L1|L2|L3|L4",
    "components": ["operating_system","pfp","woland","operads","eis","pciv","cog_ops"],
    "world": "A|B|C|multi|none",
    "version_scope": "e.g. woland_v0000 / v001 / v1.0RC / none",
    "authority_effect": "None | other-value",
    "host_verified": true|false,
    "claims": [{"id": "OP-07 | OBS-05 | none", "text": "<=25 words",
                "status": "OPEN|CLOSED|UNRULED|VERIFIED|UNVERIFIED",
                "evidence_path": "the path cited in the doc, if any"}],
    "supersedes": ["paths this doc declares stale or replaces"],
    "superseded_by": ["paths that declare THIS doc stale, if seen in this batch"],
    "negative_controls": ["any null/negative result this doc records, verbatim short"],
    "receipt_status": "sealed|incomplete|refused|none",
    "stale_signals": ["cites path absent from manifest", "declares an older edition",
                      "uses retired terminology", "or []"],
    "one_line_purpose": "<=20 words"
  }],
  "batch_patterns": [{"pattern": "", "evidence_files": [">=2 paths"],
                      "confidence": "high|medium|low"}],
  "contradictions_within_batch": ["doc X says A, doc Y says B"],
  "open_questions": ["what this batch cannot answer"]
}

RULES:
1. Every claim must name the path it came from. No path = do not record the claim.
2. Never merge, drop, or "improve" the negative controls. Copy them verbatim.
3. Preserve marker hygiene: if a doc marks a path [ABSENT_ON_DISK] or
   [HISTORICAL_PATH_MOVED], copy the marker into stale_signals with the path.
4. Host-verified means a host_*_receipt.json / exit_code / sha-bound receipt is present.
   Unverified model prose (hv_keys=[]) stays host_verified:false.
5. A doc that says "the previous edition of this file was X" => supersedes:[X].
6. If a file is truncated or unparseable, record it in open_questions, do not guess.
```

Batch composition rule: use `batches.tsv` from Pass 0 (grouped by directory + kind).
Never mix run-logs and specs in one batch unless the directory forces it — pattern
extraction degrades when a batch is a random mix.

---

## PASS 2 — merge (one call per merge slice; feed batch JSONs + STATE)

```
Here are extraction results from batches B001..B0NN (attached as JSON).
Merge into the master map. Definitions: a pattern reported by >=2 batches is
CONFIRMED (move it into the STATE block); single-batch is CANDIDATE.

Produce exactly these five artifacts:

1. COMPONENT x LEVEL MATRIX — 7 components (operating_system, pfp, woland, operads,
   eis, pciv, cog_ops) x L0–L4. Each cell: the paths that describe that component at
   that level, plus "GAP" where no doc covers a cell. A component with no L1 doc is a
   finding, not something to paper over.

2. WORKFLOW CATALOG — one table over wf01–wf57, wf0001–wf0005, and the woland v001
   stage list. Columns: id | name | family class | layer (L1–L9) | backend
   (pfp.workflows | workflow_families | woland stages) | live_runs_recorded |
   offline_only | negative_control_attached.

3. CLAIM LEDGER ROLLUP — every claim ID seen in any batch (OP-nn, WS-nn, OBS-nn,
   CHAL-nn, LOSS-nn, D-wo_005-1, DX1, RQ-*): columns id | introduced_in | current_status
   | status_per_doc (id:status pairs) | contradiction_flag. Two docs disagreeing on an
   ID's status is a contradiction_flag row, never silently resolved.

4. DOC VERSION GRAPH — supersedes/superseded_by edges from all batches. Output the
   STALE LIST: paths that at least one other doc declares out of date. This list is the
   "scattered levels" problem made explicit.

5. CONTRADICTIONS — every contradiction_within_batch and cross-batch conflict, each
   with both evidence paths.

Rules: unchanged from Pass 1 (citation required, negative controls verbatim, no
resolution of disputes — record them). Where batches disagree about a count, print
both counts and name both batches.
```

---

## PASS 3 — adversarial verification (the pass that makes it trustworthy)

```
Stress-test the merged master map above. Three checks, in order:

CHECK A — PATH INTEGRITY. The Pass-0 script flagged {N} cited paths not present in
master_file_list.tsv. For the 25 most-repeated: classify each as
(a) genuinely absent — mark [ABSENT_ON_DISK],
(b) moved — give the current manifest path it corresponds to, mark
    [HISTORICAL_PATH_MOVED],
(c) extraction artifact (regex caught non-path text).
A misclassification here poisons everything downstream.

CHECK B — DISPROOF. For each CONFIRMED pattern and each filled matrix cell: name the
specific file(s) that would disprove it. If you cannot name what would count as
disproof, the pattern is not confirmed — demote it to CANDIDATE.

CHECK C — SAMPLE. Open {K} files never cited by any batch (pick from
corpus_extract.jsonl rows absent from all batch outputs). Do they change the matrix,
the workflow catalog, or the stale list? List every change.

Then output: revised matrix delta, revised stale list, per-pattern confidence after
disproof, and the updated STATE block (append, never rewrite history).
```

---

## PASS 4 — condensation into the corpus's own format

The regenerated L0 docs must be written in the corpus's own documentation culture, or
they will not merge with it. Template header and closing section are fixed:

```
# {Component} Dossier v1 (regenerated from corpus pass)

**AuthorityEffect:** None.
**GenesisEffect:** None.
**Observed Commits:** {pin the git rev the pass ran against — none of this holds otherwise}
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** holds_on: read-only inspection of
{manifest + corpus_extract.jsonl + batch outputs, with hashes}. supplies_terms: a
{component} dossier spanning L0–L4 with verified paths only. Prose carries zero
enforcement authority; operational boundaries hold only in compiled Rust and checked
test suites.

## 1. What exists (L0–L4 map for this component)
{matrix row for this component, every path sha-pinned to master_file_list.tsv}

## 2. Workflows and stages
{rows from the workflow catalog belonging to this component}

## 3. Claims and their current status
{claim ledger rows; contradictions stated as contradictions, not resolved}

## 4. Negative and null controls
{verbatim, one per line, with evidence path}

## 5. Stale descriptions folded up
{the supersedes edges: which scattered L1–L3 docs this dossier replaces as the
canonical description, and which remain authoritative for what}

## Claim Hygiene Summary
1. What this supports: ...
2. What this does not support: ...
3. Narrowest defensible claim: ...
4. Next test needed: ...
```

Condensation order: per-component dossiers first (7 calls), then the master map last
(feed it the 7 dossiers). The master map replaces `moscow_system_map.md` only by
explicit supersession note — never by silent overwrite.

---

## Micro-prompts (single-purpose, use as needed)

**Marker audit** — "Here are the top 50 paths from path_check.tsv marked NOT_IN_MANIFEST.
Classify each: absent / moved (give current path) / regex artifact. Output a TSV."

**Run-results triage** — "Here are N request/response pairs and receipt JSONs from
{dir}. Apply the plans/pfp_data disposition rules: KEPT (host-verified witness or
canonical seed), EXPANDED/UPDATED (lineage root or mined-failure witness), REJECTED
(NO_RESPONSE / TIMEOUT / JSON_DECODE_ERROR / unverified raw model log). Output the
disposition table with one-line reasons."

**Staleness sweep** — "Here are 30 pairs of same-named files (96 README.md, 10
00_current_source_map.md...). For each pair: which is current, which is historical,
what differs in one line. Do not merge content; only rank."

**Education-series alignment** — "The 000_oepfp..009_oeops directories each carry
Levels 00–10. For component X: list which Level files exist, which are missing, and
whether each matches the component dossier (pass 4). Flag any Level whose content
contradicts the dossier."

---

## Operating notes for ChatGPT specifically

1. **Projects + Custom GPT:** attach `master_file_list.tsv`, `rollup.md`, the four
   current L0 docs, and `path_check.tsv` as project knowledge for the merge/verify
   passes. Do bulk Pass 1 via the API loop, not pasting — 75–90 batches is beyond
   manual stamina and manual batches drift.
2. **Free-tier routing (your own woland discipline applies):** extraction passes are
   mechanical — any `:free` OpenRouter model with a locked JSON schema works; spend
   strong-tier context only on Pass 2 merges and Pass 3 verification. If the router
   cannot honor the schema, refuse and record — never fall back to the same model that
   wrote the text being graded, same rule as `tier_other_family`.
3. **Temperature 0 / seed fixed** for Passes 1 and 3. Only Pass 4 prose may run warm.
4. **State block discipline:** paste the STATE block fresh at the top of every pass.
   When a chat grows past ~150k tokens, start a new chat with STATE + last outputs —
   do not continue the degraded one.
5. **Stop conditions:** if >10% of a batch's files end in open_questions, the batch is
   too heterogeneous — re-split it by subdirectory and re-run before merging.
6. **Cost shape:** ~3.6M tokens of markdown read once in Pass 1, ~10% of that re-read
   in Pass 3 samples, ~50k tokens of JSON in Pass 2 — the pipeline is dominated by
   Pass 1, which is why it must be scripted, not pasted.
