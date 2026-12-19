# Crosswalk reconciliation — Repair A, PR #1531 exact head `a209d5c4`

AuthorityEffect: None. GenesisEffect: None. Staged only; **not pushed**, no
merge, no deletions. Every change in this repair is a downgrade or a fence;
no status was upgraded anywhere.

Scripted audit: `check_crosswalk_reconciliation.py` in this directory
(fail-closed; negative controls in §6). The authoritative definition of
`PROMOTED` is `PROMOTION_POLICY.md` in this directory (**PROMOTED = 26
rows**, neither 0 nor 28); the checker parses its machine-readable
identity block rather than hard-coding the count. Input TSV:
`fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`, 1175 rows,
14 columns. Relation/verification are separate fields throughout; a
correspondence claim is never promoted by the shape of its row.

## 1. The 151-row excess: 1175 = 217 + 807 + 151, disjoint and exhaustive

The PR body headline "217 paper claims + 807 Discovery decls, crosswalk
1175 rows" sums to 1024 and does not account for 151 rows. The rows
partition exactly, by `source_path` / `original_status`:

| Category | Rows | Definition |
|---|---:|---|
| Atlas paper claims | 217 | `source_path` under `atlas/papers/003_projection_obstruction/` (020:19 · 030:27 · 040:42 · 050:41 · 060:27 · 070:15 · 080:7 · 110:39) |
| Current Discovery declarations | 807 | `original_status = Discovery declaration at 3deaf5d7` (13 Discovery modules; DISCHARGED 301 · INVALID 226 · CONDITIONAL 164 · OPEN 65 · EXISTING_OWNER 27 · DUPLICATE 18 · COUNTERMODEL 6) |
| **Extra** | **151** | neither of the above |
| — Predecessor / module-registration | 113 | `source_paper = Discovery`: 109 `kernel-checked predecessor (2026-12-13 receipt)` rows (GaugeCountermodels 77 + MCompatibleGauge 32, current bodies unfetched after the 429 fence) + 4 `present per master prompt` module-registration rows (GaugeLedgerStatements / GaugeLedgerProofs / ProvedGaugeClaims / Undischarged, 1 each). All 113 are BLOCKED/BLOCKED. |
| — Owner / new-theorem | 38 | W3 CoveringHigherSynthesis 20 (19 PROMOTED + 1 INVALID registration) · W1 FiberDescentClassifier 4 (3 PROMOTED + 1 EXISTING_OWNER) · W4 ObserverDynamicsSeparation 3 PROMOTED · canonical owners `0.4.1.13.0–13.10` 11 EXISTING_OWNER. These are the same 38 rows tabulated in the snippets' secondary tables (060: 31, 110: 4, 050: 3). |

217 + 807 + 151 = 1175; 113 + 38 = 151. No row is double-counted and none
is unaccounted. The 151 are not additional paper claims and not additional
current-Discovery declarations: 113 are predecessor mass held BLOCKED
pending a declaration-diff against the unfetched `0.4.1.11.3/11.4` and
GaugeLedger bodies, and 38 are the owner/new-theorem rows the waves added.
Corrected headline for the PR body: "217 paper claims + 807 Discovery
decls + 113 predecessor (BLOCKED) + 38 owner/new-theorem rows = 1175-row
crosswalk".

Totals after repair (unchanged from the corrected TSV; this repair changed
no TSV status): disposition DISCHARGED 308 · CONDITIONAL 281 · INVALID 233 ·
BLOCKED 130 · OPEN 81 · EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 ·
COUNTERMODEL 13. Verified: PROVED 439 · BLOCKED 360 · CHECKED 171 ·
ASSUMED 109 · CONJECTURE 89 · REFUTED 7.

## 2. PROMOTED: 26, neither 0 nor 28; C09 included

Authoritative definition, criteria, excluded near-misses, and the
enumerated 26 identities: `PROMOTION_POLICY.md`. This section is the
recomputation record; if the two ever disagree, the policy and the TSV
rows it enumerates govern and this text is corrected.

The PR body says "PROMOTED 0 deliberate"; the inherited crosswalk said 28.
Both are wrong against the staged tree. Recomputed: **26 PROMOTED rows**,
naming 42 declarations, every one verified present by the audit script in
the staged canonical module file:

- 110 atlas claim **C09** (selected composition, all-inner, implies fiber
  law) → `Aleph.Discovery.FiberDescent.fiber_law_of_selected_comp_all_inner`
  in `0.2.3.1.8.FiberDescentClassifier` — the only PROMOTED atlas row.
- W1-01/02/03 → FiberDescentClassifier (3 rows). With C09, 4 classifier rows.
- W3-* → `0.4.1.13.11.CoveringHigherSynthesis` (19 rows).
- W4-SEP-STRUCT/DYN/CERT → `0.4.2.11.0.ObserverDynamicsSeparation`
  (3 bundled rows naming 8+5+6 = 19 declarations).

Inherited 28 overcounted by exactly 2, both already corrected in the TSV
and now also in the snippets (§4): `OWNER-13.11.CoveringHigherSynthesis`
(module-registration row, no declaration → INVALID/BLOCKED; its content is
the 19 W3 rows) and `QM-082-C1` (destination is Discovery `AbsorbResidue`,
not a canonical owner, 2×2 scaled specialization → CONDITIONAL). The 16
gauge-owner appended theorems carry no PROMOTED rows. Row-count promotions
(26) ≠ promoted declarations (42) ≠ new theorems; do not conflate.
"PROMOTED 0" is irreconcilable with three new canonical modules imported by
`Aleph.lean` (+3 imports) and should be corrected in the PR body to 26.

## 3. Unfetched destinations: 0 verified-owner claims

Definitions matter, so both counts are stated. Rows carrying an
unfetched/429/predecessor marker anywhere in canonical module, declaration
or receipt: **248** (BLOCKED 120 · CONDITIONAL 84 · DUPLICATE 20 · OPEN 8 ·
EXISTING_OWNER 6 · INVALID 4 · COUNTERMODEL 3 · PROMOTED 3) — most of those
markers are receipt fences ("re-verify at HEAD, 429 fence") on rows whose
destination is in fact local; e.g. the 3 PROMOTED W4 rows and 6
EXISTING_OWNER rows name fetched canonical modules. Rows whose
**destination itself** is marked unfetched/429/predecessor in the canonical
module or declaration fields: **19** (CONDITIONAL/ASSUMED 9 ·
BLOCKED/ASSUMED 5 · CONDITIONAL/CHECKED 2 · BLOCKED/BLOCKED 2 ·
OPEN/CONJECTURE 1). Verified-owner claims (PROMOTED / EXISTING_OWNER /
DISCHARGED) among those 19: **0**. The 2 CONDITIONAL/CHECKED rows
(030 claim 5, 040 C3) name a predecessor declaration alongside the fetched
W2 `greatest_monoid_least_gauge_class`; they are conditional, not
verified-owner, and the fence is in-row. The 113 predecessor rows are all
BLOCKED/BLOCKED. No verified relation rests on an unfetched body; the
unfetched mass stays fenced until the `0.4.1.11.3/11.4` and GaugeLedger
bodies are fetched and declaration-diffed at the exact head.

## 4. Snippet fixes staged (downgrades only, 6 files)

The TSV was already corrected; the atlas snippets were not — they still
carried the pre-correction statuses. The audit script run against the
pre-repair stage fails with 12 failures on 8 rows (negative control);
after the staged fixes it passes (255 snippet rows checked = 217 atlas +
38 owner/new, 0 failures). Downgrades propagated to table row, counts line
and unresolved-obligations list in each file:

| Snippet | Row | Was | Now (= TSV) |
|---|---|---|---|
| 030 | 5 | PROVED/EXISTING_OWNER | CHECKED/CONDITIONAL |
| 030 | 15 | PROVED/EXISTING_OWNER, exact, verified_ref unfetched | BLOCKED/BLOCKED, thematic, ref moved to candidate |
| 040 | C3 | PROVED/EXISTING_OWNER | CHECKED/CONDITIONAL |
| 050 | D3 | CHECKED/BLOCKED, specialization, verified_ref unfetched | BLOCKED/BLOCKED, thematic, ref moved to candidate |
| 050 | QM-082-C1 | CHECKED/PROMOTED | CHECKED/CONDITIONAL |
| 060 | OWNER-13.11 | PROVED/PROMOTED | BLOCKED/INVALID, registration fence |
| 070 | PO034-C7 | PROVED/INVALID, specialization | BLOCKED/INVALID, thematic, ref moved to candidate |
| 110 | C25 | CHECKED/BLOCKED | BLOCKED/BLOCKED |

Also corrected in snippets: the systematic `0.4.1.13.13.X` → `0.4.1.13.X`
path typo in all 12 OWNER rows (060); W1-04's declaration home
WitnessExtraction → FiberDescentClassifier (110); head pin
`81b193e2` → `a209d5c4` in the 6 touched snippets and in 43 TSV rows
(44 occurrences; pin update only, no TSV status changed — the BLOCKED /
unverified fences those rows carry remain true at `a209d5c4`).

Repair 2 additionally stages the 020 and 080 snippets (absent from the
Repair A stage copy; brought in byte-identical to the
`po_aleph_complete/stage` copies, then header-only edits): all eight
snippet headers now cite audited head `a209d5c4` and base main
`3deaf5d7118b78a2363fbbbf427c6af3741238d1`, carry the authoritative
PROMOTED=26 policy line with the snippet's own promoted-row count
(020: 0 · 030: 0 · 040: 0 · 050: 3 · 060: 19 · 070: 0 · 080: 0 · 110: 4;
sum 26), and contain no stale `81b193e2` pin. No snippet table row was
changed by Repair 2.

Still not in this stage, stale on the PR and owed by whoever owns the
census surface: `FINAL_CENSUS_C.md` still reports PROMOTED 28, PROVED 444,
EXISTING_OWNER 65, CONDITIONAL 278, INVALID 232, BLOCKED 129/355 and head
`81b193e2`; `CROSSWALK_AUDIT_COMPLETE.md` / `ABSORPTION_AUDIT.md` carry the
`81b193e2` pin. Per `PROMOTION_POLICY.md` those texts are superseded on
PROMOTED and are to be corrected to §1–2 above, not cited against them.

## 5. Remaining obligations

1. Fetch `0.4.1.11.3/11.4` + GaugeLedgerStatements/Proofs/ProvedGaugeClaims
   bodies at exact head; declaration-diff the 113 predecessor rows and the
   19 destination-unfetched rows before any status change.
2. Confirm owners for the candidate/TBD mass and name destination
   declarations before any transfer/retirement; 301 DISCHARGED fragments
   still live in Discovery (transfer pending, deletion is Jeremy's call).
3. Correct the PR body headline (§1) and "PROMOTED 0" → 26 (§2, policy in
   `PROMOTION_POLICY.md`); a replacement draft is staged for the parent as
   `PR_DESCRIPTION_REPAIR2.md` (not a repo file).
4. Aggregate build + `pr-fast` repair: see `BUILD_RECEIPT_REPAIR.md`.

## 6. Repair 2: checker uniqueness (duplicate/missing identities)

The Repair A checker keyed snippet expectations in a dict (a duplicate
key silently overwrote) and accepted a bare snippet row count of 255.
That combination is unsound: duplicating snippet row 110 `C01` over
`C02` preserves the count, and the old checker exits 0 on that fixture
(verified). The Repair 2 checker therefore performs, in addition to all
Repair A checks:

- explicit duplicate-key detection on TSV identities
  `(source_path, claim_id)` over all 1175 rows (duplicates named with
  counts, never overwritten);
- set equality, both directions, between the policy block's 26 promoted
  identities and the TSV's `PROMOTED` identities, with duplicate
  detection on each side separately;
- set equality, both directions, between the 255 expected snippet claim
  identities (217 atlas `(family, claim_id)` + 38 owner `claim_id`,
  derived from the TSV) and the observed snippet table identities;
- snippet-family set equality (exactly 020/030/040/050/060/070/080/110)
  and per-header pin/policy/count checks (§4).

Negative controls (each a mutated copy of the staged tree; all exit 1
with the offending identity named): duplicate-plus-missing snippet row
with count preserved; missing snippet row; duplicate TSV row appended;
duplicate TSV row replacing another row (count preserved); policy
identity removed; extra `PROMOTED` row in the TSV; stale `81b193e2`
header pin; wrong per-snippet PROMOTED header count; missing 080
snippet file. Positive control on the staged tree: exit 0, 255/255
snippet identities, 26/26 promoted identities, 42 promoted declarations
named and present, 0 verified-owner claims on unfetched destinations.

Hashes for the files this slice changed are regenerated in
`HASH_RECEIPT_REPAIR2.md`. That receipt hashes staged file bytes only;
it is not a build or axiom receipt, and hashes of Lean modules must be
regenerated after any parallel Lean slice is integrated.
