# 011: DAG Sprint 4 — S4.4: deterministic projection (pilot)

*Stage S4.4 of the authorized Sprint 4 sequence. Instrument: `sprint4_projection.py`; outputs: `sprint4_projection_po000.json` / `.md`; controls: `sprint4_s44_controls.py` (the L4 review's T01–T16 set). AuthorityEffect: None. The hand-maintained ledgers are untouched and unretired; the projection is compared against them, not swapped in.*

## 1. What the projection is

A deterministic function of four pinned inputs — the paper's content hash, a DAG pin (content digest of the involved node and edge files), the contract spec version (`006-v3.2/1`), and the generator's own hash — producing PO-000's claim projection from its declarations, bindings and DAG nodes. No timestamps; two runs are byte-identical (T16). `--check` regenerates in memory and fails on any drift between the committed outputs and the current inputs.

Each claim is reported on the seven dimensions the L4 review required to remain separate — binding integrity, evidence reference, evidence integrity, semantic correspondence, mathematical verification, mechanized authority, route validity. No flattened verdict is computed anywhere in the output. Two dimensions are deliberately derived from the harder-to-fake source: **mechanized authority comes from the node's artifacts only** (a `lean_decl` artifact must be present; a status string alone confers nothing — T09 doctors a node to `LEAN4_VERIFIED` and authority stays NONE), and **semantic correspondence is keyed on (claim, node) pairs** with a written review record, so a keyword binding to a different node reports UNREVIEWED even when its integrity validates (T06).

Route validity is computed over the deductive ancestor closure with three-colour cycle detection: CERTIFIED only when every edge on every route is attested; UNATTESTED when any edge is `LEGACY_UNATTESTED`; UNRESOLVED when a prerequisite node is missing (T11); CYCLIC when a dependency cycle exists (T12); NO_ROUTE for a claim whose node has no deductive ancestors (Q-DUAL — a root is not "certified", it simply has no route).

## 2. Pilot result

| Claim | Integrity | Evidence integrity | Correspondence | Verification | Authority | Route |
| --- | --- | --- | --- | --- | --- | --- |
| Q-DUAL | VALIDATED | VERIFIED | REVIEWED | WRITTEN_PROOF | NONE | NO_ROUTE |
| Q-WITNESS | VALIDATED | VERIFIED | REVIEWED | NUMERICAL_CHECK | NONE | UNATTESTED |
| Q-SAT | VALIDATED | VERIFIED | REVIEWED | NUMERICAL_CHECK | NONE | UNATTESTED |
| Q-PATH | VALIDATED | VERIFIED | REVIEWED | NUMERICAL_CHECK | NONE | UNATTESTED |

Legacy parity: 113 identifiers extracted from the two ledgers by the generator's stated rule (Markdown first-cell identifiers; YAML `claim_id` values) — 4 projected, 109 carried-unresolved, zero unaccounted. **Open reconciliation item for S4.7:** the Sprint 3 census counted a union of 111 by its own extraction rule; the two rules differ by 2 identifiers, and which rows account for the difference is a row-level question the full migration will adjudicate. Neither figure is silently preferred here.

## 3. Two findings the projection caught on its first run

1. **Stale artifact pins after the merges.** All four nodes' paper artifact pins referred to the pre-merge paper bytes. Diffing showed the merged paper differs from the S4.3 branch's final paper in exactly one line: Q-DUAL's binding on main carries `evidence=…/paper_claim_ledger.md` where the branch had `evidence=dag/documentation/010_…md`. The merged main is authoritative and the divergence is recorded here rather than normalized away; the pins in the four node records were refreshed to the merged bytes (content pins only — no statement, revision or binding changed). Evidence integrity now reports VERIFIED for all four claims.
2. **A diamond is not a cycle.** The first route implementation reported Q-PATH CYCLIC because DER-45002 is reachable by two paths; three-colour DFS corrected it (T12 keeps a genuine cycle detectable).

## 4. Controls

`sprint4_s44_controls.py` — **16/16 PASS**, each on a disposable estate mutating exactly one thing: baseline, stale revision, modified span, stale node hash, unsupported role, keyword binding (integrity passes, correspondence UNREVIEWED), missing artifact, modified artifact, doctored status (no authority promotion), unattested route, missing prerequisite, injected cycle, duplicate node ID, legacy parity (real completeness + fixture row carried), stale binding after a legitimate node revision, byte-identical replay.

## 5. What remains

S4.5 builds the bidirectional index on this machinery. S4.7 (full PO-000 migration) inherits: the 109 carried-unresolved claims, the 2-identifier extraction-rule delta, and the question of whether generated ledgers may replace the hand-maintained ones — which stays open until parity is demonstrated at full-paper scale. The bridge folder is untouched; its retirement remains unauthorized.
