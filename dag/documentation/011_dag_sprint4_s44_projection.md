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

## 6. Corrective pass (per the L4 review of PR #2058)

All four adversarial findings were sustained against the code and repaired without redesign; eight controls (T17–T24) were added, for **24/24 PASS**:

- **P0-1, route certification failed open.** Certification is now an allowlist: a route is CERTIFIED only when every traversed edge carries positive attestation (`ATTESTED`/`APPROVED`). Missing, malformed, unknown and `LEGACY_UNATTESTED` statuses all block it (T17, T18). Estate fact recorded for scale: all 11,235 existing edges are `LEGACY_UNATTESTED`, so no route in the estate can currently certify — the pilot's UNATTESTED results are unchanged, now by construction rather than by enumeration.
- **P0-2, mechanized authority was self-declared.** `LEAN_CORE` now requires a `lean_decl` artifact whose file exists, whose recorded digest matches the file's actual digest, which names theorems, and whose verification receipt exists (T19: fabricated artifact confers nothing; T20: the paper designated an unpinned `lean_decl` confers nothing). The pilot's authority remains NONE everywhere.
- **P1-3, correspondence was hardcoded literals plus an existence check.** It is now bound to a structured record (`sprint4_correspondence_record.json`): each entry pins the claim's span hash, the node's statement hash and revision, the reviewed scope and outcome, and the review document's digest. Any drift lapses the pair to UNREVIEWED (T21: post-review statement revision; T22: emptied review document). A changed statement invalidates the previous correspondence until re-review — mechanically, not by convention.
- **P1-4, the four-input determinism claim was incomplete.** The projection now carries a full input manifest: paper, generator, **parser**, both ledgers, the correspondence record, and a DAG pin computed over the **complete traversed closure** (bound nodes, route ancestors, traversed edges, and those nodes' artifact files). Deleting or editing any of them changes the output or the pins (T22, T24). T16's replay property is unchanged.
- **P1-5, missing inputs were silent.** A missing ledger now raises `FileNotFoundError` and the generator exits nonzero (T23).
- **Census note:** the reviewer's catch is confirmed — "Requirement" was a table heading (ledger line 267), not a claim. Header rows (any row followed by a separator row) are now excluded generically, and the parity count is **112** (4 projected, 108 carried). Against the Sprint 3 census union of 111, a remainder of exactly **1** identifier is still unreconciled; it is left open for S4.7's row-level reconciliation, not papered over. NUM1 (YAML-only) is a genuine claim and is carried.
