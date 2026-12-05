# Claim index

AuthorityEffect: None.

Generated from the checkout's `experiments/pfp` ledger. PFP match verdicts are correspondence inside that deposit. They are not Omega DAG statuses.

- Proposal pin: `f457e3accaafc44495c1251b64d11ae4df61f668`
- Measured commit: `cf1bc8a514b19d8990b9778859948a4ba736cb50`
- Checkout byte-identical to the pin: false
- Pin is an ancestor of HEAD: false
- `experiments/pfp` diff against the pin: 165 files changed, 1864 insertions(+), 1864 deletions(-)
- Pinned ledger files compared with the pin: IMPORT.md=match, atlas_claim_ledger.json=match, atlas_claim_matches.json=match, atlas_manuscript_claims.json=match, README.md=match

## Counts

| Item | Proposal | Measured |
| --- | ---: | ---: |
| Manuscripts in the ledger | 38 | 38 |
| Ledger rows (archive + dag) | 1558 | 1558 |
| Manuscript claims | 607 | 607 |
| Matched | 250 | 250 |
| Partial | 99 | 99 |
| Gap | 258 | 258 |
| Research workflows | 56 | 56 |
| Maintenance | WF50 | wf50_repo_hygiene |

Numbered manuscript directories on disk: 38. Hand-extracted manuscript papers: 6. Those six papers are already inside the archive claims; they are not extra ledger rows.

Gaps: 0.
No numeric gap against the proposal counts above. WF50 is indexed separately and is not one of the 56 research workflows.

## Regenerate

From the Omega Codex root:

```sh
python -B atlas/archive/008_proposal_fidelity_protocol/index/build_index.py
```

The JSON index keeps each original atlas id, statement, section, status text, evidence text, limit text, other text, source path, line, and sha256 when the ledger has them. A manuscript row keeps the cited line as `source_passage` only when that path stays inside the deposit and the file bytes match the cited sha256. Match notes and `partial_evidence` stay on the dependency object. Dag rows with no manuscript source keep `source: null`.
