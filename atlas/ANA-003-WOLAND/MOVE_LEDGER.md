# MOVE LEDGER — Woland foundation paper and the ANA-003 renumber

**AuthorityEffect:** None.
**Live main at census:** `2d5ce108b2f7385cf4cb2872023e621cb5631fb9` ("Arlo/ana669 exp010 integration (#1782)").
**Rule:** a move, not a copy. Every entry below names the old path and its blob SHA at live main; the parent deletes exactly those paths in the same PR that lands the new locations. No duplicate is left behind and no shim/redirect stub replaces a moved file.

## Entry 1 — paper_foundation.md → ANA-003-WOLAND

| | |
|---|---|
| Old path | `experiments/.0_project_anomalon_codename_woland/paper_foundation.md` |
| Blob SHA at live main | `61926d3d76466f073fa27649e98140b24a389161` (29,459 B; verified at pin `cc62e1551f26b0e7d555be3b7b325e55b7768d4e`, the merge of PR #1776; the file was not touched by the intervening renumbering wave — parent re-verifies the SHA at assembly and aborts this entry if it differs) |
| New path | `atlas/ANA-003-WOLAND/paper_foundation.md` |
| State of new content | The moved paper, updated in place for the move: new census notes, the atlas renumbering, the Woland-tree census corrections (§2.3/§2.5), the corrected Omega Engine and Symbol Game descriptions (§1/§2.3/§2.4), and the repo survey (§3). Content is a superset of the moved original; the original's provenance table is retained inside it (§6). |
| PR #1776 state | **MERGED** (closed/merged 2026-12-28T03:17:54Z, merge commit `f25f80af9c290383c4726f575e5a272fa3ffff16`). This entry is therefore a true move from live main, not a supersession of an open PR. |

## Entry 2 — the ANA-004-WOLAND → ANA-003-WOLAND renumber: NOTHING TO MOVE

Jeremy's Amendment 1 directed the paper to `atlas/ANA-004-WOLAND`; Amendment 2 renumbered Woland from 004 to 003 ("003 is Woland — renumber it from 004"), on the understanding that live main held both ANA-004-WOLAND and ANA-004-SYMBOLGAME. Census at live main `2d5ce108` finds:

- `atlas/ANA-004-WOLAND` **does not exist** on live main (verified by full atlas listing: 52 entries). There are no files to stage byte-identically and no originals to delete. The ledger for this entry is empty by fact, not by omission.
- `atlas/ANA-003-WOLAND` **already exists** on live main (tree `564225ae5e4f344efaa80d421cec863b8909cb77`), created directly in the atlas renumbering wave, holding exactly four 0-byte scaffolding files, all with the empty blob `e69de29bb2d1d6434b8b29ae775ad8c2e48c5391`:
  - `atlas/ANA-003-WOLAND/README.md` (0 B)
  - `atlas/ANA-003-WOLAND/paper.md` (0 B)
  - `atlas/ANA-003-WOLAND/paper_change_log.md` (0 B)
  - `atlas/ANA-003-WOLAND/paper_claim_ledger.md` (0 B)
- `atlas/ANA-004-SYMBOLGAME` exists and is **untouched** by this pass, per the amendment.
- The renumbering wave also already carried ANA-050-OEOS → ANA-001-OEOS, ANA-051-MOSCOW → ANA-002-MOSCOW, ANA-053-SYMBOLGAME → ANA-004-SYMBOLGAME, ANA-054-OPERADS → ANA-005-OPERADS, ANA-080-DDC → ANA-008-DDC, ANA-081-PRIME-ALGOS → ANA-009-PRIME-ALGOS, and created ANA-006-EIS and ANA-007-PCIV. None of those moves is re-executed here.

**Landing rule applied:** `paper_foundation.md` and `integration_plan.md` land *alongside* the ANA-003 scaffolding. No scaffolding file is overwritten (`paper.md` stays 0-byte scaffolding; the foundation paper is a separate file, as it was in its old location) and none is deleted by this pass.

## Entry 3 — ANA-998-WOLAND-RETINUE: censused, deliberately NOT moved

`atlas/ANA-998-WOLAND-RETINUE/` at live main (census at `cc62e155`, unchanged by the renumbering wave):

| File | Bytes | Blob SHA |
|---|---:|---|
| `README.md` | 528 | `1718fa98435d0acf4dc9a3c34ae88ba2b1c95644` |
| `paper.md` | 12,225 | `bea116e1164dfe4b44a928b4c4000b8e663cd8f1` |
| `paper_claim_ledger.md` | 6,745 | `263f2ae978d759ecc88822553ce664f3942dc3b0` |
| `paper_change_log.md` | 2,212 | `c738ca3a6bee6263eb1e6fbbe14e3c70fb3a31e9` |
| `evaluation_ledger.md` | 3,590 | `b7e00383cba53d76aad393399c8458abf2ddcea5` |
| `code/check_retinue_run.py` | 13,546 | `b4b7be588dbc986665d88ceb4f16b4d54d3d9323` |

ANA-998 is the finished W-RUN record — a different document from the foundation status paper, with its own claim ledger checked against `fm/lean/OmegaEngine/Moscow/Woland/RetinueRun.lean`. Nothing lands there in this pass, and no conflict exists: ANA-998 has no `paper_foundation.md` and no competing status document. (The PMO Runbook's destination table, written 2026-12-26, already routed "ANA-998-WOLAND-RETINUE → ANA-052-WOLAND"; ANA-052 is now ANA-003, so this move is that routing executed for the foundation paper. ANA-998's own paper stays until a separate gated pass moves it, if ever.)
