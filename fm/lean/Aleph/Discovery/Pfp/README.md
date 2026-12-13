# Discovery/Pfp — Proposal Fidelity Protocol expansion, piece 1

AuthorityEffect: None. Base: `main` at
`cf80c893245e0de65906f4d519d406d766444569`. Additive only under
`fm/lean/Aleph/Discovery/Pfp/`; manuscripts untouched; no merge.

Piece 1 is the full map plus the foundational finite-core slice, not
paper-by-paper transcription:

| File | Contents |
|---|---|
| `CLAIM_LEDGER.tsv` | 618 statement-level rows across all of `atlas/papers/008_proposal_fidelity_protocol/` (pfp 000–021 + publication/tools, operads, non_pfp 001–016). Relationship and verification status are separate fields; every source value is `unchecked`/`supplied`, none recomputed by us except the piece-1 slice. |
| `ProposalFidelityCore.lean` | Kernel-checked finite core (Lean 4.35.0, core-only, no Mathlib, no `sorry`/`admit`/custom axioms): terminal-sort separation, partial-step pipeline preservation + violation scan, receipt scope, host-acceptance soundness, authorization/scope countermodels. |
| `controls/test_proposal_fidelity_core.py` | Exact Python controls (integers/booleans only, no floats): 1,185 checks. |
| `OWNER_RECOVERY.md` | Canonical owners recovered before building; what was withdrawn as duplicate. |
| `PLACEMENT.md` | Where each claim group fits into Aleph, priced Terms, non-establishments, ordered queue for pieces 2..N. |
| `RECEIPT.md` | Commands, versions, what passed, what was not run, fences, open obligations. |

Why this slice: the inventory shows the corpus's load-bearing finite
core is PFP-Shape-01 (012 §3) + receipt scope (013 §2) + the
authority-firewall sort separation (non_pfp/010). Its static part
(012 §3A) is already owned in Aleph and was not rebuilt; the
pipeline/scope/authorization binding is the residue every later
paper (003 detectors, 004 custody, 014 re-entry, 015 gluing,
016 compression, 018 operadic composition, non_pfp authority series)
presupposes. See `PLACEMENT.md` for the queue.
