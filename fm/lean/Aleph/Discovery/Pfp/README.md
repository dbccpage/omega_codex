# Discovery/Pfp — Proposal Fidelity Protocol expansion, pieces 1–4

AuthorityEffect: None. Base: `main` at
`cf80c893245e0de65906f4d519d406d766444569`. Additive only under
`fm/lean/Aleph/Discovery/Pfp/`; manuscripts untouched; no merge.

Piece 1 was the full map plus the foundational finite-core slice.
Piece 2 is fetch-repair (all previously unfetched paper/monograph
bodies fetched sequentially, ledger upgraded and corrected) plus
the 014 re-entry/scope/fuel finite core.  Piece 3 is the 016
future-faithful compression finite core and settles the ledger's
GENERALIZATION row against Discovery adequacy.  Piece 4 is the
015 + non004 local-to-global gluing finite core (assignment
gluing, disagreement checker, scalar descent curvature, Bell
marginal obstruction).

| File | Contents |
|---|---|
| `CLAIM_LEDGER.tsv` | 670 statement-level rows across all of `atlas/papers/008_proposal_fidelity_protocol/` (pfp 000–021 + publication/tools, operads, non_pfp 001–016). Relationship and verification status are separate fields. Piece 2: 573 depth upgrades, 26 rows added, 20 stub-ledger rows reclassified, 4 named corrections; piece 1.1: canonical claim IDs + validator, PFP-SHAPE-01A split into 6 atomic rows, formalization record fields. |
| `ProposalFidelityCore.lean` | Piece-1 kernel-checked finite core (Lean 4.35.0, core-only): terminal-sort separation, partial-step pipeline preservation + violation scan, receipt scope, host-acceptance soundness, authorization countermodels. 20 theorems (piece 1.1: violatesOn_iff, clean-scan coverage, ScopedChecker, authorization projection). |
| `ReentryScopeFuel.lean` | Piece-2 kernel-checked finite core (014): backward/forward composition, recovery law, shared-fuel bound, soundness≠coverage, antibody transfer, certificate binding (stale parent / changed task / fuel reset refused). 27 theorems; imports `ProposalFidelityCore`. |
| `controls/test_proposal_fidelity_core.py` | Exact Python controls, piece 1: 1,717 checks by class (exhaustive 1,486 / oracle 216 / witness 11 / boundary 4). |
| `controls/test_reentry_scope_fuel.py` | Exact Python controls, piece 2: 182,845 checks by class (exhaustive 182,832 / witness 13; `Fraction` charges, no floats). |
| `FutureFaithfulCompression.lean` | Piece-3 kernel-checked finite core (016): exact-quotient fibre conditions (necessity; sufficiency from supplied section), word legality/cost and resolution-cost preservation, future profile = coarsest faithful compression, signature splitting (stabilization conditional), horizon/class countermodels, adequacy bridge. 44 theorems; imports `ProposalFidelityCore`. |
| `controls/test_future_faithful_compression.py` | Exact Python controls, piece 3: 11,598,514 checks by class (exhaustive 10,812,040 / oracle 786,434 / witness 30 / boundary 10; `Fraction` costs, no floats). |
| `Gluing.lean` | Piece-4 kernel-checked finite core (015+non004): pairwise-agreement gluing iff, uniqueness on covered variables, uncovered/empty-domain boundaries, three-cycle local-green/global-red, disagreement checker, refinement monotonicity, report-level gauge gluing, scalar curvature/flatness/diamond completion, `d1 d0 = K`, `δ2 K = 0`, payload packet, Bell marginal obstruction. 53 theorems; standalone (no Pfp imports). |
| `controls/test_gluing.py` | Exact Python controls, piece 4: 1,073,126 checks by class (exhaustive 1,066,604 / oracle 6,501 / witness 12 / boundary 9; integers/`Fraction`, no floats). |
| `controls/validate_claim_ledger.py` | Ledger schema validator + self-test (duplicate-ID / missing-locator / old-schema fixtures must fail). |
| `OWNER_RECOVERY.md` | Canonical owners recovered before building; piece-2 statement-level diffs vs name-only owners. |
| `PLACEMENT.md` | Where each claim group fits into Aleph, priced Terms, non-establishments, ordered queue. |
| `RECEIPT.md` | Commands, versions, what passed, what was not run, fences, open obligations. |

Queue next: detectors/custody (003/004/non011), authority
series (non010–016), finite obstruction (pfp001/002 +
non001–003/009), diagnostics (non006–008), operadic interface
(018, licence first), channels/frontier/workflow residue.
See `PLACEMENT.md`.
