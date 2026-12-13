# Verification receipt — Discovery/Pfp piece 1

AuthorityEffect: None. Base `main`
`cf80c893245e0de65906f4d519d406d766444569` (verified head at start;
recheck before merge — concurrent Discovery expansions are in
flight). Branch `arlo/discovery-pfp-piece1`. Additive only under
`fm/lean/Aleph/Discovery/Pfp/` (7 files). No merge, no retirement.

## What was run

- Lean: `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
  ProposalFidelityCore.lean` → exit 0. Lean 4.35.0
  (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc), core-only,
  no imports, no Mathlib, no `sorry`/`admit`/custom axioms.
  15 theorems; `#print axioms` audit: 10 axiom-free, 5 depend only
  on standard `propext` (one also `Quot.sound`); no `Classical.choice`,
  no `sorryAx`. Kernel-checked: `residual_not_auth`,
  `no_residual_extractor`, `run_preserves`, `run_nil`,
  `run_failure_terminal`, `preserving_composite_steps_may_violate`
  (direction: composite ⇏ steps), `violatesOn_sound`,
  `violatesOn_fires` (positive detection), `receipt_scope`,
  `scope_does_not_extend`, `empty_receipt_establishes_nothing`,
  `authorization_not_determined`,
  `receipt_does_not_construct_authorization`, `host_acceptance_sound`,
  `refuse_all_sound_but_useless`. Singleton/empty/degenerate cases:
  empty pipeline, empty checked set, empty scan list, empty-residual
  hypothesis named, refuse-all checker.
- Python: `python3 controls/test_proposal_fidelity_core.py`
  (Python 3.12.3) → `PASS 1185 exact checks`. Evidence classes:
  finite exhaustive (all 9 partial Bool steps, pipelines ≤3, 4
  queries; scan soundness/completeness on Bool; authorization
  decoder exhaustion) + executable construction witness (012
  demo-002 shape, flipping-step detection). No floats; no arithmetic-
  sanity-only checks counted.
- Ledger generation: parsed source claim-ledger tables at the base
  commit (618 rows) + manual headline rows for 011/publication/
  tools, 012A/B/C, 013–016 theorems, non006–008 headlines.
  Relationship/verification kept separate; values unchecked.

## Fetch record and fences

- Inventory fanned out to five parallel slices; all five hit
  GitHub HTTP 429 within ~2 minutes (parallel fetching was the
  error). Hard stop honoured; slices fenced honestly. Coordinator
  then resumed **sequentially** (≥4 s between calls) and fetched:
  all pfp claim ledgers 000–021, papers 012–017, 011 README,
  publication/tools listings, operads README+ledger, non_pfp
  READMEs 001–016, claim ledgers for 001–005/009–016 (slug paths),
  monographs 006–008, and owner bodies TransformationDescent,
  ObservationalAdequacy, PartitionAppendObstruction,
  ProposalAdmissionBridge, AuthIncompleteness, ScopedAuthorization,
  DetectorAdmissionLemmas, ReceiptAdmission, Aleph README.
- **Not fetched:** pfp paper bodies 000–011, 018–021 (ledger-level
  only); 017 paper fetched but inventoried headline-only;
  non_pfp monographs except 006–008 (ledger+README level);
  operads `paper.md` (ledger statements untruncated);
  Woland v013 bodies (listing only); `DeclarationOwners.tsv`,
  Education/Woland/AlephExternal contents. Nothing unfetched was
  reconstructed; depths are recorded per row.
- Stub ledgers: pfp 014–018 ledgers are the shared 550-byte harness
  table, not paper claim ledgers; their rows are flagged by depth
  and the papers' theorems are manual headline rows (014–016).
- Licence split (Moscow PolyForm vs standalone MIT/Apache) is
  supplied from prior work, not verified in fetched text; pfp
  package licensing (PolyForm Noncommercial code / CC BY 4.0 text)
  is statement-read from the collection README. No source reused.

## Not run / open obligations

- `lake build`, import-boundary checker, and Aleph aggregate
  integration: **not run**. Piece-1 Lean is standalone; module
  resolution under the lake target is unverified.
- No source test suites, Lean witnesses, or Rust contracts from
  008 were rerun; all source verification statuses are
  source-claimed. Operads ledger witnesses (Lean 4.33.0-pinned)
  were not rechecked under 4.35.0.
- Statement-level diffs against name-only owners owed (queue 1).
- Heterogeneous-carrier pipelines, DAG joins, seven-guard
  predicate, and task-identity binding are priced Terms, not
  formalized. Promotion/merge/retirement are Jeremy's calls.
