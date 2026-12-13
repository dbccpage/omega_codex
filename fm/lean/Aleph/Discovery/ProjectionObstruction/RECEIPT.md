# Verification receipt — piece 1 (003 → Discovery)

AuthorityEffect: None. Base `cf80c893245e0de65906f4d519d406d766444569`
(verified as main HEAD via `list_commits` before fetch).

## Sources and fences

- `fm/lean/Aleph/Discovery/` at base: exactly 3 files, fetched
  byte-exact (ObservationalAdequacy 25,463 B; PartitionAppendObstruction
  4,718 B; TransformationDescent 11,262 B).
- `atlas/papers/003_projection_obstruction/` at base: README + 13 paper
  dirs 010–130 (listing verified). Fetched byte-exact before the rate
  limit: 010 README (34,509 B), 010 `PO_MUSE004/` (17 files),
  TEST_INFRA/TEST_READY, audit DAG, part of 010 `code/`.
- **GitHub MCP HTTP 429** during the 010 `code/` walk. Per rate-limit
  discipline this was a hard stop: no further GitHub requests in this
  task, including branch creation/push. Papers 020–130 were **not
  fetched**; their ledger rows are headline-level from prior local
  sources (2026-12-11 README headlines, 010 manuscript Appendix A.1,
  parent-README fragments) and labelled supplied/unfetched.
- 010 statement-level ledger from local manuscript v6.9.26
  (`po_muse004/survey/po_manuscript.md`, fetched 2026-12-11 at an older
  ref; supplied/historical where it may differ from base) + base README.
- Aleph owner recovery over a 39-file baseline subset fetched at base
  by concurrent MUSE-IR work (`aleph_ir/work/baseline`, read-only use).
  "Not owned" means absent from those 39 files, not from all Aleph.
- Values: ledger counts and control counts recomputed below; manuscript
  constants (e.g. `K = 24g²`, minimax `r₂`, three-patch `I = 6`) are
  supplied, not recomputed, except where a control says otherwise.

## Lean (kernel-checked)

Toolchain: Lean 4.35.0 (`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`),
per Jeremy's "upgrade it to 4.35.0". Repo toolchain pin not verified in
this piece (fetch stopped); if the repo pins 4.33.0 this is
toolchain-upgraded evidence, labelled as such. Nothing installed.

Dependency chain compiled file-by-file (`lean -o`, `LEAN_PATH` to the
olean dir): Mark → Relation → Reports → Obstruction →
InstitutionRecovery, FiniteDistinction → TransformationDescent →
ObservationalAdequacy → FiberDescent. Existing files compile with
deprecation warnings only (`if_pos`/`if_neg`); their `#print axioms`
show propext / Quot.sound only.

New file `../FiberDescent.lean`: 29 theorems, no sorry/admit/axiom
declarations, imports exactly `Aleph.Discovery.ObservationalAdequacy`.
`#print axioms` audit in-file: every audited theorem depends only on
`propext`, `Classical.choice`, `Quot.sound` (standard Lean axioms), and
11 are axiom-free. Classical choice is used in the Factors bridge,
checker-clean-to-decoder, and pigeonhole (by-contradiction); disclosed,
not hidden.

Not run: `lake build`, import-boundary/Mathlib-independence checker
(new file's import list is stated above and contains no Mathlib/Std;
transitive closure beyond the compiled chain not machine-checked),
repo CI.

## Python controls (exact int/Fraction, no floats)

`controls_fiber.py`, Python 3.12.3: **6,277 controls, all passed** —
finite exhaustive 6,261 (all reports/demands on carriers ≤3 for the
bridge/no-obstruction/joint-repair; all report pairs/triples on a
3-carrier for joint least-distinguishing, coarsening, monotonicity;
all reports `Fin (n+1) → Fin n`, n≤4, for pigeonhole), executable
witness 15 (positive-detection stop-bit firing before clean cases,
empty-demand boundary, sharpness, rational cycle `Φ = |mean|`
construction with attaining α), arithmetic sanity 1 (supplied
three-patch `I = 6`, labelled not-recomputed). Kernel-checked class is
the Lean file, counted separately.

## Ledger

`CLAIM_LEDGER.tsv`: 100 rows (010: 47 statement-level; 020–130: 53
headline-level + 1 unattributed). By type: finite-core 42,
analytic-Term-priced 47, external 4, open 7. Verification status is a
separate column; 010 rows are manuscript-claim except Thm 7.9
(kernel-checked-in-MUSE004, partial) and Thm 5.7 (supplied/external);
020–130 rows are supplied/unfetched.

## Open obligations

1. Push/PR (blocked by 429 in this task; staged tree + exact paths in
   the delivery report; branch name proposed `arlo/discovery-po-piece1`).
2. Fetch queue for 020–130 statement-level ledger (see PLACEMENT.md).
3. Repo toolchain pin + `lake build` + import-boundary check.
4. Owner check beyond the 39-file baseline before promoting any
   Discovery-local name to a canonical Aleph owner.

## Piece 2 receipt (2026-12-13)

AuthorityEffect: None. Base still `cf80c893`; PR #1274 head at piece-1
commit `1036c166` (piece 2 not pushed — see below).

### Fetch-repair: partial, 429 hard stop

Throttled sequential fetch in queue order (parent README, 110, 130,
060, 020, 070, 050, 100, 120, 030, 040, then 080). GitHub MCP HTTP
429 while listing `080_certified_adaptive_quantum_dynamics`. Per
rate-limit discipline: hard stop, no retries, **no push** in this
task. Obtained: top-level listings (names/sizes) for the ten
directories before 080; parent README fetch returned a download
confirmation only, no text. No manuscript/README/claim-ledger body
fetched. Ledger rows for 020–130 remain headline-level with listing
provenance appended; B100-01 corrected (100 is a Python suite, not a
paper); new reconstruction rows B110-04/B130-03 added. Ledger now
102 rows: 010 47 statement-level; 020–130 54 headline-level +
1 unattributed; by type finite-core 44, analytic-Term-priced 47,
external 4, open 7.

### Lean (kernel-checked)

`../FiberWidth.lean`: 25 theorems, imports exactly
`Aleph.Discovery.FiberDescent`, no Mathlib/Std, no sorry/admit/axiom
declarations. Compiled with Lean 4.35.0
(`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`,
`LEAN_PATH` to piece-1 olean chain + FiberDescent olean), exit 0.
`#print axioms`: only propext / Classical.choice / Quot.sound;
4 audited theorems axiom-free (`collisionPairs_stop_bit`,
`collisionPairs_identity`, `kernel_eq_of_refines_antisymm`, and
`jointFamily_empty_kernel` unaudited in-file). One linter warning
(unused binder name in a statement) — cosmetic, disclosed.
Not run: `lake build`, import-boundary checker, repo CI (same fences
as piece 1). Repo toolchain pin still unverified.

Boundary found by degenerate search: constant-report width naive
form `m ≤ k` is **false** at `m = 0, k > 0` (no decoder
`Unit × Fin k → Fin 0`); proved form is `m ≤ k ∧ (m = 0 → k = 0)`,
with the empty case also witnessed in controls.

### Python controls (exact, no floats)

`controls_width.py`, Python 3.12.3: **59,434 controls, all passed** —
finite exhaustive 59,425 (side-repair kernel criterion vs brute-force
decoder existence on 3-carriers; collision counting zero/bound;
fiber-width necessity over 4-carriers; constant-width iff incl.
empty boundary for m,k ≤ 4), executable witness 8 (positive
detection count = 2 before negative/empty cases, local one-bit
separation, global one-bit refusal over all 8 sides, empty-decoder
boundary both ways, width-is-max-not-mean exact Fraction check),
arithmetic sanity 1 (supplied three-patch `I = 6`, not recomputed).
Piece-1 `controls_fiber.py` re-run: 6,277 passed.

### Open obligations

1. Push piece 2 to PR #1274 branch `arlo/discovery-po-piece1`
   (blocked by 429 in this task; staged tree + manifest ready).
2. Fetch-repair bodies for 020–130 statement-level ledger (queue in
   NOTES_020_130.md), incl. first listing of 080/090.
3. Repo toolchain pin + `lake build` + import-boundary check.
4. Owner check beyond 39-file baseline before promotion.
