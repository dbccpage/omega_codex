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
