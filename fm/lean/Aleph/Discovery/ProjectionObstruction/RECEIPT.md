# Piece 7 receipt (2026-12-13) — 030 M-compatible + 040 SO(k) gauge

## Follow-up verification after PR #1278 merge (2026-12-13)

PR #1278 merged at head `0a2ec23a` before this verification pass
landed; this follow-up is based on main `ad61f225`.  The merged
remediation already states C3/C4/C5 at object level
(`c3_not_best`, `c3_sign_witness`, `c4_sampled_estimate_not_bound`,
`c5_observable_cancellation`), bidirectional
`circulation_vs_curvature`, unique-decomposition
`splitting_control`, nonzero-leg hexagon doc, and corrected
`sharpJets_recurrence` annihilator `s(s-1)(s-2)`.  This pass adds
the quantified `identity_pairing_traceless` (PO-R1-03), the ledger
`formalization_scope` column, and the theorem-by-theorem fidelity
audit (`fidelity_audit.tsv`, 352 rows: 221 kernel-checked
statements, 38 arithmetic fixtures, 93 executable countermodels,
0 supplied-analytic-bridge theorems; ledger scope counts 76
supplied analytic bridge / 29 kernel-checked / 8 countermodel /
4 arithmetic fixture after reclassifying 9 overclaimed rows).

Verification (assembled import closure fetched from main; exact
main tree not claimed): all eight PO modules co-import and
`CertifiedHolonomy` compiles exit 0 under Lean 4.33.0 and 4.35.0;
axiom audit 352/352, identical footprints both toolchains, no
`sorryAx` (122 axiom-free, 153 propext/Quot-only, 77
Classical.choice); `lake build Aleph` exit 0 under pinned 4.33.0
(753 jobs, current `Aleph.lean` import surface incl. Pfp + Cogops
+ six PO modules); import-boundary checker exit 0 (658 Aleph
sources, 93 local dependencies, no forbidden imports).
Aggregate 4.35.0 is fenced: it fails outside Discovery at
`Aleph/0.3.1.0.0.MemoryRecall.lean` (`recall` token), unrelated to
these modules, which compile under 4.35.0 individually.
Controls: `controls_holonomy.py` 67,352 exact (E 67,336 / W 16);
prior suites unchanged.  No analytic claim is promoted;
AuthorityEffect: None.  Consolidation note only: CoveringDescent
residual cost, Pfp `Gluing`/`FiniteObstruction`, and
Phi(e)=inf attained iff exact realization are candidates for a
future common owner; no new owner is created here.


Manuscripts fetched in full: 030 (74 KB), 040 (39 KB).
New module Discovery/MCompatibleGauge.lean: 25 theorems,
5 axiom-free, choice in 5 (grind tactic-induced +
PlanarRotationGauge owner inheritance; no arbitrary-
extension choice), footprints identical Lean 4.33.0/4.35.0,
exit 0, no sorryAx. Combined audit 292 + 25 = 317.
Controls controls_mgauge.py 12,349 (E 12,336 / W 13 / S 0);
prior suites re-run unchanged (6,330+172,646+28,029+
147,542+27,361+23,586). Aleph.lean import wired.
Owners: MaximalGaugeEndpoint (direction independence,
orbit weight), PlanarRotationGauge (circle constancy),
SignedCoordinateGauge (scalar classification) — bridges,
not rebuilds. Residue: order reversal + strictness,
signed-perm iff k=2 + non-selection, diag forward +
integer converse refuted (spike; real division load-
bearing), S9b necessity P1-P4, Prop 7.1 two-edge,
Pythagorean scaled rotation separation, k=1 vacuity,
selection mechanisms distinct (shape vs scale).
Corrections: 030 S1.3 (P3) CPTP-selects parenthetical
contradicts Ex 3.6; finite core agrees with 3.6.
040 C25-C27 withdrawals verified (ledger, excised v2.0.0,
absent from manuscript), not formalized.
Lake aggregate not run; CI failures pre-existing.
Real/SO(k) continuum/Haar/Hahn-Banach/Minkowski priced.
Next: 080/090 fetch + 100/120 split; analytic Terms
closure; promotion (Jeremy's call).

---

# Piece 6 receipt (2026-12-13) — 070 higher-cell + 010 Thm 5.16

Manuscripts fetched in full: 070 higher_cell...md (79 KB),
010 projection_obstruction.md (285 KB, sec 5.16).
New module Discovery/HigherCellOnset.lean: 52 theorems,
13 axiom-free, choice in 18 (grind/omega/simp-induced,
classical onset search, Rat cokernel reuse; classified in
AXIOM_AUDIT.txt), footprints identical Lean 4.33.0/4.35.0,
exit 0, no sorryAx. Combined audit 240 + 52 = 292.
Controls controls_higher.py 23,586 (E 23,569 / W 16 / S 1);
prior suites re-run unchanged (6,330+172,646+28,029+
147,542+27,361). Aleph.lean import wired.
Corrections: (1,1,-2) exact not non-exact; C1-NS absent
from 070 manuscript; Thm 5.16 row omitted load-bearing
f(m)=0 and lifted kappa; graded-square sign flip
load-bearing (single-matrix model is anticommutator).
Lake aggregate not run; CI failures pre-existing.
Dynamics/Hilbert/trace-norm/exponential priced Terms.
Next: 030/040 gauge; 080/090 fetch + 100/120 split;
analytic Terms closure; promotion (Jeremy's call).

---

# Piece 5 receipt (2026-12-13) — 020 CE1-CE5 + 050 fixtures

Manuscripts fetched in full: 020 coordinate_wise_additivity.md
(62 KB), 050 vector_and_quantum_observer_geometries.md (62 KB).
New module Discovery/GaugeCountermodels.lean: 58 theorems,
11 axiom-free, ZERO Classical.choice (simp-induced choice in
4.35 removed by decide-witness rewrites), footprints identical
Lean 4.33.0 pin and 4.35.0, exit 0, no sorryAx. Combined audit:
151 (pieces 1-3) + 31 (piece 4) + 58 = 240 theorems.
Controls controls_gauge.py 27,361 (E 27,343 / W 18 / S 0);
prior suites re-run unchanged. Aleph.lean import wired.
Lake aggregate not run; CI pr-fast failures pre-existing at base.
Real/Hilbert/CPTP/Helstrom/spectral content priced Terms.
CE5 real p-power remains OPEN/NOT_VERIFIED (finite carrier settled).
Swap identity requires projector P^2=P (counterexample without).

---

> **Receipt (piece 4, 2026-12-13).** 060 manuscript
> fetched in full; new `../CoveringDescent.lean` (31 theorems,
> 7 axiom-free, choice in 3 via omega/Rat core lemmas, both
> Lean 4.33.0 and 4.35.0): curvature/flat locus, d1d0=K,
> diamond path-independence + converse failure, flat coboundary
> iff, d2K boundary, delta2K=0, Thm3.7 formula + residual-6,
> normal form + gauge conjugation, cokernel[2] int-vs-rat,
> weighted-max M>=1/2 attained + LS point scoring 2/3.
> Controls `controls_covering.py` 147,542 exact. Thm3.5
> withdrawn to FiberDescent; Thm4.3 LP duality priced external;
> 4.1 all-degree algebra and general-poset/Banach forms owed.
> Ledger 117 rows, B060 updated in place.

# Verification receipt — piece 3 (110 six predicates)

AuthorityEffect: None. Branch `arlo/discovery-po-piece3` from
main `49e1c47d` (PR #1274 merge). Manuscripts untouched.

Built: `Discovery/SixPredicates.lean` (54 theorems) +
`controls_six.py`; wired into `Aleph.lean` imports.
- Six predicates as manuscript states them (escape, descent
  failure, projected motion, composition defect single-map form,
  literal invariance, observational zero parameterized by a
  supplied zero relation), section supplied throughout.
- Graph: exactly 3/30 directed implications hold
  (CD=>escape [classical search step, classified],
  CD=>descent failure, LI=>observational zero [reflexive Z]);
  27 non-implications as explicit BoolxBool model theorems
  (`sep_*`). LI = negation of escape under DecidableEq:
  manuscript's six words are five axes plus a negation.
- Thm 2 selected-map iff fiber law (constructive, axiom-free);
  Prop 3 quotient surjective/kernel/two-sections (choice
  classified arbitrary-extension).
- Compile: dependency chain file-by-file BOTH Lean 4.33.0 (pin)
  and 4.35.0, exit 0, no sorryAx, identical footprints for the
  new module (46/54 axiom-free; choice in 5:
  descentFailure_iff_not_fiber_law,
  descentFailure_iff_selectedMap_not_descends,
  compositionDefect_escape, escape_of_not_observationalZero,
  exists_two_sections_of_identified).
- Controls exact: controls_six.py 28,029 (E 27,956 / W 73 / S 0)
  exhaustive 256 maps x 15 zero relations (16 truth patterns),
  Thm2 over 4 sections x 256 maps, Prop3 over 15 partitions,
  named models. Prior suites re-run unchanged.
- Fences: full lake build / Aleph aggregate not run; CI pr-fast
  failures pre-existing at base (round-2 tree evidence);
  080/090 headline-level, 020-070 manuscripts owed;
  composition-defect family form S_uv recorded, single-map form
  formalized; walk not closed.

Historical receipts below preserved as written, superseded
where they conflict with this section.

---
# Verification receipt — piece 1 (003 → Discovery)

## Round-3 minor remediation receipt (2026-12-13, current)

AuthorityEffect: None. PR #1274 branch `arlo/discovery-po-piece1`,
head before round 3 `33411d0f` (verified via list_commits).
Review addressed: head-`26bd15fa` minor-changes review; its P1
(110 uniqueness), P2 general width, and toolchain findings were
already done in round 2 and were not redone. Manuscripts
unchanged. Sections below this one are historical, preserved as
written at their dates, superseded where they conflict.

Findings verified + fixed:
1. Collision multiplicity: `collisionPairs` counted ordered
   pairs of list occurrences (reviewer's lists 2/4/8 verified by
   `decide` as `collisionOccurrenceCount_multiplicity`). Renamed
   `collisionOccurrenceCount` (legacy abbrev alias + theorem names
   preserved); new `distinctCollisionCount` over `dedupList`
   carrier with permutation invariance
   (`distinctCollisionCount_perm`), duplicate-insertion invariance
   (`distinctCollisionCount_cons_of_mem`), equality on
   duplicate-free lists, zero/positive detection for both counts,
   reviewer lists 2/2/2 distinct.
2. Detector classical footprint: `obstructionIn_sound/complete`
   [propext, Quot.sound] -> axiom-free (list induction, no
   `List.any_eq_true`); `collisionPairs_eq_zero_iff` and
   `collisionPairs_pos_iff_obstructionIn`
   [propext, Classical.choice, Quot.sound] -> [propext, Quot.sound]
   (constructive reproofs; choice came from core
   `List.filter_eq_nil_iff` + `Classical.byContradiction`).
   Remaining 20 Classical.choice footprints classified in
   AXIOM_AUDIT.txt: all arbitrary-decoder/extension constructions,
   none detector/count/listed-witness.
3. Stale documentation: FiberWidth header (manuscripts fetched;
   constant-width condition `m ≤ k ∧ (m = 0 → k = 0)`; general
   sideWidth iff §6), README/RECEIPT/CONTROL_COUNTS banners with
   current counts, PLACEMENT round-3 notes, PR description
   recomputed (97 theorems, 36 axiom-free, 117 ledger rows --
   not the reviewer's 63/28, which predated round 2).
4. MinimumReportWidth bridge (bounded attempt, succeeded):
   `faithful_obstructionEdge_iff_recoverable_joint` and
   `minimumReportWidth_obstructionEdge_sideWidth` --
   `Anomalon.FiniteReports.MinimumReportWidth (O p q)
   (sideWidth p q l)` for listed covering carriers, empty
   carrier width 0 included. χ = W still not asserted (no
   chromatic owner recovered).

Compile: full dependency chain file-by-file, BOTH Lean 4.33.0
(repo pin) and 4.35.0, exit 0, no sorryAx, identical axiom
footprints. Full lake build / Aleph.lean aggregate not run.
Controls: controls_width.py 172,646 passed (E 172,610 / W 35 /
S 1; round-3 occurrence/distinct exhaustive over lists length
≤4 on 3 elements × all reports/demands, multiplicity witnesses);
controls_fiber.py 6,330 unchanged. Exact int/Fraction.
CI: pr-fast failures pre-existing at base (round-2 tree
evidence); CI green not claimed. Owed: 080/090 bodies, 020–070
manuscripts, repository-integrated lake verification,
merge/promotion (Jeremy's calls).

> **Superseded statements (PR #1274 review remediation, 2026-12-13,
> staged, not pushed).** Historical sections below stand as written
> at their dates; where they conflict with this banner and the final
> remediation section, the latter govern: (a) pieces 1+2 **are**
> pushed, PR #1274 head `e606f590` pre-remediation — "piece 2 not
> pushed / push blocked" is stale; (b) ledger is **117 rows**, 110/130
> statement-level (full notes fetched; re-fetched this remediation),
> 080/090 still headline-fenced; (c) toolchain pin is known:
> `leanprover/lean4:v4.33.0` in both `lean-toolchain` and
> `fm/lean/lean-toolchain` (review-supplied, not fetched here),
> checked under 4.35.0 per Jeremy's instruction, pin compatibility
> **unverified**, pins unchanged here, separate toolchain-upgrade PR
> recommended — "pin not verified / still unverified" below now means
> compatibility unverified, not pin unknown; (d) boundary exact form
> `Factors ↔ Recoverable ∧ (Nonempty R → Nonempty Q)`, `Nonempty Q`
> sufficient not necessary (`X=R=Q=∅`); (e) width iff scoped to
> constant-report specialization; (f) `Aleph.Refinement`
> `Joint`/`joint_eq_iff`/`joint_adequate` and `fin_pigeonhole` reused — Discovery is
> bridges between owners, not a parallel foundation.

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

## Ledger upgrade receipt (fetch-repair round 2, 2026-12-13)

Local-only; no GitHub requests, no push, no Lean edits.
AuthorityEffect: None. Parent fetch-repair obtained at `cf80c893`:
parent README; 110/120/130 full notes; 020/030/040/050/060/070
README+claim ledger; 100 runner + checks listing. 080 listing hit
429; 080/090 bodies not obtained, rows headline+fence.

`CLAIM_LEDGER.tsv` 102 → 117 rows (15 suffixed splits; per-paper and
corrections in NOTES_020_130.md round-2 section). By type:
finite-core 50, analytic-Term-priced 54, external 6, open 7.
TSV validated 8 columns, no tabs/newlines inside fields (script
assert). BX-01 re-attributed to 130/PO-023 boundary on explicit
fetched text. B110-04/B130-03 comparison verdicts recorded in row
notes: substrate agreement, statement gaps listed, not transcription.

Controls re-run in this directory: see delivery report for counts
(`controls_fiber.py`, `controls_width.py`). Not run: Lean build,
100 suite, 130 simulator, any fetched package suite.

## PR #1274 review remediation receipt (2026-12-13, staged, not pushed)

AuthorityEffect: None. Docs/ledger only in this slice; Lean and
controls edited by siblings (assumed final state: `fin_pigeonhole`
reused, `Aleph.Refinement` `Joint` reused, exact boundary theorem
`Factors ↔ Recoverable ∧ (Nonempty R → Nonempty Q)`, four-machine
example mechanized, complete axiom audit in `AXIOM_AUDIT.txt`).

Fetched this remediation (GitHub `get_file_contents`, no 429):
110 `set_theoretic_fiber_descent.md` full note (8,510 chars),
130 `stop_bit_fiber_collisions.md` full note (5,657 chars),
`Discovery/TransformationDescent.lean` declarations
(`Adequate`/`Descends`/`adequate_iff_quotient`/`projected_commutes`/
`projected_comp`/`representative_counterexample`),
`0.2.1.3.0.FiniteReportWidth.lean` headline declarations
(`Anomalon.FiniteReports.Proper`/`Faithful`/`faithful_iff_proper`/
`MinimumReportWidth`). Supplied, not fetched here (labelled as such
in ledger/docs): repo toolchain pins `leanprover/lean4:v4.33.0` in
both `lean-toolchain` and `fm/lean/lean-toolchain`;
`Math/WitnessedDifference/Descent.lean` split-surjective receipts
(via 110 manuscript); `Aleph.Refinement` `Joint`/`joint_eq_iff`/`joint_adequate`
existence; sibling Lean/controls final state above.

Toolchain: checked Lean 4.35.0 per Jeremy's instruction against repo
pin v4.33.0 (both toolchain files); **pin compatibility unverified**
(no 4.33.0 build run in this campaign); recommendation: separate
toolchain-upgrade PR; pins unchanged in PR #1274. `lake build`,
import-boundary checker, repo CI still not run (fence unchanged).

Boundary prose corrected everywhere it appears: `Nonempty Q`
sufficient, not necessary; exact condition `Factors pi need ↔
Recoverable pi need ∧ (Nonempty R → Nonempty Q)`; necessity
counterexample `X = R = Q = ∅`; failure case `X = ∅, R = Unit, Q = ∅`.

Width scope corrected: fiber-width iff = constant-report
specialization only; general sufficiency and `FiniteReportWidth`
bridge are next-slice obligations (PLACEMENT.md queue).

Ledger: 117 rows preserved, 110/130 rows amended in place
(B110-01/01b/01c/01d/02/03/04, B130-01/01b/02/03) with manuscript
statements (six predicates; four-machine carrier, two obstructed
fibers, ≥4 realized values, one side bit sufficient on that carrier)
and implemented-vs-outstanding distinguished per row. TSV revalidated
8 columns, no tabs/newlines in fields.

### Control counts (run in this remediation, 2026-12-13)

Exact int/Fraction, no floats; classes E = finite exhaustive,
W = executable witness, S = arithmetic sanity (supplied, not
recomputed). Re-verify at push if sibling controls change again;
historical 6,277 fiber count is superseded. Receipt semantics and
reconciliation: `CONTROL_COUNTS.md` (sibling).

- `controls_fiber.py`: **6,330 controls, all passed**
  (E 6,304 / W 25 / S 1; models enumerated 3,796, hypotheses
  satisfied 449, rejected 842, assertions evaluated 6,330,
  counterexamples 0, independent decoder comparisons 1,595).
- `controls_width.py`: **59,434 controls, all passed**
  (E 59,425 / W 8 / S 1; models enumerated 129,476, hypotheses
  satisfied 57,240, rejected 69,768, assertions evaluated 59,434,
  counterexamples 0, independent decoder comparisons 1,753).
- Axiom audit: `AXIOM_AUDIT.txt`, complete per-declaration audit
  (63 theorems: FiberDescent 29, FiberWidth 34; axiom-free 28,
  propext-only 7, Quot.sound-only 3, [propext, Quot.sound] 9,
  [Classical.choice, Quot.sound] 1,
  [propext, Classical.choice, Quot.sound] 15). Verified present
  and recompiled in scratch import layout, exit 0, Lean 4.35.0.

## Round-2 remediation receipt (2026-12-13, incremental review)

AuthorityEffect: None. Base main `cf80c893`; PR #1274 head before
round 2 `26bd15fa` (verified via pull_request_read; the incremental
review's `e606f590`/no-remediation premise was stale). Manuscripts
unchanged; corrections recorded in ledger only.

Findings verified against fetched manuscripts
(`~/workspace/discovery_po/fetch/.../110.../set_theoretic_fiber_descent.md`,
`130.../stop_bit_fiber_collisions.md`): 110 Thm 1 quote "unique on
all of M exactly when p is surjective" — false as stated
(X=Empty, M=Unit). 130 quote "a sufficient report must be constant
within each answer class" — implication reversed.

Lean additions: FiberDescent §6 (exists_descent_iff_fiber_law,
UniqueDescent, descent_unique_iff [Surjective ∨ Subsingleton],
descent_unique_empty_unit, descent_not_unique_unrealized,
sufficient_iff_refines, minimally_sufficient_iff_kernel_eq,
sufficient_not_constant_within_answer_classes); FiberWidth §6
(fiberDemandCount, sideWidth, idxOf + lemmas,
exists_side_fin_recoverable_iff, exists_side_binary_recoverable_iff,
binary_width_minimal, sideWidth_le_one_binary_zero,
sideWidth_reuse_across_fibers, degenerate width lemmas).
Owner check: TransformationDescent owns Descends/Adequate/quotient
form, not total-map uniqueness; FiniteReportWidth owns
Proper/Faithful/MinimumReportWidth (edge form), not fiber width;
no chromatic owner recovered, χ=W not asserted.
Also fixed pre-existing 4.33 incompatibility `dite_eq_left`→`dif_pos`
in factors_of_fiberConstant (deprecated-warning only under 4.35).

Compile: dependency chain file-by-file in scratch layout, BOTH
Lean 4.33.0 (repo pin) and 4.35.0 (Jeremy's upgrade): FiberDescent
and FiberWidth exit 0 both, no sorryAx. Full lake build / Aleph.lean
aggregate still not run (514-line aggregate, ~500 imports; Discovery
modules already wired into staged Aleph.lean imports lines 143-144
in round 1 — that wiring is the build-target step; dedicated lake
target beyond aggregate import remains promotion scope).
Axiom audit regenerated: AXIOM_AUDIT.txt (round-2 section).

Controls: controls_width.py 64,639 passed (E 64,610 / W 28 / S 1;
exact-width exhaustive 5,184 + empty 1, reuse/binary witnesses 20;
models 134,661, decoder comparisons 6,937). controls_fiber.py
6,330 passed unchanged. Exact int/Fraction, no floats.

CI base-equivalence (tree evidence at base cf80c893):
`.github/workflows/pr-fast.yml` at base references
`omega_engine/crates_rs` (lines 99, 113: cargo fetch
--manifest-path omega_engine/crates_rs/Cargo.toml), but
`omega_engine/` does not exist at base (only
`anomalon/omega_engine/`, `code/rust/omega_engine/` per
get_file_contents resolved matches); `omega_engine_woland/` also
absent at base (get_file_contents: path does not exist). So the
pr-fast fast-gate/web failures are pre-existing at base, not
introduced by PR #1274. CI green is NOT claimed; repository-
integrated verification remains owed via CI once infra paths exist.

## Piece 8 (2026-12-13): 080/090 fetch + 100/120 split

080 (24.5KB) + 090 (26.5KB) manuscripts and claim ledgers
fetched in full from main; headline fence closed, all
010-130 statement-level. CertifiedHolonomy.lean 34 theorems
compiled standalone both Lean 4.33.0 and 4.35.0 exit 0, no
sorryAx, axiom footprints identical (3 axiom-free, 25 choice
grind-induced classified in AXIOM_AUDIT.txt). Combined 351.
controls_holonomy.py 67,010 exact (E 66,997/W 13/S 0); prior
suites re-run unchanged exit 0. 100 e2e_runner.py static audit
only, not executed (fast mode runs subprocesses; checks/config
absent in fetched tree). Ledger 117 rows: finite-core 52,
analytic-Term-priced 51, external 7, open 7 (B020-04 CE5 real,
B030-02c, B060-05, B080-05 integration enclosure, B080-06
K=24g^2, B110-02 walk, BX-01 undecidability transport).
Lake aggregate not run; CI pr-fast failures pre-existing.
AuthorityEffect: None.
