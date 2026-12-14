# Statement-to-claim fidelity audit — PR #1278 PO modules

The original kernel classifications are historical. Two revised source statements or proofs are described below. Fresh Lean replay is pending.


Per-theorem table: `fidelity_audit.tsv`
(module, theorem, class, ledger_row, note), 352 rows.  This audit is
the evidence for the ledger `formalization_scope` column.

## Count verification

352 public theorems confirmed (block-comment-aware parse; naive `^theorem`
grep overcounts FiberWidth by 2 doc-comment lines, `theorem on...` and
`theorem deferred...`): FiberDescent 36, FiberWidth 61, SixPredicates 54,
CoveringDescent 31, GaugeCountermodels 58, HigherCellOnset 52,
MCompatibleGauge 25, CertifiedHolonomy 35 (incl.
`identity_pairing_traceless`; the merged `c3_not_best` is already the
object-level competitor statement). Plus 7 private theorems (2 FiberDescent,
5 FiberWidth), not audited. Ledger: 117 rows; formalization_scope =
supplied analytic bridge 77, kernel-checked statement 29,
executable countermodel 7, arithmetic fixture 4 (after the
reclassifications below).

## Classification rules

- kernel-checked statement: quantified/general statement (arbitrary types,
  or ∀ over Int/Rat/Mat2/lists/gauges) or exact iff/characterization.
  Concrete-gauge property proofs (e.g. `maxGauge_sym : Sym maxGauge`,
  ∀ over Int) count here, not as countermodels.
- arithmetic fixture: closed concrete numeric/count identity, decide/grind
  value, or positive finite-carrier check, with no refutation content —
  even when named like a result (e.g. `triangle_gauge_separation`
  is a bare-number fixture).
- executable countermodel: concrete model refuting an implication/claim,
  separation witness (antecedent holds, conclusion fails), necessity
  witness, or ¬∃ refusal on a concrete system.
- supplied analytic bridge: **0 theorems**. No theorem statement smuggles an
  unfenced analytic premise; bridge theorems assume the analytic output as
  an explicit hypothesis and fence it in the doc (see mismatches). They are
  classified kernel-checked statement with a BRIDGE note, not as bridges.

## Counts per module/class

| module | total | kernel | fixture | countermodel | uncovered |
|---|---|---|---|---|---|
| FiberDescent | 36 | 28 | 2 | 6 | 9 |
| FiberWidth | 61 | 43 | 12 | 6 | 4 |
| SixPredicates | 54 | 19 | 1 | 34 | 0 |
| CoveringDescent | 31 | 21 | 4 | 6 | 1 |
| GaugeCountermodels | 58 | 41 | 7 | 10 | 17 |
| HigherCellOnset | 52 | 35 | 8 | 9 | 5 |
| MCompatibleGauge | 25 | 12 | 0 | 13 | 1 |
| CertifiedHolonomy | 35 | 22 | 4 | 9 | 1 |
| **total** | **352** | **221** | **38** | **93** | **38** |

Headline honesty check: only 221/352 (63%) are general statements;
131/352 (37%) are fixtures or concrete countermodels. SixPredicates is
34/54 countermodels (7 `model_*` tables + 27 `sep_*` directed separations);
MCompatibleGauge is 13/25 countermodels.

## Uncovered theorems (38, no ledger row names or clearly covers them)

All are substrate/helpers, not claim-level results — but they are also not
ledger evidence for anything:

- FiberDescent (9): `refines_refl`, `refines_trans`, `refines_postprocess`,
  `obstruction_of_refines`, `fiberConstant_of_refines`, `factors_of_refines`,
  `refinement_destroys_obstruction`, `factors_postcompose_demand`,
  `factors_of_postcompose_report`.
- FiberWidth (4): `le_foldr_max`, `foldr_max_le`, `idxOf_lt_length`,
  `eq_of_idxOf_eq`.
- CoveringDescent (1): `sq_nonneg_int`.
- GaugeCountermodels (17): `iabs_nonneg`, `iabs_of_nonneg`, `iabs_of_nonpos`,
  `le_iabs`, `neg_le_iabs`, `iabs_add_le`, `iabs_neg`, `iabs_mul`,
  `homog_k1`, `matMul_assoc`, `matMul_add_left`, `matMul_add_right`,
  `matMul_neg_left`, `matMul_neg_right`, `matSub_eq_add_neg`,
  `matAdd_assoc`, `matAdd_neg_cancel`.
- HigherCellOnset (5): `rabs_nonneg`, `sumTo_zero_of`, `sumTo_add`,
  `sumTo_smul`, `sumTo_congr`.
- MCompatibleGauge (1): `zero_vector_gauge`.
- CertifiedHolonomy (1): `iabs_triangle`.

## Ledger rows formerly classified kernel-checked with NO supporting theorem

The audit found 9 such rows; all 9 are reclassified
`supplied analytic bridge` in `CLAIM_LEDGER.tsv` (not promoted):

- `B020-03` — C14/C15/C16 (weighted totals 13 vs 17, L1/L2 kernel geometry):
  no theorem states any of it. **Overclaim.**
- `B040-02` — historical evidence receipt (weighted cycle quotient, edge
  splitting, mixed closure, weak duality, cycle exactness): not statements
  in these modules; triangle/circle fragments exist under other rows.
  Scope mislabelled: it is a receipt, not a kernel-checked statement.
- `B060-06` — verifier/packaging check: no theorem, by its own notes it
  does not run Lean. Scope mislabelled.
- `B070-02` — oblique projector: only adjacent idempotent algebra
  (`q_idempotent`, `p_q_zero`, mapped B070-01); no oblique/marginal/
  tangent statement. **Overclaim as classified.**
- `B070-04`, `B070-04b` — finite-Hamiltonian short-time bounds/refinements:
  dynamics priced, not formalized (notes concede); `c6_edge_bound_halved`
  is the 080 algebra, not these coefficients. **Overclaim.**
- `B070-05` — product projector C1/C1-NS: diagonal residue is in
  CertifiedHolonomy under B080-02; no theorem here states P on traceless
  Hermitian directions / defect-speed holonomy. Partial at best.
- `B070-07` — density-state perturbation bounds: written proof only
  (notes concede). **Overclaim.**
- `B120-02` — duplicate of B120-01 by its own notes; theorems mapped once
  to B120-01. Do not double-count.

`B070-08` was labelled executable countermodel with no theorem in
this audit. Its notes say the statement is not enumerated and that
the hollow/filled triangle is not the C5 claim. That algebra is
`B070-03`. The row is supplied analytic bridge.

`B110-03` names `T(a,b)=(b, ¬a)`. That model is
`model_composition_defect`, so the audit row points there. The
scope stays executable countermodel.

Kernel-checked rows with only partial/residue support (theorem weaker than
row claim — carrier restricted, hypotheses added, or conclusion weaker):
`Thm 5.16` (recurrence algebra only; polynomial/jets/`e^{tA}`/κ=dim cyclic
span absent), `B020-01` (k=2 Int only), `B030-01` (bridges + two-edge;
Hahn–Banach/native norm absent), `B030-02` (order reversal only;
Minkowski/Haar absent), `B040-01` (3-4-5 Int rotation + integer circle;
SO(k)/R^k absent), `B040-01b` (two-edge sqGauge algebra only),
`B050-01b` (diagonal PhiQ fixture + scaled contraction; Helstrom/CPTP
absent), `B060-01` (scalar diamond only; Banach presheaf owed),
`B060-02b` (Thm 3.6 `delta2_curvature_zero` only; Thm 3.5 payload absent),
`B060-04` (scalar triangle; general poset/GL orbit absent), `B070-01`
(2x2 idempotent algebra; tensor/trace-norm/R_k absent), `B070-03`
(triangle scaled Hodge; general decomposition is a Term), `B080-03`
(diagonal example + competitor; polar/tangent-annihilation general claim
absent), `B090-02` (circ algebra; arccos/deficit and quotient-type
statement not formalized), `B110-01c` (arbitrary Setoid; ZeroRel and
fiber-residual claims absent).
Underspecified rows `B060-08`, `B060-09`, `B060-10`, `B070-10`, `B070-11`:
theorems exist but the row summary does not state the claim ("statement NOT
enumerated... manuscript unfetched"), so fidelity is unverifiable from the
ledger alone — kernel-checked label rests on the module, not the row.
Full-strength rows: `B060-02` (scalar), `B080-02` (diagonal), `B090-03`
(triangle), `B110-01`, `B110-01b`, `B120-01`.

Scope mix, counted from `fidelity_audit.tsv`: `B110-04` has 27
mapped theorems (23 kernel-checked statements, 3 countermodels,
1 fixture). `B130-03` has 44 (32 kernel-checked statements,
2 countermodels, 10 fixtures). `B110-01d` has 48 after
`model_composition_defect` is linked to `B110-03` (14
kernel-checked statements, 33 countermodels, 1 fixture). The
`B110-01d` row label stays kernel-checked statement because the
row states the surviving implications; it is not mostly
kernel-checked. Arithmetic-fixture rows `Thm 5.10.A`, `B100-01`,
`B100-01b` have no theorem in these modules.

## Statement-vs-claim mismatches / doc overclaims (exact names)

Changes in the numbered owners

- `HigherCellOnset.epsilon_chain_map` now compares the two composites of the named split-complex maps. Both reduce to the same value. This only covers the displayed integer fixture.
- `GaugeCountermodels.sepAdd_zero_coord` now applies SepAdd directly. Integer cancellation in the displayed equality implies zero at the origin. NonnegZero remains for callers.

Other scope cautions

- `GaugeCountermodels.thm1_weight_nonneg`: Sym/SepAdd/Homog unused; only
  NonnegZero used; `w > 0` not proved (doc fences).
- `MCompatibleGauge.trivial_admits_all`: `j x ≤ 1 * j x` only; no monoid
  or compatibility structure.
- `CoveringDescent.diamond_path_independence`: assumes both paths equal
  the long edge; path independence itself not proved.
- `SixPredicates.observationalZero_of_total`: total zero relation assumed.
- Repaired in the merged remediation and re-audited here:
  `CertifiedHolonomy.c3_not_best` / `c3_sign_witness` /
  `c5_observable_cancellation` now state the defined objects
  (`proj`, `d4L1`, `d4Pair`, competitor/error) and are classified
  executable countermodels, not arithmetic fixtures.
- `CertifiedHolonomy.c5_one_step_rate`: `(r0*t)/t = r0`; no rate content.
- `CertifiedHolonomy.hexagon_cosine_one`, `divergence_telescopes`,
  `GaugeCountermodels.telescoping_circulation_zero`: general algebra
  identities; arccos/deficit/continuum/Phi_Q readings not in statements
  (docs fence).
- `SixPredicates.classMap_surjective`, `classMap_eq_iff`: core Quotient
  facts restated; ZeroRel not in statement.
- `FiberDescent.joint_eq_iff`, `exists_collision_of_report_fin_succ`:
  owner theorems restated/wrapped (docs fence).

Bridge theorems (analytic conclusion's hard part assumed as hypothesis;
all fenced in doc, none counted as supplied analytic bridge):
`MCompatibleGauge.direction_independence_bridge` (norming transport =
Hahn–Banach output assumed), `circle_const_bridge` (SO2Int invariance +
integer circle), `orbit_weight_bridge` (single orbit + invariance),
`order_reversal` (compatibility assumed), `prop71_two_edge` (orbit
equality, two edges), `GaugeCountermodels.tv_reduction_determines_diag`
(TV equation assumed, diagonal only), `CertifiedHolonomy.c6_edge_bound_halved`
(bound `hD` assumed; K=24g² open), `HigherCellOnset.semigroup_coeff_tangent`
(projector + retraction identity assumed), `proper_support_annihilated`
(`E z = z` assumed), `graded_square_commuting` (`C = 0` assumed),
`GaugeCountermodels.swap_identity` (`P^2 = P` explicit),
`CoveringDescent.flat_coboundary_iff` (flatness assumed),
`gauge_flat_iff` (Int zero-product, no GL orbit).

Carrier restrictions to keep attached to any citation: `thm1_k2` (k=2, Int),
`signedPerm_iff` (Int; real converse refuted), `proj_*`/`c3_*` (diagonal
D4), `stickiness_value`/`circ_*` (triangle), `one_bit_side_insufficient`
(Fin 3), `machine_*` (4-element carrier), `exists_side_fin_const_iff`
(constant report only — ledger B130-03 already fences), `factors_iff_*`
(Nonempty hypotheses; exact boundary is
`factors_iff_recoverable_and_nonempty_of_nonempty_report`),
`descent_unique_iff` (fiber law assumed; corrected
Surjective-or-Subsingleton), `selectedMap_descends_iff` (section assumed).
