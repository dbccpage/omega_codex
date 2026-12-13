# Projection Obstruction → Discovery expansion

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


> **Current state (piece 8, 2026-12-13).** 080+090 manuscripts
> fetched in full — every paper 010–130 now statement-level.
> New `../CertifiedHolonomy.lean` (34 theorems, 3 axiom-free,
> choice in 25 grind-tactic-induced classified, both Lean
> 4.33.0/4.35.0, identical footprints): 080 C2 projector algebra
> exact diagonal, C3 not-best 48/25<2, C4 sampled-estimate
> countermodel, C5/C6 finite cores; 090 circulation/stickiness
> exact value |circ| with dual witness, hexagon cosine=1
> (deficit 2pi not 0), quotient-type corrections; 120 diag(1,-1)
> null line/cone exact. 100 runner audited static (orchestrator,
> vacuity gaps, not executed). Controls `controls_holonomy.py`
> 67,010 exact; prior suites re-run unchanged. Ledger 117 rows
> (finite-core 52 / analytic-Term 51 / external 7 / open 7).
> Remaining open: B020-04, B030-02c, B060-05, B080-05, B080-06,
> B110-02, BX-01. Historical banners below superseded where
> they conflict.

> **Current state (piece 7, 2026-12-13).** 030+040 manuscripts
> fetched in full; new `../MCompatibleGauge.lean` (25 theorems,
> 5 axiom-free, choice in 5 classified, both Lean 4.33.0 and
> 4.35.0): order reversal strict, signed-perm iff + non-
> selection, diagonal integer converse refuted (spike),
> S9b necessity, Pythagorean rotation separation, k=1 vacuity.
> Endpoint/circle cores withdrawn to MaximalGaugeEndpoint /
> PlanarRotationGauge owners. Controls `controls_mgauge.py`
> 12,349 exact. Ledger 117 rows, B030/B040 updated in place.
> 080/090 headline-level still owed. Historical banners below
> preserved, superseded where they conflict.

> **Current state (piece 4, 2026-12-13).** 060 manuscript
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

> **Current state (piece 3, 2026-12-13).** PR #1274 merged
> (head `17a7a082`); piece 3 on branch `arlo/discovery-po-piece3`
> from main `49e1c47d`. New `../SixPredicates.lean`: 110's six
> predicates formalized with complete implication graph (3 of 30
> directed implications hold; 27 refuted by explicit models),
> Theorem 2 selected-map iff, Proposition 3 quotient/sections.
> 54 new theorems, 46 axiom-free, compiled BOTH Lean 4.33.0 (pin)
> and 4.35.0. Controls: `controls_six.py` 28,029 exact passed,
> plus prior suites unchanged. Ledger 117 rows (B110 rows updated
> in place). Historical sections below preserved, superseded
> where they conflict with this banner.

> **Current state (round 3, 2026-12-13).** PR #1274, branch
> `arlo/discovery-po-piece1`, head before round 3 `33411d0f`.
> 97 theorems audited across `FiberDescent.lean` (36) and
> `FiberWidth.lean` (61), 36 axiom-free, compiled under BOTH
> Lean 4.33.0 (repo pin) and 4.35.0 with identical axiom
> footprints. Ledger 117 rows. Controls: `controls_fiber.py`
> 6,330 and `controls_width.py` 172,646, all passed (round-3
> occurrence/distinct counting controls included). Round 3:
> collision counting split into presentation-dependent
> `collisionOccurrenceCount` (legacy alias `collisionPairs`) and
> presentation-invariant `distinctCollisionCount`; detector/count
> theorems choice-free; bridge
> `minimumReportWidth_obstructionEdge_sideWidth` to the canonical
> `FiniteReportWidth` owner proved. Historical sections below are
> preserved as written at their dates and are superseded where
> they conflict with this banner (stale heads, "staged, not
> pushed", constant-report-only width scope, pin-compatibility
> unverified, older control counts).

AuthorityEffect: None. Piece-by-piece build-out of
`atlas/papers/003_projection_obstruction` (010–130) in
`fm/lean/Aleph/Discovery/`, then placement into Aleph. Manuscripts are
not modified by this campaign. Discovery here is **bridges between
existing owners** (`Aleph.Obstruction.Factors`,
`InstitutionalReasoning.FiberConstant`/`Recoverable`,
`Aleph.Refinement` `Joint`/`joint_eq_iff`/`joint_adequate`,
`Discovery.TransformationDescent`, `Math/WitnessedDifference/Descent.lean`,
`0.2.1.3.0.FiniteReportWidth`), not a parallel foundation: the
refinement-order owner exists (`Aleph.Refinement`), and the
`fin_pigeonhole` counting owner is reused, not re-proved.

Piece 1: `../FiberDescent.lean` (finite fiber/report core) +
`CLAIM_LEDGER.tsv` + `PLACEMENT.md` + `RECEIPT.md` +
`controls_fiber.py` + `OWNER_RECOVERY.md`, `NOTES_010.md`,
`NOTES_020_130.md`. Piece 2: `../FiberWidth.lean` (110/130 finite
residue reconstruction: realized-image bridges, fiber-width necessity,
constant-report width iff, collision counting, four-machine carrier
example) + `controls_width.py`. **Both pieces are in PR #1274**
(historical head `e606f590`; see banner above for current head).

Ledger: 117 rows. 010 statement-level; 110/120/130 full-note
statement-level; 020/030/040/050/060/070 claim-ledger statement-level;
100 runner-level; 080/090 headline-level fenced (bodies not obtained,
429). Ledger upgrade and rounds 1--2 remediation are pushed
(historical: staged locally at first writing).

Scope fences (PR #1274 review remediation):

- **Fiber-width iff is the constant-report specialization only**
  (constant report, demand realizes `m` values, side into `Fin k`:
  repair iff `m ≤ k ∧ (m = 0 → k = 0)`). For arbitrary reports only
  necessity is proved. General sufficiency (side into `Fin k`,
  `k ≥` max distinct demand values per fiber, repairs) and the bridge
  to `FiniteReportWidth` (`Proper`/`Faithful`/`MinimumReportWidth`)
  are next-slice obligations.
- **Exact boundary:** `Factors pi need ↔ Recoverable pi need ∧
  (Nonempty R → Nonempty Q)` (`pi : X → R`, `need : X → Q`).
  `Nonempty Q` is sufficient, **not necessary**: at `X = R = Q = ∅`,
  `Factors` and `Recoverable` both hold with `Nonempty Q` false.
  Failure case: `X = ∅, R = Unit, Q = ∅` — `Recoverable` holds,
  `Factors` fails.
- **130 four-machine carrier:** two obstructed fibers
  (`h = 1`: Completed/Refused; `h = 0`: Cyclic/Productive), any
  sufficient report realizes ≥ 4 values, and one side bit beyond `h`
  is sufficient **on this carrier** (two-bit tag) — not a general
  one-bit repair. Machine semantics, witness costs, and the
  silent-cycle countermodel remain outstanding (ledger B130-01/02).
- **110 six predicates** (escape, descent failure, projected motion,
  composition defect, literal invariance, observational zero) are
  ledgered statement-level (B110-01d); the separation table is not
  mechanized in Discovery. Adjacent owners:
  `TransformationDescent.adequate_iff_quotient`, `projected_comp`,
  `representative_counterexample`; split-surjective descent owner is
  `Math/WitnessedDifference/Descent.lean` (manuscript receipt).
- **Toolchain:** repo pins `leanprover/lean4:v4.33.0` in both
  `lean-toolchain` and `fm/lean/lean-toolchain` (review-supplied);
  this campaign checked under Lean 4.35.0 per Jeremy's instruction.
  Pin compatibility is **unverified**; pins are unchanged here and a
  separate toolchain-upgrade PR is recommended. See RECEIPT.md.

Control counts: `controls_fiber.py` 6,330 and `controls_width.py`
59,434, all passed (by evidence class in RECEIPT.md; re-verify at
push).

PR #1274 review remediation (Lean items; historical, since pushed):
`../FiberDescent.lean` now imports the owners
`Aleph.«0.0.0.0.4.Refinement»` (`Joint`, `joint_adequate`,
`joint_eq_iff`; local `joint` copy removed) and
`Aleph.«0.1.5.0.0.ReportCapacity»`
(`exists_collision_of_report_fin_succ` is a wrapper of
`Aleph.ReportCapacity.fin_pigeonhole`, no Classical reproof).
`../FiberWidth.lean` gains the exact total-decoder boundary
`factors_iff_recoverable_and_nonempty_of_nonempty_report`
(`Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q)`;
`Nonempty Q` sufficient, not necessary) and the four-machine
stop-bit example (§5). Complete `#print axioms` audit blocks in
both files; output in `AXIOM_AUDIT.txt`.

Build target choice: staged `../../Aleph.lean` (fetched
`fm/lean/Aleph.lean`, blob SHA
`d437ab1c546beac8ce3b0e43b8b73b76b90bbf7d`) plus exactly two import
lines after `Aleph.Discovery.PartitionAppendObstruction`:
`Aleph.Discovery.FiberDescent`, `Aleph.Discovery.FiberWidth`.
Evidence: fetched `Aleph.lean` already imports
`Aleph.Discovery.ObservationalAdequacy` and
`Aleph.Discovery.PartitionAppendObstruction` (lines 141–142);
`Aleph.Discovery.TransformationDescent` is not imported directly
(it enters transitively via both). FiberDescent's other imports,
`0.0.0.0.4.Refinement` (line 6) and `0.1.5.0.0.ReportCapacity`
(line 34), are already in the aggregate import surface, so the two
new lines add no new owner surface. Fence: full `Aleph.lean`
(514 lines, ~500 imports) was not compiled; the Discovery
dependency chain was compiled file-by-file in a scratch layout
mirroring `fm/lean/` (see `AXIOM_AUDIT.txt` header).

Round 2 (2026-12-13): 110 Thm 1 uniqueness corrected
(Surjective ∨ Subsingleton; Empty/Unit counterexample), 130
sufficiency direction corrected (ker p ⊆ ker q), general exact
side-record width proved (listed carrier, W≤k iff, binary form).
Compiled Lean 4.33.0 (pin) and 4.35.0. CI pr-fast failures
pre-existing at base (nonexistent omega_engine paths); see
RECEIPT.md round-2 section. Earlier width-scope/toolchain fences
above are superseded where they conflict with this paragraph.

Piece 5 (2026-12-13): 020+050 manuscripts fetched full; GaugeCountermodels.lean Discovery-local (58 thms, 0 choice); CE1-CE4 exact, CE5 finite-settled/real-open, 050 swap/triangle/PhiQ/non-selection/TV/stochastic finite cores, analytic quantum priced. Promotion homes unchanged (gauge/obstruction owners), Jeremy's call.

Piece 6 (2026-12-13): 070+010 manuscripts fetched full; HigherCellOnset.lean Discovery-local (52 thms, 13 axiom-free, choice in 18 grind/omega/simp-induced + classical onset search + Rat cokernel reuse, identical 4.33.0/4.35.0); Hodge triangle, (1,1,-2) exact correction, graded-square sign flip, chain-retraction defect 2-vs-0, cokernel[2] same-as-060 reused, Thm5.16 recurrence onset core with f(m)=0 correction; controls_higher.py 23,586 exact; analytic/dynamics/quantum priced. Combined audit 292 thms.
