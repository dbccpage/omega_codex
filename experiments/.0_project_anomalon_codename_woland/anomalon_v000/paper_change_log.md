# Anomalon v000 Paper Change Log

**AuthorityEffect:** None.

## v0.2.0 — Bounded Gluing, Sure Winning, and CM33

- Reconciled the checkpoint with the Fugu 001–006 integration and kept both sets of declarations in the package and axiom audit.
- Checked separator pruning, a finite-domain binary CSP solver for supplied decompositions, ranked belief rollout, conditional finite FDP bounds, and the CM28 rewriting reduction and decidable fragment.
- Recorded the canonical SymbolGame wire decoder, sign criterion, and nested-comment hunter regression.
- Located the seven CM27 records at the pinned Anomalon revision, verified their digests, and recomputed the token totals and lexical counts. Recorded semantic acceptance as an open measurement.

## v0.1.0 (2026-12-28) — Initial Verified Formalization Pass

- **Isolated branch:** `anomalon/v000-formalization` (branched from `3530d12362`, containing committed pass-1 commit `cadf195c021cbc5bb5897ba9043978b64ba6c294`).
- **Pass-1 audit recorded:** Checked `lean/001_monotone_acquisition.lean` against narrowed Mathlib `v4.36.0` imports (`task-117`, exit `1`). Recorded 5 elaboration defects (lines 337, 366, 368, 370, 468), 4 theorems polluted by `sorryAx`, and 7 Mathlib duplications. Preserved `lean/001_monotone_acquisition.{lean,md}` untouched as historical evidence.
- **Deduplication against Aleph:** Cross-referenced canonical owners in `fm/lean/Aleph/` (`Aleph.Obstruction`, `Aleph.Refinement`, `Aleph.Discovery.Pfp.FutureTable`, `Aleph.Discovery.Pfp.OperadicInterface`, `Aleph.Discovery.Pfp.DetectorCustody`, `AlephCore.*`, `Anomalon.Interaction`) rather than re-formalizing them.
- **Hermetic Lean 4.35.0 package created (`lean/AnomalonV000/`):**
  - `Init`-only, zero Mathlib, `autoImplicit = false`.
  - Shared core `AnomalonV000/Core.lean` compresses `BitSet n`, finite extrema, exact `QFrac` rationals, Galois polarity (`F308`/`F421`), and executable least fixed-point engine `lfpFin`.
  - Repaired and extended `AnomalonV000/Acquisition.lean` (all `F305` theorems with zero `sorryAx`, constructive `exists_maximal_infeasible_superset_dec`, executable `execObstructions`/`execMinCostHittingSet`/`execCegarHS`, `F306`, `F356`, `F362`, `F363`, `F367`, `F369`, `F376`, Helly-3 `D4`).
  - Added 7 extension modules covering all 12 requested areas:
    - `DirectedAdversarialRepair.lean` (`F313`–`F316`, `F320`–`F322`, `F340`, `F341`, `F358`)
    - `GenerativeAndConservative.lean` (`F353`, `F355`, `F365`–`F367`, `F371`, `F383`, `F386`, `F387`, `F392`, `CM43`)
    - `ContextualRewritingAndTapes.lean` (`F318-S6`, `F336`, `F337`, `F346`, `F360`, `F361`, `F388`–`F391`, `F414`–`F416`, `F483`, `CM24`)
    - `CertifiedLearning.lean` (`F424`–`F427`, `F431`, `F445`, `F449`–`F454`)
    - `OperadsAndAntibodies.lean` (`F406`, `F420`, `F423`, `F501` fixing `CM33`(a), `F502`, `AB168`)
    - `StructuralRecognition.lean` (`F482`, `F485`–`F487`, `F489`, `F493`, `F494`, `F497`, `F498`, `CM22`, `CM25`–`CM27`)
    - `CompositionalGeneration.lean` (`F488`, `F491`, `F492`, `F500`, `F503`–`F507`, `CM29`–`CM32`)
  - Added root aggregator `AnomalonV000.lean` and axiom audit script `AnomalonV000/AxiomAudit.lean`.
- **Eliminated 5 tautological or overly thin declarations before final audit:**
  1. `CertifiedLearning.certified_transition_invariant` (`F449`): replaced `Iff.rfl` with induction over `RStar` reflexive-transitive closure.
  2. `ContextualRewritingAndTapes.futureObsEq_coarsest` (`F389`) and `boundary_subadditivity` (`F415`/`F483`): replaced with Myhill–Nerode factoring proof (`runObs_factor`) and triangle inequality over `ComposableCost` / `IsMinCost`.
  3. `StructuralRecognition.dispatch_sound_of_kernel` (`F486`) and `cm26_nonunique_min_context` (`CM26`): replaced with executable `dispatchTable` exact iff and concrete 2×2 integer matrix orthogonality/unit-determinant proofs (`orthogonal2x2_det_sq_eq_one`, witnesses `(1,0,0,-1)` and `(1,1,0,1)`).
  4. `CompositionalGeneration.f491_monotone_coverage` (`F491`) and `f506_revision_can_shrink_coverage` (`F506`): replaced with concrete `CoversFrom` word-execution definitions and proofs on `[succ, double]` vs `[double]`.
  5. `OperadsAndAntibodies.two_signal_sound_iff` (`F423`): replaced currying equivalence with constructive Boolean false-positive disjointness plus `f423_individually_unsound_jointly_sound` witness on `Fin 3`.
- **Verification completed:** `lake build` exits `0` (12 jobs, zero warnings); `AxiomAudit.lean` exits `0` across `141` declarations (`35` zero-axiom, `25` `[propext]`, `49` `[propext, Quot.sound]`, `32` `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` custom axioms). See `docs/verification_receipts.md`.
- **Deferred:** Companion offline Rust verification crate (`code/`) skipped per user directive (`skip rust code for now`).
- **Docs added:** `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `docs/coverage_ledger.md`, `docs/verification_receipts.md`.

