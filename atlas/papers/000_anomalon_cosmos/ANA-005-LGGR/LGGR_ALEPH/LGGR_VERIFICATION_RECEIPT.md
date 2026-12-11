# LGGR verification receipt (MUSE-001)

**AuthorityEffect:** None. Base commit 409c0936f06b174e10f0f8d6d0060e7fbccbe924.
Fetches from default branch; per-file revision unpinned (listing URLs
carried ref=409c0936). GitHub HTTP 429 hard stop hit twice; no retries.

## Lean slice
- File: fm/lean/Aleph/1.2.0.0.54.LggrCore.lean (address verified free in listing)
- Command: ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean <file>
  (repo pins v4.33.0, not installed locally — fence)
- Exit 0, no warnings. Init only, no sorry/admit.
- Axiom footprints: obstruction_blocks_factors — none; joint_factors —
  none; defect_trichotomy — none; postprocess_preserves — [propext];
  joint_obstruction_iff — [propext]; mass_eq_zero_iff — [propext].
  No Classical.choice, no Quot.sound.
- NOT run: lake build Aleph (no checkout; 709 files), check_import_boundary.py
  and build_aleph_dag.py (scripts unfetched). Module is self-contained
  Init-only, so boundary compliance is by construction, not by checker run.

## Python controls
- lggr_controls.py, Python 3.12.3, exact int/Fraction, exit 0,
  40 controls passed: collision/no-decoder, cancellation, joint rejection,
  trichotomy, invisible defect + no-recovery scaling, quotient zero vs
  nonzero repair distance (R3/R4 exact values), completion thread,
  prefix-vs-endpoint, hidden chord + priced optimum + census arithmetic,
  witness resolves / inadequate refinement fails / postprocessing.

## Not verified
Vol VI–VIII claims; Aleph existing-owner statement equivalence; deposited
Lean/Python in ANA-005 (inventoried, not built/run); analytic theorems.

## MUSE-002 update (head 8577a320)
- Owner reconciliation against ten fetched modules; LggrCore duplicate-owner
  proposal withdrawn (see LGGR_RECONCILIATION_MUSE002.md).
- Controls rewritten: 61 passed, exit 0 (50 CONSTRUCTION, 8 EXHAUSTIVE,
  3 ARITHMETIC). Muse002Correspondence.lean: 5 lemmas, Init-only,
  axiom-free, Lean 4.35.0 standalone exit 0.
- CI run for this head was cancelled (import-boundary step succeeded,
  aggregation failed, most jobs skipped): not integration verification.

## MUSE-003 update (final reconciliation)
- Fetched: 0.0.0.0.1.Relation.lean, 0.0.0.0.6.TeachingInterface.lean
  (`Sameness R := R → Prop`, line 23; `Comparison X R := X → X → R`),
  1.1.0.0.21.EvaluatorGluingDefect.lean, 1.1.0.0.97.LggrIDecomposition.lean,
  LGGR V manuscript (Theorem 3). Base 409c0936.
- Muse003Criterion.lean (this directory): Init-only, no imports, Lean
  4.35.0 standalone exit 0 (deprecation warnings only, if_pos/if_neg).
  12 declarations checked by #print axioms: 10 axiom-free;
  universal_zero_defect_factors and mass_eq_zero_iff_of_boolean depend on
  [propext, Quot.sound] only. No sorry, no Classical.choice.
  DER-14703 instantiation is CONDITIONAL: DyadicThreadTopologyPrices
  imports FiniteToContinuum.DyadicDualThreads and does not compile
  standalone here, so `thirdThread_prefix_indistinguishable`,
  `not_isIntegerThread_thirdThread`, and `Thread.ext` enter as named
  hypotheses. The order-theoretic closure (preorder, GLB, no least
  attainable criterion) is kernel-checked; discharging the hypotheses
  against the canonical module is owed.
- Controls: 63 passed, exit 0 (49 CONSTRUCTION, 9 EXHAUSTIVE,
  5 ARITHMETIC). Three-patch rebuilt source-faithfully (LGGR V Thm 3:
  s(u_i)=λe_i, q_i deletes coordinate i); MUSE-002 version subtracted
  overlaps from themselves — corrected, with positive-detection controls
  an always-zero checker fails. Reclassified: R3/R4 squared-norm
  identities are finite substitution (ARITHMETIC), not universal
  optimality; priced policy search is exhaustive over fixed read
  sequences of length ≤2 only, not arbitrary adaptive policies;
  Muse003Criterion restatements of Factors/Sameness are source-equivalent
  local restatements, not imported correspondence theorems.
- NOT run: repo-pinned Lean 4.33.0 (unavailable locally), lake build,
  import-boundary checker (script not fetched/run). Standalone 4.35.0
  compilation is not repository integration verification.
