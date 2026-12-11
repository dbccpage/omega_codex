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
