# DER-9800 to DER-9818: booked-phase registration

These nodes register the 18 booked-phase Lean modules kept in
[`../booked_phase/`](../booked_phase/llm.txt) (from the laptop research folder
`booked_phase_round0` at commit `87784a4`). The copies in
[`lean4/BookedPhase/`](../../../../fm/lean/Math/BookedPhase) are the same proofs under the
`BookedPhase.` namespace, so the bare names (`Equiv`, `Choi`, `AQEval`, ...) cannot clash with
other modules. The [standalone source project](../../../../lean4/DerivationSources/N10FiniteQmCore/BookedPhase/Lean) retains its original build scripts.

**Status: known results, verified.** The referees found the chain sound and found no new
mathematics. Booking size is linear rank or strength, the lower bounds are slice-rank criteria,
and the equivalence tests are the stabilizer/Choi test. What is new is only the checked chain
in core Lean 4.33. No node claims novelty.

## What changed in the copy

- `BookedPhase.lean` became `BookedPhase/Kernel.lean` (namespace `BookedPhase.Kernel`). Every other
  module `X` became `BookedPhase/X.lean` (namespace `BookedPhase.X`). Imports and `open`
  lines were rewritten to match.
- `CircEquiv.sq_nonneg'` was renamed `sq_nonneg_int`, because the receipt checker does not read
  primed theorem names. Its statement and proof are unchanged, and so is its one use in `ProjEquiv`.
- No statement or proof changed otherwise. Two `simp` linter warnings about unused arguments are
  kept as they were in the source.

## Nodes

| Node | Module | Headline theorems |
|---|---|---|
| DER-9800 | `BookedPhase.Kernel` | `branch_decomposition`, `bookedAQ_sound`, `kernel`, `kernel_wf` |
| DER-9801 | `BookedPhase.AQEval` | `eval_correct`, `steps_le`, `booked_exact` |
| DER-9802 | `BookedPhase.Clifford` | `run_eq_psVal`, `clifford_amplitude` |
| DER-9803 | `BookedPhase.Compare` | `ccz_class_iff` |
| DER-9804 | `BookedPhase.AffineBook` | `bookedEvalCQ_correct` |
| DER-9805 | `BookedPhase.CCZCompiler` | `ccz_amplitude`, `ccz_book_count` |
| DER-9806 | `BookedPhase.SupportAware` | `reduce_correct` |
| DER-9807 | `BookedPhase.Round6` | `e3_affine_k1`, `e3_coordinate_k2` |
| DER-9808 | `BookedPhase.LowerBound` | `lower_bound`, `local_aq_bound` |
| DER-9809 | `BookedPhase.MinTwoCCZ` | `twoCCZ_min` |
| DER-9810 | `BookedPhase.Invariance` | `booking_invariant` |
| DER-9811 | `BookedPhase.Equiv` | `equivAQ_correct` |
| DER-9812 | `BookedPhase.CircEquiv` | `equivCirc_correct` |
| DER-9813 | `BookedPhase.Choi` | `choiInner_correct` |
| DER-9814 | `BookedPhase.ProjEquiv` | `cs_equality`, `projEquiv_correct` |
| DER-9815 | `BookedPhase.Normalised` | `projEquivU_correct`, `hh_id_U`, `sh3_id_U`, `s_vs_id_U` |
| DER-9816 | `BookedPhase.ChoiCCZ` | `projEquivCCZ_correct`, `projEquivCCZU_correct` |
| DER-9817 | `BookedPhase.Unitarity` | `run_norm`, `choi_norm`, `equivOne_correct` |
| DER-9818 | `BookedPhase.Checked` (new) | `checkedEquivOne_invalid`, `checkedEquivOne_equivalent`, `malformed_ccz_invalid` |

The minimum in DER-9809 is stated for one task and cost: representing the two-CCZ phase mod 4
as a booked cubic presentation, compared over all such presentations, priced by the number of
booked forms. It is not a minimum CCZ count over all circuits for the same operator.

The equivalence theorems state exact Gaussian-integer proportionality with matching
normalisation. Reading them as equality of normalised complex maps up to a global phase uses the
usual complex-scalar interpretation, which is not formalised here.

## Checks

- Receipts: `*/lean.json` here, 385 theorems for the 18 copies plus those of `Checked`, every one with axioms within `propext` and
  `Quot.sound` (no `Classical.choice`, no `sorry`). Verify with
  `check_primitive_difference --module BookedPhase.<Name> --verify-receipt`.
- Rust replay: `code/rust/checks/checks_g07/tests/test_booked_phase.rs`. It covers the kernel branch
  decomposition and certificate, the Clifford+CCZ path sum against a brute-force run, one booking
  per CCZ, the two-term booking minimum, the run norm, and map equivalence fixtures.
- Statement mutations: `code/rust/checks/checks_g09/tests/test_booked_phase_mutations.rs`, one per
  module, run with `OMEGA_TEST_LEAN_MUTATIONS=1`.

## External review of PR #257

Jeremy posted an external review (request changes, no unsoundness found). Each finding and what
this change does about it:

1. **Build scripts not executable.** `build.sh` and `mklake.sh` are now mode 100755 in the git
   tree. Their contents and file receipts are unchanged. `test_booked_phase_retention` fails if the
   mode is lost.
2. **Equivalence procedures accept malformed circuits.** The procedures stay as they were, since
   their theorems are explicitly conditional on well-formedness. The new module
   `BookedPhase.Checked` (DER-9818) wraps `projEquivU`, `projEquivCCZU` and `equivOne`. Each
   wrapper validates both circuits first and returns a typed verdict (`invalid`, `equivalent` or
   `inequivalent`), and the theorems state exactly when each one is returned. `.CCZ 0 0 0` is
   refused (`malformed_ccz_invalid`).
3. **No fresh rebuild.** CI for this repository runs on the laptop only, with no hosted Actions. The kept folder was rebuilt
   there in place (`cd lean && bash build.sh`, Lean 4.33.0, under the shared build lock), and
   every one of its 385 theorems was put through `#print axioms`. The output is committed as
   [standalone_build/axioms.txt](standalone_build/axioms.txt): 385 of 385 within `propext` and
   `Quot.sound`. The registered copies also have their own source-bound receipts.
4. **Preservation is documentation only.** `code/rust/checks/checks_g09/tests/test_booked_phase_retention.rs`
   pins all 41 files of the kept folder by path and content hash, and the two script modes.
   Deleting or changing the folder, even together with its receipt rows, now fails a test.
   Changing that list is the reviewed migration that llm.txt describes.
5. **Reports cite evidence that is not here.** That evidence is historical and external, and it
   cannot be replayed from this repository. The finite-comparison counts in the round reports
   (for example the 16,807 circuit pairs) rest on it. Python never enters this repository, and the
   laptop folder `booked_phase_round0` no longer holds most of these files, because it was deleted
   and rebuilt on 2026-11-16. The missing dependencies, by name, are:
   - Python scripts: `python/enumerator.py`, `python/triage.py`, `python/clifford_check.py`,
     `python/minimal_k.py`, `python/width_check.py`, and the scout outputs `scouts/out_*`.
   - Run outputs: `report/enumerator_run.json`, `report/triage.json`, `report/clifford_check.json`,
     `report/width_check.json`, `report/astra_affine_blowup_check.txt`, `report/SHA256SUMS`.
   - Earlier Lean outputs: `report/lean_axioms.txt` and the `report/lean_output_*.txt` files for
     aq, clifford, compare, affinebook, lowerbound, equiv and circequiv. The fresh census in item 3
     replaces them for the Lean claims.
   - Earlier referee reports: `referees/astra_report.md`, `referees/astra_r2_report.md`,
     `referees/astra_r7_report.md`, `referees/fable_report.md`, `referees/sol_report.md`.

   The Lean theorems do not depend on any of these files.

## Still open

These gaps come from the source reports. There is no end-to-end bit-cost bound for the full
`2^k poly(N)` simulation, no deduplication of branches, and the affine pullback can cost `2^r`.
