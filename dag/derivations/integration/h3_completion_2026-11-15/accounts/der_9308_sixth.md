# DER-9308

Sixth-seed discharge for the one-change merged loop. The omega node today is OWE-5005 only.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/sixth/claim_ledger.md` (D8, R14), `lean4/Sixth/Cost.lean` (`lostA6`, `costA6`, `costA5`, `fifth_potential_fails`), `code/sixth/cost.py` (`lost`, `cost` with `bra` false).

The Lean module is `fm/lean/WitnessedDifference/H3DischargeSixth.lean`. It imports nothing. The Rust walk is `code/rust/checks/checks_g10/src/h3_discharge_sixth.rs`. The caller is `code/rust/checks/checks_g10/tests/h3_discharge_sixth.rs`. `lib.rs` was not changed, so that caller is not a cargo target.

Assumption: the carrier counts the four pairs on terms `0` and `1`, names kept, `bra` not given. Identification uses `u < v` and writes the survivor as `u`. The unchosen identification is not read. D19 is not decided against the fifth seed.

Homed here:
- One sixth change, identifying `0` with `1` on `givenA`, reaches `loopState 1`. Zero changes do not. `one_change_reaches_loopState`.
- On that state the fifth potential is `6` and the sixth cost is `4`. The one-change bound is `1`. `6` is not `1`, and `cost5 (loopState 1) ≤ cost5 givenA + 1` does not hold. `fifth_potential_differs_on_loop`.
- Swapping the concrete names `0` and `1` on `givenA` keeps `cost6`. `swap_names_preserves_cost6`.

Lower bound. Task: reach `loopState 1` (one term, both names on it, loop count `1`) from `givenA` (two terms, pair `(0, 1)` once, names apart). Comparison class: `Reach givenA (loopState 1) n` by the four sixth changes (add a term, add an assertion, remove an asserted pair, identify `u < v`). Cost measure: the number of changes `n`. The bound is `1`, attained by that identification.

`sixth_merged_loop_gap` returns the walked step count, the fifth potential on the reached state, and whether that potential differs from the sixth cost and from the step count.

Checks. Lean 4.33.0 on `fm/lean/WitnessedDifference/H3DischargeSixth.lean`, exit 0. The profile toolchain directory has no v4.33.0 folder; the binary used is the repo elan copy of Lean 4.33.0. `rustc --edition 2021 --test` on the src file, exit 0; the one test passed.

Axioms. No axioms for `one_le_succ`, `Reach.zero_eq`, `reach_one`, `not_reach_zero`, `one_change_reaches_loopState`, `fifth_potential_differs_on_loop`, or `swap_names_preserves_cost6`.

full_recovery_honest: no

The gap clause "The rest of Sixth has no live home" stays open. Paper rows with no home in this discharge:

- D1 beyond the one identification of the given names
- D2
- D3
- D4
- D5
- D6
- D7
- D8 beyond the one-term costs, the one-change length, and the failed fifth-potential inequality on `loopState 1`
- D9
- D10
- D11 beyond the one swap of names `0` and `1` on `givenA`
- D12
- D13
- D14
- D15
- D16
- D17
- D18
- D19, left open and not decided against the fifth seed
- O2, O3, O5, O6, O7
- O1 stays closed by the fourth seed in the ledger and is not re-homed here; O4 stays without object
- K rows, N rows, and R rows other than the R14 inequality on this one state

## Close

The seed row is recovery=partial. On one identification the two readings assign loop multiplicities 2 and 1, and they agree when the second multiplicity is absent. A formula for every unchosen identification is not stated.
