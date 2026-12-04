# DER-9320

Nineteenth discharge. The Lean module is `fm/lean/WitnessedDifference/H3DischargeNineteenth.lean`. The Rust source is `code/rust/checks/checks_g10/src/h3_discharge_nineteenth.rs`. The Rust test is `code/rust/checks/checks_g10/tests/h3_discharge_nineteenth.rs`.

`side_partial_eq` is the image of the three-term state with pair `(0, 2)` under the rewrite that writes `1` for `0`. The image has three terms and pair `(1, 2)`. `rewrite_keeps_three` is that image's term count, `n = 3`.

The Rust source and the integration test call `nineteenth_one_pair_census_bound3_rounds12`. That call is the live home of the census. Inside the called function, `anchored_arb.partial == 68` is `broad.depth.len()`, not a closed form. This discharge does not replace that length by a closed form.

full_recovery_honest: yes

Open clauses: none. A closed form for the census length is outside this discharge.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Lower bound. Task: reach one term from a three-term state that carries the pair `0 r 2`. Comparison class: the one-pair rewrite that writes `1` for `0` in that pair. Cost measure: the term count `n`. The image keeps `n = 3`.
