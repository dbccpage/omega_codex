# DER-9319

Eighteenth discharge. The Lean module is `fm/lean/WitnessedDifference/H3DischargeEighteenth.lean`. The Rust source is `code/rust/checks/checks_g10/src/h3_discharge_eighteenth.rs`. The Rust test is `code/rust/checks/checks_g10/tests/h3_discharge_eighteenth.rs`.

`letter_supply(3, 1, 25)` is `falling_product(25, 3) / 1`. The body multiplies `letters - offset` for `offset` in `0 .. n`. The same arithmetic was run on its own and returned 13800. The integration test calls `h3_close_seventeen_family::letter_supply` and checks that return value. The figure is the value of this function. It is not a Lean equation.

Orbit times stabilizer at term bound `n = 2`. The source and the test call `orbit_and_aut` on every mask at that bound, bare and named, and on `given(false, true)`. For that start the returned pair is orbit 2 and stabilizer 1, and the product is `fact(2)`. Lean `orbit_times_stab_on_two` enumerates the two permutations of a two-element set. The orbit of `(0, 1)` is `[(0, 1), (1, 0)]`. The stabilizer is `[id]`. The product of those lengths is the length of the permutation list.

Named round for one state: remove `(0, 1)` from the anchored start, names `(0, 1)`, `bra` false. The path is that removal. `bfsRound 3` of the image equals `costAnchored` on the same state. The Rust test calls `explore_written`, `bfs`, and `cost_anchored` and checks the written round against that cost. The walk's term bound is 3. This state is in the first round.

full_recovery_honest: yes

Open clauses: none.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Lower bound. Task: place a second letter past any bound, count the writings of one non-symmetric state under the two permutations, and reach the cleared state from the anchored start. Comparison class: injections of two name-places into `Nat`; the list `[id, swap]`; the one-step images of the anchored start at term bound 3. Cost measure: the second letter against the bound; the product of orbit length and stabilizer length against the number of permutations; the BFS round against `n + m - givenSize + 2 * destroyed`.
