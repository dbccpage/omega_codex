# OWE-3095 · How clock error accumulates

A clock reading on a chain has a reference duration, a calibration and an error allowance on each edge. On these terms, the error over any interval is at most the sum of its edge allowances. Grouping adjacent edges leaves the signed error between the surviving endpoints exactly the same. This is a local result for the open queue entry in Omega revision `6308cc88446b147562e2e19c660a8c4175733ce9`. [Queue and source revision](https://github.com/dbccpage/omega_codex/blob/6308cc88446b147562e2e19c660a8c4175733ce9/dag/derivation_dag.json) · [Lean proof](CalibratedChain.lean)

## The calculation

Supply a finite chain, positive reference durations $d_i$, readings $r_i$, a common positive calibration $k$, and a nonnegative budget $b_i$ per edge. On each edge require $-b_i \leq k(r_{i+1}-r_i)-d_i \leq b_i$.

1. Write the signed discrepancy of an interval as $E(s,t)=k(r_t-r_s)-\sum_{s\leq i<t}d_i$. The empty interval has discrepancy zero.
2. Split at an intermediate reading $r_m$. Its two contributions cancel, so $E(s,t)=E(s,m)+E(m,t)$. Adding the two lower bounds and the two upper bounds proves $|E(s,t)|\leq\sum_{s\leq i<t} b_i$ by induction. The bound permits correlated errors of the same sign.
3. Replace each nonempty block by a single edge keeping both endpoint readings, the common calibration, the summed duration and the summed budget. The new edge meets its budget by step 2. Concatenating blocks proves the bound for every interval with retained endpoints. The empty chain keeps its zero budget.
4. Conversely, a proposed refinement must keep the same block duration, readings and calibration. If its edge budgets sum to at most the coarse budget in each block, every interval of whole blocks has identical signed discrepancy and a no-larger fine budget.

For example, the imported rational fixture has calibration 2, endpoint readings −2 and 5, and four edge discrepancies 1/2, −1/3, 1/4 and −1/5. The signed errors sum to **13/60**, within the total allowance of **77/60**. Grouping edges two at a time gives block budgets 5/6 and 9/20, with the same 13/60 discrepancy across both blocks. [Original fixture](https://github.com/dbccpage/omega_codex/blob/6308cc88446b147562e2e19c660a8c4175733ce9/code/rust/src/tfqm_import/engine/engine_measurement/src/finite_chain_clock.rs#L351)

## Checks and scope

`lean dag/derivations/08_succession/owe_3095/CalibratedChain.lean` passed on the pinned Lean 4.33.0. `telescope` gives the split identity, `interval_bound` gives the two-sided bound for any rational chain, and `concatenate` composes matching intervals. `coarsen_block` permits a larger coarse allowance. `block_intervals` proves both chains valid with ordered budgets, and `common_discrepancy` bounds the same signed value for both. The algebra in Lean works for any rational multiplier, in particular the positive calibration used by the clock. All six dependency queries report `propext`, `Classical.choice` and `Quot.sound`.

Five original Rust tests passed on the imported measurement source, Git blob `deaa7cd89d675142633dccf57aaa80e37415ca39`. They exercise all intervals of the four-edge fixture, nontrivial grouping, relaxed versus undersized budgets, malformed and forged data, the empty chain, and exact-duration representation. The replay used the source file as the library target of an isolated Cargo manifest with the repository versions of `num-bigint` (0.4.8), `num-rational` (0.4.2) and `num-traits` (0.2.19), then ran `cargo test --offline --lib`. This exercises the five tests in the source file even though its imported package disables its library test target.

The result takes the occurrence order, readings, calibration and reference durations as supplied. Selecting a physical clock, measuring its calibration and establishing that its readings meet the edge budgets require their own evidence. The open TSV keeps the published status and links this local proof separately.
