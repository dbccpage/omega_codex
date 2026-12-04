# OWE-3095 · How clock error accumulates

A clock reading on a chain has a reference duration, a calibration and an error allowance on each edge. On these terms, the error over any interval is at most the sum of its edge allowances. Grouping adjacent edges leaves the signed error between the surviving endpoints exactly the same. This is a local result for the open queue entry in Omega revision `6308cc88446b147562e2e19c660a8c4175733ce9`. [Queue and source revision](https://github.com/dbccpage/omega_codex/blob/6308cc88446b147562e2e19c660a8c4175733ce9/dag/derivation_dag.json) · [Lean proof](../../../../lean4/Owe3095/CalibratedChain.lean)

## The calculation

Supply a finite chain, positive reference durations $d_i$, readings $r_i$, a common positive calibration $k$, and a nonnegative budget $b_i$ per edge. On each edge require $-b_i \leq k(r_{i+1}-r_i)-d_i \leq b_i$.

1. Write the signed discrepancy of an interval as $E(s,t)=k(r_t-r_s)-\sum_{s\leq i<t}d_i$. The empty interval has discrepancy zero.
2. Split at an intermediate reading $r_m$. Its two contributions cancel, so $E(s,t)=E(s,m)+E(m,t)$. Adding the two lower bounds and the two upper bounds proves $|E(s,t)|\leq\sum_{s\leq i<t} b_i$ by induction. The bound permits correlated errors of the same sign.
3. Replace each nonempty block by a single edge keeping both endpoint readings, the common calibration, the summed duration and the summed budget. The new edge meets its budget by step 2. Concatenating blocks proves the bound for every interval with retained endpoints. The empty chain keeps its zero budget.
4. Conversely, a proposed refinement must keep the same block duration, readings and calibration. If its edge budgets sum to at most the coarse budget in each block, every interval of whole blocks has identical signed discrepancy and a no-larger fine budget.

For example, the imported rational fixture has calibration 2, endpoint readings −2 and 5, and four edge discrepancies 1/2, −1/3, 1/4 and −1/5. The signed errors sum to **13/60**, within the total allowance of **77/60**. Grouping edges two at a time gives block budgets 5/6 and 9/20, with the same 13/60 discrepancy across both blocks. [Original fixture](https://github.com/dbccpage/omega_codex/blob/6308cc88446b147562e2e19c660a8c4175733ce9/code/rust/src/tfqm_import/engine/engine_measurement/src/finite_chain_clock.rs#L351)

## Checks and scope

`lean fm/lean/Math/Owe3095/CalibratedChain.lean` passed on the pinned Lean 4.33.0. `telescope` gives the split identity, `interval_bound` gives the two-sided bound for any rational chain, and `concatenate` composes matching intervals. `coarsen_block` permits a larger coarse allowance. `block_intervals` proves both chains valid with ordered budgets, and `common_discrepancy` bounds the same signed value for both. The algebra in Lean works for any rational multiplier, in particular the positive calibration used by the clock. All six dependency queries report `propext`, `Classical.choice` and `Quot.sound`.

Five original Rust tests passed on the imported measurement source, Git blob `deaa7cd89d675142633dccf57aaa80e37415ca39`. They exercise all intervals of the four-edge fixture, nontrivial grouping, relaxed versus undersized budgets, malformed and forged data, the empty chain, and exact-duration representation. The replay used the source file as the library target of an isolated Cargo manifest with the repository versions of `num-bigint` (0.4.8), `num-rational` (0.4.2) and `num-traits` (0.2.19), then ran `cargo test --offline --lib`. This exercises the five tests in the source file even though its imported package disables its library test target.

The result takes the occurrence order, readings, calibration and reference durations as supplied. Selecting a physical clock, measuring its calibration and establishing that its readings meet the edge budgets require their own evidence. The open TSV keeps the published status and links this local proof separately.

## Registration on main

**Disposition.** DER-16813 discharges the published mathematical claim for a supplied calibrated finite chain. It includes every pair of ordered indices on the same trace and every pair of retained indices of a proposed refinement. The axiom census distinguishes the ordered-scale theorem accepted for registration from the native rational replay. [Published obligation at the packet revision](https://github.com/dbccpage/omega_codex/blob/6308cc88446b147562e2e19c660a8c4175733ce9/dag/derivation_dag.json) · [Registered Lean receipt](indexed_lean_receipt.json) · [Review and replay receipt](review_receipt.json)

## The bound and the surviving endpoints

Fix readings r₀,…,rₙ, a common calibration κ, positive reference durations dᵢ and edge allowances bᵢ. Supply a two-sided edge bound on κ(rᵢ₊₁−rᵢ)−dᵢ. On an interval [s,t], the intermediate readings cancel in the sum of the signed errors. Adding the lower bounds and the upper bounds gives

$$
-\sum_{i=s}^{t-1}b_i\ \le\ \kappa(r_t-r_s)-\sum_{i=s}^{t-1}d_i
\ \le\ \sum_{i=s}^{t-1}b_i.
$$

The empty interval has zero duration, discrepancy and allowance. The calculation allows error signs to agree. For example, at κ = 1, readings 0, 2, 4, reference durations 1, 1 and allowances 1, 1, the whole-interval discrepancy is 2 and attains the summed allowance.

| Published clause | Checked statement |
| --- | --- |
| Every interval of a finite trace | `Trace.every_interval` takes an actual trace of n edges and s ≤ t in `Fin (n+1)`. The sums select exactly its edges from s up to t. |
| Endpoint-preserving coarsening | `Partition` supplies strictly increasing cuts containing the first and last readings. `Trace.coarsen` constructs a valid coarse trace with those readings and the actual block durations. Set each coarse allowance to the block sum, or supply a larger one. Strict positivity of a sum of positive durations is used here. |
| Refinement preserves signed error | `Trace.refinement_intervals` compares two traces at the **same** κ. Matching readings and block durations give equality of the two signed discrepancies on every retained interval. Blockwise budget domination gives fine allowance ≤ coarse allowance there. Changing durations while keeping endpoints does change the discrepancy. |

The formal proof only needs the listed additive, order and left-distributive laws. Its stronger quantification over κ includes the positive calibration in the obligation. The fixture and the native specialization use exact rationals. The measurements supplying a physical chain, units, calibration and edge evidence lie outside this mathematical result. [Arithmetic laws and induction](../../../../lean4/Owe3095/ClockCore.lean) · [Indexed trace and partition proofs](../../../../lean4/Owe3095/IndexedIntervals.lean)

## What the axiom reports say

The packet's six native-`Rat` theorem queries each report `propext`, `Classical.choice` and `Quot.sound`. We restated each *proposition* as a value of type `Prop` with no proof of that proposition included. All six still report the same three dependencies. The pinned definitions of `Rat.add`, `Rat.sub` and `Rat.mul` already carry those dependencies. This accounts for a dependency present even before the packet's arithmetic tactics run. [Original packet source](../../../../lean4/Owe3095/CalibratedChain.lean) · [Statement-only probes and rational specialization](../../../../lean4/Owe3095/RationalAudit.lean)

All six ordered-scale core queries report no axioms. The repository checker independently enumerated 11 theorem declarations in the indexed module, checked auxiliary declarations, and bound the module and its core import by SHA-256. Its allowed set is `{propext, Quot.sound}`. The registered result therefore also covers an instance whose native rational implementation carries a different dependency census. [Indexed receipt](indexed_lean_receipt.json)

The five original Rust tests now run as a named workspace target against the imported source. Their cases include all subintervals of a rational trace, block refinements, undersized budgets, invalid cuts, forged interval data and the empty trace. On the four-edge fixture the signed discrepancy is 13/60 and the budget is 77/60. These runs check the executable implementation. The universal bounds come from the Lean proofs. [Rust implementation and tests](../../../../code/rust/src/tfqm_import/engine/engine_measurement/src/finite_chain_clock.rs)

## Replay from the repository root

```sh
lake -f dag/derivations/08_succession/owe_3095/lakefile.toml build Owe3095.IndexedIntervals
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Owe3095.IndexedIntervals --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test finite_chain_clock
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
```

The Lean source in the upload matches the SHA-256 in the review receipt.

The review receipt records the provisional identifier DER-16376 from its original checkout. The registered clock result on main is DER-16813.
