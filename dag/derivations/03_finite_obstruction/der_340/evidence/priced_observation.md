# Priced observation: Lean for GEN-WDP-47 (Codex slice C)

AuthorityEffect: None. Ticket OBL-03, decision CODEX-C (option A) and slice agreement
CODEX-C-SLICE. Jeremy agreed the slice on 2026-11-10 ("I agree to whatever you think is
right"), which this slice takes as agreement to the recommended answers to its three
questions (below).

Module: [`fm/lean/Math/InformationTheory/PricedObservation.lean`](../../../../../lean4/PricedObservation.lean), namespace
`OmegaCodex.PricedObservation`. No imports; core Lean v4.33.0; no Mathlib.
Receipt: [`priced_observation_verification.json`](../../../../../dag/derivations/03_finite_obstruction/lean_receipts/priced_observation_verification.json).
Statement digests: [`priced_observation_statement_digests.json`](../../../../../docs/priced_observation_statement_digests.json).
Mutations: [`code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs`](../../../../../code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs).

The module has 154 declarations, 99 of them theorems. Their axioms are within
`{propext, Quot.sound}`: 17 theorems use none, 29 use `propext` only, and 53 use both.
Nothing uses `Classical.choice`, `sorry` or `native_decide`.

## Source

Read-only, omega_codex `2362584` (unchanged on main `a1d892f`):

- `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md`,
  section 14.6, GEN-WDP-47 at line 4733;
- `.../witnessed_difference_programme/docs/01_substantiated/minimum_cost_sufficient_observation.md`,
  COST-D01, COST-P01, COST-P02, COST-P04, COST-E01 and the Fano fixture of COST-P03.

The bridge register classes GEN-WDP-47 as proved in prose with no Lean. This slice adds Lean
for the parts listed below; it does not change the section's text or status.

## Decisions on the slice's questions

| question | answer used | where it shows |
|---|---|---|
| Q1. Nat after scaling, or an explicit rational structure? | Nat numerators over an explicit common denominator. `Instance.den` is a field; the rational price of `i` is `price i / den`. | `Instance`, T0 |
| Q2. Return the strategy as data? | Yes. `optimalTree C` is a `Tree`, `optimalStrategy` maps each report value to one, and `bellmanTable` lists `(C, V C, pick C)` rows. | T5, T6 |
| Q3. OBL-04's family F | Unchanged here: n ≤ 3 states, m ≤ 3 instruments, binary outcomes, prices in {1, 2, 3}. The model is general; OBL-04 evaluates it. | not in this slice |

## Representation (admissions)

| source assumption | Lean |
|---|---|
| A1 finite `X`, `I` | states `Fin n`, instruments `Fin k` |
| A2 supplied `p`, `q`, `m_i` | fields `report`, `question`, `meas` |
| A3 positive exact rational prices | `price : Fin k → Nat` over `den`; positivity is `Instance.Admissible`, used only by T0's argmin statements (as `0 < c`) |
| A4 outcome equality is label equality | outcome types carry `DecidableEq`; one outcome type `M` for all instruments |
| A5 reference caps | none in Lean; the caps belong to the Rust reference |
| A6 worst case, not expected | `wc t C` = maximum over `x ∈ C` of the price paid along `x`'s path |
| A7 measurements leave the state unchanged | `pathCost` evaluates every measurement at the same state |
| A8 a fixed suite costs the sum of its prices | `cost S` sums each member once (`members S`) |

Further choices: a subset `C` is a list of states; an unordered pair `{x, y}` is read as the
ordered pair `x y` (both orders hold or fail together); an adaptive strategy is a decision
tree `Tree k M` whose `ask i f` continues with `f a` on outcome `a`. A tree is `Correct` on
`C` when at every leaf the remaining states share one answer. Trees may ask non-splitting
or repeated measurements; they are in the comparison class of T4.

## Results

Task, comparison class and cost measure, as the AGENTS.md rule asks: for the fixed problem,
the task is sufficiency, the class is all subsets of the shelf, the measure is summed price.
For the adaptive problem, the task is a correct decision tree on `C` (after the free report,
on each report fiber), the class is all trees `Tree k M`, the measure is worst-case path price.

| id | statement | Lean | status |
|---|---|---|---|
| T0 | Scaling prices and denominator by `c` scales every suite cost, `fixedOpt`, `V`, path and worst-case costs, `adaptiveOpt` and strategy costs by `c`; for `c > 0` it keeps the order and ties of suite costs, the cheapest suites, the cheapest strategies and the returned strategy itself. Two presentations of the same rational prices (`price₁ i · den₂ = price₂ i · den₁`) give the same rational optima, the same cheapest suites and the same returned strategy. | `cost_scale`, `fixedOpt_scale`, `V_scale`, `wc_scale`, `adaptiveOpt_scale`, `strategyCost_scale`, `cost_le_scale_iff`, `optimalSuite_scale`, `optimalStrategy_scale`, `pick_scale`, `optimalTree_scale`, `same_rational_prices` | proved |
| T1 | `S` is sufficient iff it meets `E_u` for every unresolved pair. | `sufficient_iff_hits`; executable check `sufficientB_iff` | proved |
| T2 | No suite is sufficient iff some unresolved pair has empty `E_u`. | `fixed_infeasible_iff`, `badPair_iff_separators_nil` | proved |
| T3 | Every branch of a splitting measurement is strictly shorter; the fuelled recursion is fuel-independent from `|C|` on; `V` satisfies the section's Bellman equation; any solution of that equation is `V`. | `branch_shorter`, `Vf_stable`, `V_bellman`, `bellman_unique` | proved |
| T4 | Every tree correct on `C` has worst-case price at least `V(C)`. Prices may be zero. | `V_le_wc` | proved |
| T5 | If `V(C)` is finite, the tree that asks the first minimizing measurement at each node is correct on `C` and costs exactly `V(C)`. So `V(C)` is the minimum over correct trees, and `V(C) = ∞` iff no tree is correct. | `optimalTree_spec`, `V_eq_fin_iff`, `V_eq_inf_iff`, `pick_spec` | proved |
| T6 | `adaptiveOpt = max_{x} V(fiber x)` is the optimum over correct report-first strategies, is `0` for `n = 0`, and is at most `fixedOpt` in `Nat ∪ {∞}`. | `adaptiveOpt_spec`, `adaptiveOpt_le`, `optimalStrategy_spec`, `adaptiveOpt_empty`, `adaptiveOpt_le_fixedOpt` | proved |
| T7 | Adaptive feasibility (`adaptiveOpt ≠ ∞`) iff fixed feasibility iff no pair with equal report, different answers and equal outcomes under every measurement. A correct report-first strategy exists iff there is no such pair. | `feasibility_iff`, `strategy_exists_iff`, `correct_confuses` | proved |
| fixed table | `fixedOpt` (the minimum of the complete subset table) equals `v` iff some sufficient suite costs `v` and none costs less; it is `∞` iff no suite is sufficient. | `fixedOpt_spec`, `fixedOpt_le`, `fixedOpt_attained`, `fixedOpt_eq_inf_iff`, `fixedTable_complete` | proved |
| Bellman table | Every sublist of the states has a row `(C, V C, pick C)`; a chosen measurement is a minimizing option. | `bellmanTable_complete`, `pick_spec` | proved |

### Named witnesses (by `decide` on the model)

| instance | facts | Lean |
|---|---|---|
| Section 14.6 four states: constant `p`, distinct answers, `A=(0,0,1,1)`, `B=(0,1,0,0)`, `C=(0,0,0,1)`, prices `1,3,3` | fixed optimum 7, adaptive optimum 4, the optimal strategy asks `A` first | `Witness.fourState_fixed`, `Witness.fourState_adaptive`, `Witness.fourState_first` |
| Fano covering through the COST-P01 set-cover realization (state `*` plus seven points; seven lines of price 1) | integer fixed optimum 3 | `Witness.fano_fixed` |
| COST-E01 submitted table, row `A=(0,1,0,1,0,0,1,1)` (negative fixture) | states 1 and 5 form a bad pair; fixed and adaptive optima are both `∞` | `Witness.submitted_badPair`, `Witness.submitted_infeasible` |

## Differences from the source

- The source minimizes over splitting measurements; the Lean minimum ranges over the whole
  shelf with non-splitting options valued `∞`. The two minima are equal by definition of `∞`
  as the identity of `min`.
- Ties: `pick` takes the first minimizing instrument in shelf order, the least index, as the
  Rust reference does. Resolved and infeasible rows return `none`, including resolved
  rows with zero-priced measurements. The fixed table lists subsets in `subsets` order, not mask order;
  `fixedOpt` is a value, and no fixed tie-break is claimed.
- The source's prices are positive rationals. Here they are numerators over `den`; T1–T7
  hold for any natural prices, including zero, and T0 needs only `c > 0`.
- "Stopping early on constant `q`" in the proof of `C_adaptive ≤ C_fixed` is not needed: the
  sequential tree asks every member of the suite and is already correct.

## Not attempted, or open

- The report-monotonicity remark at the end of section 14.6 (refining `p` can only lower
  either optimum): not attempted, as the slice proposal said.
- COST-P03's LP and packing bounds, including the Fano fractional optimum `7/3`: not
  attempted. Only the Fano integer optimum 3 is checked.
- COST-P05 (approximate decoding) and the COST-P01 set-cover reduction in general: not
  attempted (the Fano witness uses one instance of the reduction).
- The caps A5 and any complexity statement: out of scope. This is exact bounded
  computation; it is not a polynomial-time algorithm, instrument physics or permission to buy
  or use the selected observations.
- Correspondence with `omega_wdp::observation_cost` (Rust) is OBL-04, not this slice.
- No derivation DAG node is added for this module in this slice; registering it with the DAG,
  test-gap catalog and tripartite audit is a separate bounded change.

## Checks run

All in a Linux cloud session with Lean `4.33.0` (commit `d8b18978322de05a8f3dba51ef03cf5461676c17`)
from the release tarball:

```text
lake build PricedObservation
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module PricedObservation --verify-receipt
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_priced_observation_mutations
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --bin priced_observation_digests -- --check
cargo test --offline --manifest-path code/rust/Cargo.toml --workspace
```

The receipt check verified 99 theorems; all 19 statement mutations failed to compile and the
original compiled; the digest table matched 154 declarations; the full unit suite ran 546
tests with 67 skipped (the gated Lean-mutation suites) and no failures.

### Review repair, 2026-11-10

The original `pick` searched for an option equal to `V(C)` even when `V(C)` was
infinite. For `Witness.submittedInfeasible` on indices `[0, 4]`, it returned
`some 0` although that measurement does not split the pair. It also returned an
action on an already-resolved set when a zero-priced measurement split that set.
The Bellman table now records `none` for both kinds of row, as required by the
source's terminal and infeasible certificate cases. A feasible, unresolved
zero-cost problem still returns its minimizing measurement.

The repair adjusts `pick` and the affected proofs without changing any of the 99
theorem statements or their axiom dependencies. The source-bound receipt and
statement-digest table were regenerated; only the `pick` declaration digest
changed. Local Windows checks passed the pinned Lean build, all 99 theorem receipt
checks, all 154 declaration digests, and 21 statement mutations. Three independent
boundary examples check an unresolved free measurement, a resolved free
measurement, and the documented infeasible pair. The latter two examples fail
by `decide` on the original source and pass on the repaired source.
