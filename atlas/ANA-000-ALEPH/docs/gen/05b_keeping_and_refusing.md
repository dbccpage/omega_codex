# A notebook, a doorkeeper, and the price of looking

> After this page you can picture a notebook where every new fact must pass a doorkeeper in order, where the path to the present page can be replayed, where some requests are refused by rule, and where each look at the world has a price.

## The toy
Take a notebook and a pencil. A friend plays the doorkeeper. You may only write on a page by handing the doorkeeper a card, and the doorkeeper checks a short rulebook before anything is written. Cards say things like "new item", "new kind of fact with one blank", or "this kind of fact holds for item 3". The doorkeeper never rubs anything out. Beside the notebook is a one-line memory strip with a single tick box, to hold one mark through idle turns. Where the toy stops matching: the project's notebook is not a fixed number of lines, it grows with each accepted card. Only the memory strip is a fixed small size. Nobody here is a person. The "doorkeeper" is a rule that either gives a next page or gives none.

## Play with it
1. **Admit in order.** Start with a blank notebook. Hand over "new item", "new item", then "new fact kind with one blank", then "that kind holds for item 0". All four pass. You now have two items, one fact kind, one fact.
2. **Hand over the wrong order.** Give "that kind holds for item 0" before the kind exists. Refused. Give "new fact kind with zero blanks": refused. Give "that kind holds for item 2" when only items 0 and 1 exist: refused. Refused means there is no next page at all.
3. **Repeat a fact.** Hand over "that kind holds for item 0" again. The doorkeeper accepts. The page is unchanged, but your list of cards is one longer and the bill is one higher. The obvious guess "a request that changes nothing was refused" is wrong: accepting and changing nothing is different from refusing.
4. **Replay.** Wipe a copy of the notebook to blank. Hand over exactly your card list in order. You land on the same page. A list that was refused at some card has no successful replay.
5. **Try to go backwards.** Try to build a list of cards that lets you remove a fact, or return to an earlier page after changing it. You cannot. Every card either leaves the page the same or makes the notebook bigger.
6. **Five ways to treat a duplicate.** Hand over an item that is already there. The doorkeeper can (a) say nothing, (b) pin a note outside the notebook, (c) add one to a "refusals" tally inside it, (d) write a brand new item, (e) write a brand new item and tag it. Compare notebooks. (a) and (b) give the same page. (c) changes the page without adding an item. (d) and (e) add an item, but only (e) leaves a tag.
7. **Price the looks, and test the memory strip.** Four unknown boxes need telling apart. Three windows cost 1, 3 and 3. Window A splits {0,1} from {2,3}. Window B is the only one that splits 0 from 1. Window C is the only one that splits 2 from 3. Buying all three in advance costs 7. Looking at A first, then deciding, costs at most 4. For the strip: a rule that flips the tick on every idle turn passes a one-turn test but gives different readings after one and after two idle turns.

## What you just noticed
Each card is an **admission**: it either gives a next page or is **refused**. A history of cards that you can run again from blank is a **replay**. The notebook obeys **keep or grow**: a page stays or gets strictly bigger. A tick that survives idle turns is **retention**. A look with a price is a **priced observation**. A plan fixed in advance (a **fixed suite**) can cost more than a plan that adapts to what each look shows.

## What the project actually establishes
| Plain statement | Status | Where |
|---|---|---|
| The partial replay equals the project's own list-of-moves function. | PROVED: `replay_eq_applyDelta` | `fm/lean/Studies/AdmissionReplay.lean` |
| A list reaches a page exactly when a typed history with those events exists. | PROVED: `accepted_iff_history` | same |
| A list is refused exactly when no successful history exists. | PROVED: `refusal_iff_no_history` | same |
| A repeated fact is accepted and unchanged; a bad fact is refused. | PROVED: `accepted_idle_not_refusal` | same |
| Composing histories adds event prices (any supplied natural-number prices). | PROVED: `composed_cost` | same |
| Wrong order and malformed admissions refuse. | PROVED: `invalid_order_refuses`, `malformed_refuses` | same |
| Each accepted card keeps the page or strictly raises its size measure; no accepted list returns to a changed earlier page. | PROVED: `applyItem4_keep_or_grow`, `applyDelta4_cycle_eq`, `properStep4_no_return` | `fm/lean/Studies/AdmissionAcyclicity.lean` |
| No accepted card list removes a fact; no list maps one left-fact page to the other. | PROVED: `applyDelta4_retains_instance`, `no_admission_reversal4` | same |
| On a duplicate, "silent" equals "meta marker"; "fact" changes state but not the item list; the reify modes add an item; the tag separates the two reify modes. | PROVED: `silent_eq_metaMarker`, `fact_state_changes_on_dup`, `reifyUntagged_grows_carrier_on_dup`, `tag_separates_reified_modes` | `fm/lean/RetentionAndRefusal.lean` |
| Of the 1024 tiny memory rules in the finite setup, 16 pass the two-step retention test and 4 are drift-free and symmetric; one idle-flip rule passes one step but flips later. | PROVED: `oq03_retaining_count_eq_16`, `oq03_drift_free_symmetric_count_eq_4`, `rt02_idle_drift_flips_on_two_steps` | same |
| Every correct decision tree costs at least V(C) in the worst case; a tree attaining it exists when V(C) is finite. | PROVED: `V_le_wc`, `optimalTree_spec` | `fm/lean/Math/InformationTheory/PricedObservation.lean` |
| Four-state example: fixed optimum 7, adaptive optimum 4, ask A first. | PROVED: `fourState_fixed`, `fourState_adaptive`, `fourState_first` | same |
| Adaptive cost never exceeds fixed cost. | PROVED: `adaptiveOpt_le_fixedOpt` | same |
| Guarded refinement commutes with projection at zero admission and retention cost, in a simplified model. | PROVED, with the status DERIVED_CONDITIONALLY in the graph: `rt12_guarded_refinement_commutes_at_zero_adm_ret_cost` (DER-12) | `fm/lean/RetentionAndRefusal.lean` |
| The bridge from the prose guard to the pinned legacy world, in full generality. | OWED: OWE-12 | `dag/derivation_dag.json` |
| Matching the Lean priced model to the Rust reference engine. | OWED: written as OBL-04 in `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md`, no graph node; the module has no DAG node yet | `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md` |
| Move set, step-history rules and retention bit are taken as given. | ADMITTED: `M3_step_history_dynamics`, `S4_retention_state_bit`, `S5_additive_cost_target` (listed in the graph) | `dag/derivation_dag.json` |

The pricing statements, with task, class and measure. Fixed problem: the task is a sufficient set of windows, the class is all subsets of the shelf, the measure is summed price. Adaptive problem: the task is a correct decision tree, the class is all such trees, the measure is the worst-case price along a path.

## What this does not say
- "Refused" here is a property of a specified transition: the rule gives no next page. No one was turned away, and nothing was decided or witnessed. The report says requirements are supplied at the start and no endogenous demand or Rust engine correspondence is claimed (`dag/derivations/06_wdp/route/2026-11-06-admission-replay-report.md`).
- A duplicate that is accepted and one that is refused look alike if you only compare pages. They differ by their outcome and their history.
- The "minimum" in priced observation holds for the stated model: finite states, supplied prices, binary outcomes, and looks that do not disturb the state (admission A7). It is exact bounded computation. It is not instrument physics, not a speed claim, and not permission to buy or use any look.
- Retention here is a small table count (16 of 1024 under a fixed test), not a statement about real memories.
- Keep or grow is a statement about the three allowed cards and this size measure. It is not about time or the world.
- The report's checks (a Python oracle on 365 cases, 97 accepted and 268 refused) are the report's account. They were not rerun for this page.

## Try this next
- Make a card list that changes nothing and costs three. Hint: a repeated fact. Then compare its price to the unique two-card response.
- Change the window prices to 1, 1, 1 in the four-box problem. Does the fixed plan still cost more than the adaptive one? Work it out by hand, then compare with how `adaptiveOpt_le_fixedOpt` is stated.

## Words used here
- **Admission**: a card that the doorkeeper rule accepts or refuses.
- **Refusal**: the rule gives no next page for that card list.
- **Replay**: running a recorded card list again from the start.
- **Keep or grow**: an accepted card either leaves the page unchanged or strictly enlarges it.
- **Retention**: a distinction that survives idle steps and a later read.
- **Priced observation**: a look at the world with a number attached.
- **Fixed suite**: a set of looks chosen before seeing any result.
- **Adaptive tree**: a plan that picks each next look from the last result.

## Where this lives
- `fm/lean/RetentionAndRefusal.lean` (historical path, retired/not in current tree)
- `fm/lean/Studies/AdmissionReplay.lean` (historical path, retired/not in current tree)
- `fm/lean/Studies/AdmissionAcyclicity.lean` (historical path, retired/not in current tree)
- [dag/derivations/06_wdp/route/2026-11-06-admission-replay-report.md](../../../../dag/derivations/06_wdp/route/2026-11-06-admission-replay-report.md)
- [dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md](../../../../dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md)
- `fm/lean/Math/InformationTheory/PricedObservation.lean` (historical path, retired/not in current tree)
- `fm/lean/Studies/InternalMetatheory.lean` (historical path, retired/not in current tree) (strict-measure no-return; guard regressions)
- [dag/derivation_dag.json](../../../../dag/derivation_dag.json) (DER-09 to DER-12, DER-33, DER-93, OWE-12)
