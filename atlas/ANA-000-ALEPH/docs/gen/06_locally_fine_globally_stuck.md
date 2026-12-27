# Locally Fine, Globally Stuck

> After this page you can picture a puzzle where every small piece is satisfied and still no whole answer exists, and you can say what is left over when you walk around a loop.

## The toy

Take three friends and two colours of sticker, red and blue. Seat the friends in a ring so each one sits next to the other two. Every pair gets the same rule: "you two must wear different colours." You also need a pencil and paper. Draw three dots in a triangle for the friends. Draw a line between each pair for the rule. Later you will add a fourth friend, and a second toy: a paper staircase.

## Play with it

1. Look at one rule alone. Pick friends A and B. Give A red and B blue. The rule is met. Do the same for B and C, and for C and A. Each rule, taken alone, can be obeyed. Call each of these a "green light".
2. Now try to meet all three at once. Give A red. B must be blue. C must differ from B, so C is red. But C must also differ from A, and A is red. Stuck. Swap the starting colour and the same thing happens.
3. Try every one of the eight ways to hand out two colours to three people. Count how many meet all three rules. You will find none.
4. Add a fourth friend D, so the ring has four friends and four rules (A-B, B-C, C-D, D-A). Go round: A red, B blue, C red, D blue. D and A differ, so the loop closes. It works.
5. Try a ring of five, then six, then seven. Predict before you try. Odd rings fail, even rings work.
6. Staircase toy. Draw a triangle of three steps on paper. Label the corners 0, 1, 2. Each step from one corner to the next goes up by 1 (so 0 to 1 is up 1, and 1 to 2 is up 1). Now put the direct edge from 0 to 2 on the page and say it also goes up by 1. Try to write a height next to each corner so that all three edges agree. The first two say corner 2 is 2 higher than corner 0. The third says 1 higher. No heights work.
7. Cheat test. Add 10 to every height you wrote. Check that every step is the same size as before. The steps cannot tell the difference.

## What you just noticed

Each rule only looks at two friends, so it is a **local rule**. Each one can be satisfied, so each one is "green".

The trouble only shows up when you go all the way around. The leftover, the part that does not cancel when you walk the loop and add up the steps, is called the **holonomy**. In the stairs, walking 0 to 1 to 2 gains 2, the direct edge gains 1, and the leftover is 1. In the sticker ring, count each "must differ" as a flip of colour. Going round a ring of three gives three flips, which is odd, so you land on the opposite colour from where you started. An even ring gives an even number of flips and you land back where you began.

When the leftover is zero on every loop, the local rules fit together into one answer. When some loop has leftover, there is no overall answer.

Adding 10 to every height, or swapping the names red and blue everywhere, is a relabelling that changes nothing you can observe. People call this a **gauge** change. It cannot fix the stuck loop, because it moves every corner the same way and the leftover is the same before and after.

The pattern has a name in this project: **local green, global red**. Every small check shows green. The whole shows red.

## What the project actually establishes

| Plain statement | Status | Where |
|---|---|---|
| Three windows on corners 0, 1, 2 (two of them "equal", one "different"), each satisfiable and each agreeing on its shared corner, but no assignment of the three satisfies all. This is the odd-ring parity twist | PROVED: `three_window_frustrated_parity_obstruction`; also `twisted_triangle_pairwise_solvable_no_global` | `fm/lean/LocalCompatibility.lean`; `fm/lean/Math/Algebra/LocalGlobalObstruction.lean` |
| The untwisted triangle glues, uniquely | PROVED: `untwisted_triangle_glues_uniquely` | `fm/lean/Math/Algebra/LocalGlobalObstruction.lean` (DER-15) |
| For a list of labels around a ring of any length n, a colouring with the right differences exists exactly when the xor (parity) of the labels is false | PROVED: `cycle_parity_iff`, `cycle_gauge_iff_xor` | `fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean` (DER-155) |
| An all-odd triangle has no gauge; a 4-cycle has a one-bit tag (two colours) | PROVED: `odd_triangle_no_gauge`; `c4_one_bit` | DER-155; `lean4/Computation/TagColouring.lean` (DER-192) *(historical path, retired/not in current tree)* |
| A single odd closed walk rules out every gauge, and if every closed walk is even a gauge exists (under the named admission RootPaths) | PROVED: `odd_closed_walk_no_gauge`, `gauge_iff_even_closed` | DER-155 |
| The height field "all three steps up 1" on the triangle is not the difference field of any heights | PROVED: `oq02_vortex_not_in_im_d0` | `fm/lean/Math/Algebra/LocalGlobalObstruction.lean` |
| Relabelling by a height field changes the loop leftover not at all | PROVED: `d1SignedCycInt_residual_invariant`; `cochain_curvature_gauge_invariant` | `fm/lean/Math/Algebra/LocalGlobalObstruction.lean`; `fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean` |
| Every edge within its tolerance, yet loop leftover nonzero (and at most the sum of tolerances) | PROVED: `local_green_global_red`, `holonomy_bound` | DER-121, `fm/lean/Math/WitnessedDifference/ToleranceHolonomyBound.lean` |
| Three parallel edges with phases in sixths of a turn: the minimum repair cost and the "intensity" both factor through the relative holonomy | PROVED: `min_cost_factors_through_relHol6`, `intensity_factors_through_relHol6` | DER-195 |
| DER-195 as the node states it: the minimum cost does not determine the intensity (data: triples (0,0,2) and (0,1,2), cost 2 both, intensities 3 and 4); at order 6 the cost is a function of the intensity; at order 24 it is not (pair (0,0,8), (0,3,9): intensity 3 both, costs 8 and 9). The lift-by-lift reading from DER-173 is refused as a Lean statement | PROVED: `intensity_does_not_factor_through_min_cost`, `min_cost_factors_through_intensity_order6`, `min_cost_does_not_factor_through_intensity_order24`, `fixed_lift_minima_differ` | `fm/lean/Math/WitnessedDifference/RelativeHolonomyBridge.lean` |
| That `x^8 - x^4 + 1` is the 24th cyclotomic polynomial; graphs other than three parallel edges; a map between the amplitude pairs and the integer claims | OWED (written in the DER-195 node as open) | DER-195 |
| The six-volume "Local Green, Global Red" series (evaluator defects, 2-adic example) | NOT YET IN THE REPOSITORY as new proofs; archival copies with their own Lean | `atlas/archive/040_lggr/`; reconstruction listed in DER-162, DER-163 |

DER-195's task, class and cost: minimise the sum of absolute residuals of three parallel edges over repairs and lifts by whole turns; compared within every integer potential and every lift; cost is the unweighted sum of absolute residuals. The relative-holonomy bridge reads the loop leftover as the common datum, but the source says plainly it states nothing about a physical system.

## What this does not say

- The sticker ring is a Boolean (two-value) puzzle. The stairs use whole numbers. The mathematics treats both, but the toys do not show them as one thing.
- The Penrose picture of an impossible staircase is a nice image for the stairs, but it is not in the repository. It is used here as an analogy only. The repository's own example is the triangle of steps, not the drawn illusion.
- "Odd rings fail, even rings work" for rings of any size is the content of the parity theorem for the all-"different" labelling. The Lean proofs spell out the triangle, a 4-cycle, and the general xor rule. The five-, six- and seven-ring cases in the toy are instances of that rule, not separate theorems.
- A formal distinction, a structural obstruction, an operational specification and a performed witnessing are different things. These results are structural obstructions and formal distinctions on finite examples. Nothing here is a measurement, an experiment, or a claim about the physical world.
- A minimum cost like "2" or "9" always depends on its task, the class compared within, and the cost measure (see the DER-195 line above). Do not carry it to another cost.
- Gauge change not fixing the obstruction is proved for the specific cochain and parity set-ups above. It is not a general statement about all possible relabellings.

## Try this next

- Hexagon of friends where each pair of neighbours must differ, but now use three colours and make the rule "differ by at least one step on a colour wheel". Does a ring of three become possible? (Hint: the rule is no longer a parity rule.)
- Give each staircase edge a small allowed wobble (a tolerance) so every step can be "about right". How big can the leftover around the loop get before some edge has to complain? (Hint: DER-121 bounds it by the sum of the tolerances.)

## Try a repair with a hidden chord

Draw a square with one diagonal. Mark each edge 0 or 1. Start with all five bits 0, then flip just one outer edge. Add the three numbers on each triangle and circle the odd total. Now cover the diagonal bit. Before uncovering it, decide which one permitted edge to flip to make both triangle totals even. Would you choose the same edge if the hidden bit were 1?

The square with a supplied mask of editable edges is DER-342 (`../../../../atlas/atlas_claim_ledger.md#der-342`, historical path, not in current tree). In DER-338 (`../../../../atlas/atlas_claim_ledger.md#der-338`, historical path, not in current tree), both completions can be repaired, but they need different edits. A report must distinguish the two completions to support a minimum repair for each. If you can pay to read the chord or either full triangle parity, the least worst-case read cost over deterministic trees is the cheapest of those three reads DER-339 (`../../../../atlas/atlas_claim_ledger.md#der-339`, historical path, not in current tree).

## Words used here

- **Local rule**: a condition that only looks at a small piece, such as one edge or one pair.
- **Local green, global red**: every small check passes, yet no single overall answer exists.
- **Holonomy**: the leftover total when you walk once around a loop and add up the steps.
- **Gauge**: a relabelling of the corners or colours that changes nothing you can observe.
- **Cochain**: a list of numbers, one for each edge (or corner, or face) of a drawing.
- **Parity**: whether a count is odd or even.
- **Obstruction**: a reason, shown in full, that a certain overall answer cannot exist.
- **Tolerance**: the small error an edge is allowed before it is flagged.

## Where this lives

- `fm/lean/Math/Algebra/LocalGlobalObstruction.lean` (historical path, retired/not in current tree)
- `fm/lean/LocalCompatibility.lean` (historical path, retired/not in current tree)
- `fm/lean/Math/WitnessedDifference/Obstruction.lean` (historical path, retired/not in current tree)
- `fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean` (historical path, retired/not in current tree)
- `fm/lean/Math/WitnessedDifference/ToleranceHolonomyBound.lean` (historical path, retired/not in current tree)
- `fm/lean/Math/WitnessedDifference/RelativeHolonomyBridge.lean` (historical path, retired/not in current tree)
- `fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean` (historical path, retired/not in current tree)
- [docs/wdp_relative_holonomy_bridge.md](../../../../dag/derivations/06_wdp/notes/wdp_relative_holonomy_bridge.md)
- [docs/wdp_relative_phase_witness.md](../../../../dag/derivations/06_wdp/notes/wdp_relative_phase_witness.md)
- Archived Local Green, Global Red papers (`../../../../atlas/archive/005_local_green_global_red_lggr/README.md`, historical path, not in current tree)
- [dag/derivation_dag.json](../../../../dag/derivation_dag.json) (DER-15, DER-121, DER-155, DER-192, DER-195)
