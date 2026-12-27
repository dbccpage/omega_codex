# What you may forget, and what it costs to tell things apart

> After this page you can picture sorting objects into drawers so that one chosen question ("same or not?") still has its answer, and see why that sorting forgets exact scores. You can also picture the smallest "extra labelling" needed to tell two look-alikes apart, and why "smallest" always needs a task, a class and a cost.

## The toy
Take a pile of socks. You do not need to care about colour. Two people play: you hold up two socks, and a friend writes a small mark on a card, a number such as 0, 1 or 2. That mark is the "difference score" for the pair. Before you start, you decide which scores count as "no difference". Then you may put two socks in the same drawer only if you do not lose the ability to answer "is this pair a no-difference pair?" by looking at drawers alone. The biggest lumping you are allowed, the one that joins as many socks as possible, is the one the project calls **E**. The Lean numbers 0, 1, 2 below are just labels. The mathematics has no colours, no sock sizes and no friend with a pen, so ignore those.

## Play with it
1. **The three-sock card.** Copy this table. Row is the first sock, column the second. Scores 0 and 1 count as "no difference".
   ```
           2nd sock:  0   1   2
   1st sock 0         0   0   2
   1st sock 1         1   1   2
   1st sock 2         2   2   0
   ```
   Draw drawers. Socks 0 and 1 are never told apart (all their scores are 0 or 1). Sock 2 is not no-difference from them. So two drawers: {0,1} and {2}.
2. **Ask from the drawers alone.** "Same or not?" still works: it only needs to know which drawers. Now try to recover the exact score. Sock 0 against sock 0 scored 0, but sock 1 against sock 0 scored 1. Both pairs are "drawer {0,1} against drawer {0,1}". The exact score cannot be read from drawers. It is lost.
3. **Lump too much (the obvious thing fails).** Put socks 0 and 2 in one drawer. Now the pair (0,0) counts as no difference and the pair (0,2) does not, yet both look like "same drawer against same drawer". You can no longer answer your question. Try any other lumping: you can only ever join socks that already count as no difference.
4. **Two socks, everything counts as zero.** Make a two-sock card where every score counts as no difference, but the score is the first sock's own label (0 or 1). One drawer. The reading "always 0" survives. The reading "which sock was it?" does not. Keeping one reading does not keep every reading.
5. **A string between 0 and 1 only.** Take three socks. Run a string meaning "different" between 0 and 1. Sock 2 has no string to either. Strings are symmetric, and no sock is "different from itself". Now try to find drawers where "different" means exactly "not in the same drawer". Sock 2 shares a drawer with 0 and with 1, so 0 and 1 share one too. Contradiction. No drawers exist.
6. **Tell two look-alikes apart.** Two socks, 0 and 1, nothing else: no stickers, no sticker types. You must be able to tell 0 from 1 by asking "does this sock wear a sticker of type T?". Allowed moves: add a sock, add a sticker type with a number of holes (here use one hole), put a sticker on a sock. One move is never enough. Two moves work: a new one-hole sticker type, then a sticker of that type on sock 0 (or on sock 1; these are the same up to renaming). Reversed order is refused: you cannot stick a type that does not exist.
7. **Add a third sock.** Start with three socks and a one-hole sticker type already stuck on sock 0, because you needed to tell 0 from 1. Socks 1 and 2 are now look-alikes. Stick the same type on sock 2: it tells 1 from 2, but now 0 and 2 wear the same sticker, so you lose the old difference between them. Instead add a new type and stick it on sock 1: all three pairs are now told apart.

## What you just noticed
The sorting that keeps "same or not?" and joins as much as possible is **E**. Anything joined beyond E breaks the answer. Anything finer than E keeps more but is not the biggest lumping. An **exact value** (the actual score) and a **named readout** (a specific fact such as "which sock") may need finer drawers than E. The string game shows that "different" is not always the opposite of some sorting: a **structural obstruction**, not a mistake. **Separable** socks are ones some question tells apart; **collapsed** ones are look-alikes to every allowed question. The sticker game is about the **cost** of becoming separable. In step 7 a cheap-looking move was a **re-collapse** that lost an earlier difference.

## What the project actually establishes
| Plain statement | Status | Where |
|---|---|---|
| A drawer plan keeps "same or not?" exactly when it joins only pairs E already calls same. | PROVED: `zero_status_descends_iff_refines`, `zero_status_descends_own` | `fm/lean/Studies/ZeroEquivalence.lean` |
| Joining a pair E calls different breaks it. | PROVED: `zero_status_refuses_nonzero_identification` | same |
| The four finite cases keep "same or not?"; two of them lose the exact scores. | PROVED: `four_fixtures_zero_status_descends`, `nonconstantAllZero_not_exact_descends`, `rich_not_exact_descends` | same |
| Keeping one reading (always false) does not keep another (the label). | PROVED: `finite_localGreenGlobalRed` | same |
| Two kernels with the same E can differ in exact-score behaviour. | COUNTERMODEL: `same_zeroRel_different_descent` | same |
| The isolated edge is not the "different" relation of any sorting. | COUNTERMODEL: `isolatedEdge_not_equivalence_complement` | same |
| No single move separates 0 from 1 in the two-sock start. | PROVED: `cost1_insufficient_general` | `fm/lean/Studies/MinimalSeparation.lean` |
| Under strictly increasing arity weights, two-move responses with total weight at most that of a one-hole type are unique up to renaming. | PROVED: `mu2_unique_general` | same |
| If a one-hole type weighs 0 and length is free, a three-move response also works. | COUNTERMODEL: `rt01_zero_unary_weight_three_item_countermodel` | same |
| Reusing an old type can re-collapse a pair; a fresh type does not (class counts 2, 2, 3). | COUNTERMODEL and PROVED: `rt09_unrequested_pair_recollapse_witness`, `rt09_fresh_form_strictly_refines_all_pairs`, `rt09_class_count_comparison` | same |
| The round bound on a finite carrier of size n. | PROVED: `quotient_refinement_bound` | same |
| Built on Lean core, the `Kernel` (zero-equivalence with laws), and an indexed family of contexts. | ADMITTED: `S0_lean_core_host`, `M2_indexed_context_family` (DAG: DER-05, DER-06); cost target `S5_additive_cost_target` (DER-07) | `dag/derivation_dag.json` |

The "minimum" of step 6, stated as the Lean file states it: the **task** is to make 0 and 1 separable, starting from the regime `R2L4` (two data, no forms, no instances, requirement (0,1)), while keeping that requirement. The **comparison class** is lists of admitted moves (`Item4`: new datum, new form with an arity, new instance) from that start. The **cost measure** is the number of moves, then the sum of arity weights of new forms, for each weight function that is strictly increasing from arity 1 upward. Nothing wider is claimed.

## What this does not say
- A drawer plan "keeps" a question only for the task written down. It does not keep unspecified future readouts.
- E is largest for this carrier, zero criterion and task. It is not a claim of a universal weakest structure.
- "Cost 2" and "unique" depend on the weight function and on fixing the response length to two. Change either and the countermodel above appears.
- The project text keeps a formal distinction, a structural obstruction, an operational specification and a performed witnessing apart. These are formal statements. Nobody sorted socks, and no step was performed inside a modelled system.
- The doc itself says a checked proposition is not evidence that an internal evaluator, a judgment or a registered refusal occurred (`docs/zero_equivalence.md`).
- The sticker game uses one-hole stickers. The Lean regime allows forms with any positive arity.

## Try this next
- Invent a new three-sock card whose scores are not symmetric (sock x against y differs from y against x) but whose "no difference" list still obeys the three laws. Hint: the card in step 1 already does this (0 against 1 scores 0, 1 against 0 scores 1). Only "same or not?" has to be symmetric, not the exact scores.
- Make a five-sock sticker game with two requirements. Count how many fresh types you need. Hint: the project bounds the rounds by the sock count minus one, not by the number of pairs.

## Words used here
- **E**: the largest sorting through which "same or not?" still reads off drawers.
- **Kernel**: a score rule plus a list of which scores count as zero, obeying three laws (reflexive, symmetric, transitive).
- **Exact value**: the actual score, not only whether it counts as zero.
- **Readout**: a named question about one sock.
- **Collapsed**: no allowed question tells the pair apart.
- **Separable**: some allowed question tells the pair apart.
- **Re-collapse**: an added move that makes an earlier-separated pair look alike again.

## Where this lives
- `docs/zero_equivalence.md` (historical path, retired/not in current tree)
- `fm/lean/Studies/ZeroEquivalence.lean` (historical path, retired/not in current tree)
- Rust zero-equivalence models (`../../../../code/rust/checks/checks_g10/zero_equivalence_models.rs`, historical path, not in current tree) (independent finite check of the four cases)
- `fm/lean/Studies/MinimalSeparation.lean` (historical path, retired/not in current tree)
- [dag/derivation_dag.json](../../../../dag/derivation_dag.json) (DER-05 to DER-08, DER-24)
