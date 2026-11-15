# Stages S(n): the open list and the receipt book

> After this page you can read "S(3)" in this project as "stage three of the Genesis story", keep two separate books for each stage (what is open now, and everything that ever happened), and tell S(n) apart from four other symbols that look like it.

## The toy

Take two sheets of paper and a pencil. Head the first sheet "Open now" and the second "Receipt book". You also need seven index cards numbered 0 to 6, one for each stage. The first sheet is erasable: a line is crossed out when its problem is settled. The second sheet is never erased: every event gets a line and stays there. Where the toy stops matching: your sheets have a top and a bottom and your handwriting has an order. The mathematics only uses which lines are open and which receipts exist.

## Play with it

1. Stage 0. Put down card 0. Nothing has happened. "Open now" is empty, so write its size, 0, on the card.
2. Stage 1. Someone hands you a slip with a mark on it. Being handed a slip is not the same as accepting it into your books. Write a receipt for the hand-over. One thing is now unsettled, so "Open now" has one line. Write 1 on card 1.
3. Stages 2 and 3. Two accepted things turn out to look the same to you, and then someone demands that you tell them apart. Each stage settles something and raises something. Keep the sheets honest: cross out what is settled, add what is new, and add a receipt each time. Write the size of "Open now" on each card: 1 and 1.
4. Stage 4. A stated rule clears every open line. Cross them all out and write 0 on card 4. Now look at the receipt book and count its lines. Your count depends on how many events you chose to receipt along the way; the folder's own ledger has five receipts by this stage. Whatever your number is, it is not 0. Try to make the receipt book agree with "Open now" by erasing it. You may not: the obvious idea, that "nothing open" means "nothing happened", FAILS.
5. Stages 5 and 6. A recorded request opens a new line, and then a bigger system takes the smaller one in. Write 1 and 1.
6. Lay the cards in a row and read the numbers: 0, 1, 1, 1, 0, 1, 1. Now ask whether those numbers had to come out that way. They did not. They record this one history, with these demands made in this order.
7. Try to use a picture of stage 3 to write stage 4's lines for it. For example, draw stage 3 as a triangle, notice something pretty about triangles, and add it to the books. The folder's second rule forbids this: a picture of a stage has no authority to extend the stage.

## What you just noticed

- A **stage** is a step in a told history. The label **S(n)** means "stage n" of the Genesis story and nothing more.
- Each stage keeps two **registers**. The open list holds the obstructions that are unresolved now. The receipt book is the **history**, and it only grows.
- The count on each card is the size of the open list. Settling a problem lowers it and raising one lifts it, so it can go down to 0 and come back up while the history keeps growing.
- The row 0, 1, 1, 1, 0, 1, 1 is a **prescribed history**: a record of one sequence of challenges, not a law.
- A model of a stage (a drawing, a graph, a table) is a **realization**. It can illustrate a stage. It cannot add to it.

### Five symbols that look alike

| Symbol | What it is | Where it is used |
|---|---|---|
| S(n) | A stage label in the Genesis story, n = 0 to 6 in this folder. | [folder 2](../../2_symmetric_group_presentations/curriculum.md) |
| S_n | The symmetric group: all rearrangements of n things. Standard mathematics. This folder is not about it. | not taught in this wiki; see the note under "What this does not say" |
| S2 | The symmetric relation on two positions: each is different from the other, with no side marked. | [Two things, no names](02_two_things_no_names.md) |
| D2 | The directed relation on two positions: one arrow from the first to the second. Page 3 draws it as the one-arrow card and cites it by the theorem name `d2_initial`. | [What is primitive](03_what_is_primitive.md) |
| MSS-n | Row n of the imported atlas of small symbol systems. | [Smallest alphabets](11b_smallest_alphabets.md) |

The folder is called `2_symmetric_group_presentations` on disk. That name is a mistake and does not describe its contents. The folder's own curriculum keeps the symbols apart in one line: S(n) is a Genesis stage label, S_n is the symmetric group, MSS-n is an atlas entry.

## What the project actually establishes

The folder is a reference import. Its statements are source text and were not re-run here, so most rows are ARGUED. Two rows point at Lean that is registered in this repository.

| Statement | Status | Where it lives |
| --- | --- | --- |
| S(n) is a stage label; the labels S(0) to S(6) are "a bookkeeping choice". | ARGUED (the folder's own wording) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md) |
| Two design rules: stage n+1 may contain only structure forced by an unresolved obstruction at stage n, and a realization of a stage has no authority to extend it. The folder says no checker enforces them. | ARGUED (design rules, stated as such) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md), lesson 1 |
| Each stage keeps an open set W_n with size s_n and a growing history H_n; at stage 4, s_4 = 0 while the history has five receipts. | ARGUED (the folder's bookkeeping) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md), lesson 3 |
| The row (0,1,1,1,0,1,1) is one prescribed challenge history, "not a theorem". | ARGUED (the folder's own limit) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md), lesson 3 |
| If a relation never relates a thing to itself and it relates a to b, then a and b are different. | PROVED, `irrefl_witness_ne` | [lean4/PrimitiveDifference.lean](../../../lean4/PrimitiveDifference.lean) |
| The directed two-point object is initial among pointed relations. | PROVED, `d2_initial` (DER-102). The folder cites the same fact from the source repository under the name `D2_initial_pointed`. | [lean4/WitnessedDifference/PointedInitiality.lean](../../../lean4/WitnessedDifference/PointedInitiality.lean) |
| The folder's Lean and Python files check syntax, codec round trips and table facts, not the S(0) to S(6) ladder. | ARGUED (the folder's scope note; not rebuilt here) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md) |

## What this does not say

- It does not say the stages S(0) to S(6) are derived or forced. The folder calls the labels a bookkeeping choice and the row of counts one prescribed history.
- It does not say anything about the symmetric group. The repository has no development of the symmetric group as such: its order, the parity of a rearrangement and the braid rule were not found. It does have single statements that mention rearrangements, for example `perm_of_count` and `plain_perm_iff` in `lean4/WitnessedDifference/PairExcessCost.lean` and `counting_symmetries_are_signed_permutations`, cited on [page 7b](07b_one_way_of_seeing.md). The page this one replaced, `11_shuffling_cards.md`, taught rearrangements with a card toy and was removed in PR #56.
- The 22 level files are an imported reference. Their old status labels and commands are source text and none was re-run here, which is the limit stated in [education/README.md](../../README.md).
- The two design rules are rules for what arguments are allowed. They are not checked by any program.
- A count of receipts is not a measure of progress. The folder makes this point in its last lesson: two repairs that do the same thing count once.

## Try this next

- Play the two-sheet game again with a different order of demands, for example never demanding that the two look-alike things be told apart. Which cards change? Hint: a collapsed pair becomes an open line only when someone declares that it must be separated.
- Three things all look alike and every pair must be told apart. How many different tags do you need, and how many yes-or-no tags? Hint: level E10 in the tour below, and three is more than two but not more than four.

## Words used here

- **Stage, S(n)**: step n of the Genesis story as this folder labels it. Not the symmetric group.
- **Register**: one of the two books kept per stage.
- **Open list (W_n)**: the obstructions unresolved at stage n. Its size is s_n.
- **History (H_n)**: every receipt issued up to stage n. It only grows.
- **Prescribed history**: a record of one chosen sequence of challenges, not a theorem.
- **Realization**: a model that illustrates a stage and has no authority to extend it.
- **S2, D2**: the symmetric and the directed relation on two positions.
- **Reference import**: material copied in for reading; its status labels are source text and were not re-run here.

## Guided tour of the folder "S(n)" (22 level files)

Read these as a library, not as results of this project. The folder says its first seven (S(0) to S(6)) follow Genesis; the rest (E07 to E21) are finite examples. The "plain sentence" column is a summary of the file's title or opening text. For depth, start with the [folder README](../../2_symmetric_group_presentations/README.md), the [curriculum](../../2_symmetric_group_presentations/curriculum.md) and the [lesson index](../../2_symmetric_group_presentations/levels/README.md).

### Start here

| Level | Plain sentence | File |
| --- | --- | --- |
| S(0) | The starting mark `<>` is supplied; nothing has been admitted yet. | [level_00_ground.md](../../2_symmetric_group_presentations/levels/level_00_ground.md) |
| S(1) | Supplying a mark and admitting it as data are different events. | [level_01_symbol_genesis.md](../../2_symmetric_group_presentations/levels/level_01_symbol_genesis.md) |
| S(2) | Kept marks can look the same to an observer (a collapse). | [level_02_relational_pairings.md](../../2_symmetric_group_presentations/levels/level_02_relational_pairings.md) |
| S(3) | Telling two marks apart costs something, and the folder counts that cost. | [level_03_abstract_simplices.md](../../2_symmetric_group_presentations/levels/level_03_abstract_simplices.md) |

### Middle

| Level | Plain sentence | File |
| --- | --- | --- |
| S(4) | Following a stated rule can clear all current demands while the history stays. | [level_04_simplex_graph_expansions.md](../../2_symmetric_group_presentations/levels/level_04_simplex_graph_expansions.md) |
| S(5) | Going further needs a recorded request for what to do next. | [level_05_regge_metric_simplices.md](../../2_symmetric_group_presentations/levels/level_05_regge_metric_simplices.md) |
| S(6) | A bigger system can hold the smaller one and send old items back, refusing new ones. | [level_06_tower_extension_retraction.md](../../2_symmetric_group_presentations/levels/level_06_tower_extension_retraction.md) |
| E07 | Finite symbolic dynamics (from the title only). | [level_07_transfer_operators_orbits.md](../../2_symmetric_group_presentations/levels/level_07_transfer_operators_orbits.md) |
| E08 | Cochain optimisation and adjunctions (from the title only). | [level_08_monadic_adjunction_cochains.md](../../2_symmetric_group_presentations/levels/level_08_monadic_adjunction_cochains.md) |
| E09 | A formal reversal of arrows (from the title only). | [level_09_dagger_monads_reversal.md](../../2_symmetric_group_presentations/levels/level_09_dagger_monads_reversal.md) |
| E10 | The fewest extra labels that tell three look-alike marks apart: three values, or two yes-no coordinates. | [level_10_spectral_epistemic_quarantine.md](../../2_symmetric_group_presentations/levels/level_10_spectral_epistemic_quarantine.md) |
| E11 | Two diverging rewrites, and the price of joining them again. | [level_11_polygraph_confluence_peaks.md](../../2_symmetric_group_presentations/levels/level_11_polygraph_confluence_peaks.md) |
| E12 | On a triangle, each step has a local value but the loop as a whole cannot. | [level_12_observer_stack_dda.md](../../2_symmetric_group_presentations/levels/level_12_observer_stack_dda.md) |

### Advanced

| Level | Plain sentence | File |
| --- | --- | --- |
| E13 | Telling a loop, a finished run and a stop for lack of budget apart. | [level_13_alternation_cycle_detection.md](../../2_symmetric_group_presentations/levels/level_13_alternation_cycle_detection.md) |
| E14 | A witness for each input need not be one witness for all inputs. | [level_14_bounded_quantifier_grammar.md](../../2_symmetric_group_presentations/levels/level_14_bounded_quantifier_grammar.md) |
| E15 | Proof scope and permission to change something are kept separate. | [level_15_rbg_authority_separation.md](../../2_symmetric_group_presentations/levels/level_15_rbg_authority_separation.md) |
| E16 | Chaining several extensions and their partial inverses keeps old items recoverable. | [level_16_filtered_ind_objects.md](../../2_symmetric_group_presentations/levels/level_16_filtered_ind_objects.md) |
| E17 | Exact round trips need different codes for different kinds of item. | [level_17_per_lift_dialects.md](../../2_symmetric_group_presentations/levels/level_17_per_lift_dialects.md) |
| E18 | One obstruction on a triangle, measured two ways, gives two different best repairs. | [level_18_discrete_hodge_decomposition.md](../../2_symmetric_group_presentations/levels/level_18_discrete_hodge_decomposition.md) |
| E19 | Allowing fractions can erase an obstruction without giving a whole-number repair. | [level_19_zeta_spectral_shadow.md](../../2_symmetric_group_presentations/levels/level_19_zeta_spectral_shadow.md) |
| E20 | A hidden difference is recovered by adding exactly one measurement. | [level_20_autopoietic_reflection.md](../../2_symmetric_group_presentations/levels/level_20_autopoietic_reflection.md) |
| E21 | Independent repairs remove a hole; repeating the same repair does not. | [level_21_discrete_4d_regge_curvature.md](../../2_symmetric_group_presentations/levels/level_21_discrete_4d_regge_curvature.md) |

Level file names (for example "regge" or "zeta") are old subject names kept so links keep working. The index says the names do not state proof status, and nothing in the files read for this page makes a Regge or zeta claim.

## Where this lives

- [education/README.md](../../README.md) (the import limits)
- [S(n) folder README](../../2_symmetric_group_presentations/README.md)
- [S(n) curriculum](../../2_symmetric_group_presentations/curriculum.md)
- [S(n) lesson index](../../2_symmetric_group_presentations/levels/README.md)
- [S(n) source correspondence](../../2_symmetric_group_presentations/source_correspondence.md)
- [S(n) grammar guide](../../2_symmetric_group_presentations/grammar/sn_guide.md)
- [Review: recovery target for S(n) and MSS-N](../../../dag/derivations/integration/source_reviews/2026-11-06-sn-mss-recovery-target.md)
