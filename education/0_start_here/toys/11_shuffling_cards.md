# Shuffling Cards: Swaps, Undoing, and Even and Odd

> After this page you can picture every rearrangement of three or four cards as a string of neighbour swaps, see why some strings of swaps cancel, and see why a shuffle is either "even" or "odd". You will also know what the imported folder called "symmetric group presentations" really contains, because it is not what its name suggests.

## The toy

Take three playing cards, say an ace, a two and a three. Lay them in a row on the table: A B C. The only move you are allowed is to swap two cards that sit next to each other. Call the swap of the left pair "left" and the swap of the right pair "right". Later you will add a fourth card, D, and a third move for the right-hand pair. The cards have faces and suits. The mathematics only cares about their positions, so ignore the pictures.

## Play with it

1. Start with A B C. Do "left", then "right", then "left". Write down where you end up. (You should get C B A.)
2. Reset to A B C. Now do "right", then "left", then "right". Compare with step 1. (Same result, C B A. The two recipes are different strings of swaps that give one arrangement.)
3. Reset. Do "left" twice in a row. Then try "right" twice in a row. What happens each time? (Each swap undoes itself.)
4. Try to break something. Reset, do "left" then "right" and note the result (B C A). Reset, do "right" then "left" and note the result (C A B). Are they the same? (They are not. Order matters for neighbouring swaps.)
5. Add card D, so you have four cards and three moves: left pair, middle pair, right pair. Do "left pair" then "right pair", then reset and do them the other way round. (Same result both ways. Swaps that touch different cards do not get in each other's way. Only swaps that share a card care about order.)
6. Count the arrangements you can reach from A B C by any swaps at all. Write them all out. (Six.) Now think about four cards: pick the first card in 4 ways, the second in 3, the third in 2, the last in 1. (24 arrangements.)
7. Mark each of the six arrangements of three cards with the least number of swaps needed to reach it from A B C: 0, 1, 1, 2, 2, 3. Colour the ones with an even number of swaps and the ones with an odd number. (Three even, three odd.) Now try to reach an "odd" arrangement using an even number of swaps. (You cannot.)

## What you just noticed

- Any arrangement can be reached by neighbour swaps. Swaps of neighbours are the building blocks.
- Doing the same swap twice returns you to the start. A sequence that returns you to the start is a way of undoing.
- Left-right-left and right-left-right both finish at C B A. This is called the **braid move**. It is a rule that lets you replace one recipe by another without changing the result.
- The cards you move are the elements of a **permutation**. A permutation is just a way of rearranging a fixed set of things.
- The set of all rearrangements of n cards, with "do one after the other" as the way to combine them, is called the **symmetric group** on n cards. It has 6 members for three cards and 24 for four.
- The number of swaps used to reach an arrangement is always even or always odd, whichever recipe you use. The braid move uses three swaps on each side, so it keeps the count's parity. This even-or-odd label is the **sign** of a shuffle: plus one for even, minus one for odd. The page [04_the_sign_character.md](04_the_sign_character.md) explains the sign idea in its own right.

Where the toy stops matching: real cards also record which face is up and how you handle them. The mathematics has no such thing. Also, the toy only shows three and four cards. The statements about all numbers of cards are standard textbook mathematics, and this page does not prove them.

## What the project actually establishes

The files read for this page contain no statement or proof in this repository about card shuffles or about permutation groups of n items as such. So the table is about the folder and its limits.

| Statement | Status | Where it lives |
| --- | --- | --- |
| The folder named `2_symmetric_group_presentations` is about "S(n)", which its own curriculum says is a stage label in the Genesis story, and not the symmetric group. The curriculum lists three look-alike symbols: S(n) a stage label, S_n the symmetric group, MSS-n an atlas row. | ARGUED (prose in the imported folder; not re-run here) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md) |
| The folder's stage labels S(0) to S(6) are "a bookkeeping choice"; its examples E07 to E21 are small finite arguments. | ARGUED (the folder's own wording) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md), [levels/README.md](../../2_symmetric_group_presentations/levels/README.md) |
| The folder's Lean and Python files are said to check syntax, codec round trips, model defaults and table facts, not the S(0) to S(6) ladder. | ARGUED (the folder's own scope note; the files were not rebuilt here) | [curriculum.md](../../2_symmetric_group_presentations/curriculum.md) |
| Facts about permutations of n items (counts, parity, the braid rule). | NOT YET IN THE REPOSITORY as a theorem, as far as a search found. This is background mathematics used by the toy. | none |

## What this does not say

- The 22 level files are an imported reference. Their old status labels and commands are source text. None was re-run here, which is the limit stated in [education/README.md](../../README.md).
- Nothing on this page says the Genesis stages S(0) to S(6) are derived or proved. The folder says the sequence `(0,1,1,1,0,1,1)` is one prescribed history, not a theorem.
- A passing check in the folder checks a written statement under its stated assumptions. It does not show that the cards, or any physical system, behave that way.
- The sign idea here is a count of swaps. It is a formal distinction between two classes of rearrangement, not a claim about anything outside the table.
- The counts 6 and 24 and the parity fact are standard and are shown by hand on the table. They are not machine-checked in this project, as far as a search found.

## Try this next

- Take five cards and list how many neighbour swaps are needed to reverse the row. Does the answer match the number of pairs of cards that end up in the wrong order?
- Find a recipe of swaps on four cards that uses only "left pair" and "right pair" and never "middle pair". How many different arrangements can you reach? The hint: the two moves commute, so each is used zero or one times.

## Words used here

- **Permutation**: a rearrangement of a set of things.
- **Neighbour swap**: exchanging two cards that sit next to each other.
- **Braid move**: the rule that left-right-left gives the same arrangement as right-left-right.
- **Symmetric group**: all rearrangements of n things, with "do one, then the other" as the way to combine them.
- **Sign**: plus one if a rearrangement needs an even number of swaps, minus one if odd.
- **S(n)**: in this folder, a stage label from the Genesis story, not the symmetric group.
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
- [The sign page](04_the_sign_character.md)
- [Review: recovery target for S(n) and MSS-N](../../../research/reviews/2026-11-06-sn-mss-recovery-target.md)
