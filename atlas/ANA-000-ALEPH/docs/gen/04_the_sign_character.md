# The Swap Tally and the Twisted Loop

> After this page you can picture two rules for keeping a tally when you swap two identical things, and why the rules of the game alone never say which rule you are playing. You can also picture a twisted paper loop where every small piece looks fine but there is no consistent "up" all the way round.

## The toy
Part one needs two identical cards (say two sevens of hearts, or two blank cards) and a third card, the tally card, with a plus on one face and a minus on the other. Part two needs two paper strips and some tape. Cut each strip about 40 cm long and 3 cm wide. Draw an arrow along the middle of each strip, then write a small "up" on the top face at the start. You will tape the first strip into a plain loop, and the second into a loop with a half twist.

## Play with it
1. Put the two cards side by side. Swap them. Because they are identical, the table looks exactly the same afterwards. That is the point: the swap changes nothing you can see on the table.
2. Now keep the tally card with plus showing. At each swap you may either leave the tally alone or turn it over. Write down every consistent rule. The one test: if you swap twice, the cards are back where they started, so the tally must be back where it started too.
3. Try the rule "turn it over at the first swap but leave it alone at the second". Swap twice. The tally ends on minus although the cards are home. This rule fails the test.
4. Check the two rules that survive. "Never turn it": after any number of swaps, plus. "Turn it every swap": after two swaps, plus; after three, minus; and so on. Nothing else passes.
5. Ask a friend to watch only the cards and say which rule you are using. They cannot tell. The cards look the same under both rules. To pick the turning rule, someone has to tell you "this game turns the tally", which is extra information that is not in the swap itself.
6. Part two. Tape strip A into a plain loop. Tape strip B into a loop after giving one end a half twist (turn it over once before taping). Put a finger on the "up" face of each and slide it along the strip once all the way round.
7. On A your finger comes back on the same face. On B it comes back on the other face: "up" has become "down". Now look at any short stretch of B with your eye close to it. It is exactly like a short stretch of A. The difference only shows when you go all the way round.

## What you just noticed
The tally rule is a way of attaching a plus or a minus to each swap so that swaps combine properly. We call such a rule a **character**. The "never turn it" rule is the **trivial** character: it records nothing. The "turn it every swap" rule is the **sign** character: it records whether you have made an odd or an even number of swaps. There are exactly two rules in this tiny game, and the rules of the game (swap twice is nothing) allow both.

Picking the sign needs a supplied extra: some operational reason to believe that swapping really does turn the tally. Without that, "never turn it" is just as consistent.

A related idea is a **relative label**. Imagine tagging each of the two card positions with a plus or a minus so that swapping gives the other position the opposite tag. There are two such taggings, and which one you get depends on a choice: you must first say what the first position gets. That starting choice is the **basepoint**. Choose the other basepoint and every label flips. The labels are only "relative to" that start.

The paper loops show the same pattern at larger scale. Small neighbourhoods all agree, and each pair of neighbouring pieces can be given a consistent "up". The whole loop B cannot. A walk that comes back flipped is an **odd** closed walk. A walk that comes back as it left is **even**. A consistent labelling around a loop exists exactly when every closed walk is even.

## What the project actually establishes

| Plain statement | Status | Where |
|---|---|---|
| The group of two elements (do nothing, swap) with the rule "swap twice is nothing", and a map that tells the swap apart from doing nothing is one-to-one | PROVED: `c2Mul_self_inv`, `c2_faithful_injective` | `fm/lean/TorsorAndOperations.lean` |
| Exactly two characters (trivial and sign); the laws do not force the sign; supplying "the swap is not sent to plus" gives the sign; relative labels need a basepoint and two basepoints differ by global negation | PROVED: `character_classification`, `character_laws_do_not_force_nontrivial`, `nontrivial_exchange_is_negative`, `relative_label_unique_after_basepoint`, `sign_global_basepoint_flip` (node DER-330, on main since PR #52). That the swap really is not sent to plus is ADMITTED: it enters only as a hypothesis | `fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean` |
| No flip without a fixed point exists on three things | PROVED: `no_free_three_involution` (DER-330) | same file |
| A whole number that gives 1 when multiplied by itself is 1 or -1, and both qualify. This is the tally rule in number form: the value given to one swap must square to "no change" | PROVED in a research trial file (`char_classification`, `both_characters`), not a registered node | `InvolutionPrimitiveTrial.lean` (historical path, retired/not in current tree) |
| The sign character of the 2-cycle, over integers, sums to zero | PROVED: `sign_character_sum_zero` (adding the two values +1 and -1; this is about the sum, not about the classification above) | `lean4/FiniteToContinuum/CharacterOrthogonality.lean` *(historical path, retired/not in current tree)* |
| Three places around a triangle: twisted transport is pairwise solvable but has no global choice; the untwisted one glues uniquely | PROVED: `twisted_triangle_pairwise_solvable_no_global`, `untwisted_triangle_glues_uniquely` | `fm/lean/Math/Algebra/LocalGlobalObstruction.lean` (node DER-15) |
| One odd closed walk rules out a consistent labelling of a finite signed graph | PROVED: `odd_closed_walk_no_gauge` | `fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean` (DER-155) |
| A consistent labelling exists exactly when every closed walk is even | PROVED, under the supplied-root-paths admission: `gauge_iff_even_closed` | same file (DER-155) |
| Which graphs let the two-particle exchange signs be rephased consistently (each component a path) | OWED: OWE-20; checked only on 1,098 finite legacy rows, not stated for all graphs | `dag/derivation_dag.json` |
| A genuine double cover over a base with loops, as a statement | NOT YET IN THE REPOSITORY. The DER-330 node says "any statement about a double cover with loops" is not carried. The findings note calls DER-15 and DER-155 a precursor, "the cover, no". | `FINDINGS.md` (historical path, retired/not in current tree), section 4 |
| The source ledgers ASS-01 to ASS-03 | Reconstructed in part as DER-330 (the rows above), restated on the two-element group of DER-02. The ledger text itself stays in the source repository; the occurrence count, the count calibration and the mixing readouts of the same source file are not carried. | `dag/derivation_dag.json`, node DER-330; source repository 19L57G1 |

## What this does not say
- Node DER-330, in its own words, makes formal distinctions over two-element carriers and is "none a statement about a physical system, a fermion or an experiment". Nothing here says that real particles follow the sign rule.
- A formal distinction (there are two consistent rules) is not an operational specification (how a game decides which one) and not a performed witnessing (someone actually watching a swap). The page keeps these apart.
- The twisted-loop results are about three-place triangles and finite graphs of labelled edges, not about surfaces, strips of paper or spaces in general. The Mobius strip is a picture, not a theorem here.
- "Pairwise fine, no global choice" is proved for the small triangle and for the odd-closed-walk criterion. The wider claim for all two-occupant exchange graphs is OWED (OWE-20).
- The sign is not derived. The project's own finding is that the laws leave both rules open and the sign comes only from a supplied nontriviality.
- None of this is a statement about minds, the universe, or what experiments would show.

## Try this next
- Use three cards and a tally that can be turned. Now the tally must also agree with how swaps combine in different orders. Find the consistent rules by hand and see whether "exactly two" still holds. (This page states nothing about three cards; the project's statements here are about two-element carriers.)
- Tape a loop from a triangle of three paper strips and mark one joint "flip". Try every way to choose "up" on each strip. Then mark two joints "flip" and try again. Count which loops can be labelled consistently and compare with odd and even closed walks.

## Words used here
- character: a rule that attaches a plus or a minus to each swap so that combining swaps combines the signs.
- trivial: the character that always says plus.
- sign: the character that says plus for an even number of swaps and minus for an odd number.
- basepoint: the starting choice that fixes which position gets plus, before any relative labels are read off.
- relative label: a plus or minus attached to a position only compared to a chosen start.
- odd closed walk: a walk that returns to its start having flipped an odd number of times.
- even closed walk: a walk that returns to its start with an even number of flips.
- twisted: pairwise consistent but with no consistent labelling around the whole loop.

## Where this lives
- `TorsorAndOperations.lean` (historical path, retired/not in current tree)
- [CharacterOrthogonality.lean](../../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean)
- `LocalGlobalObstruction.lean` (historical path, retired/not in current tree)
- `SignedGraphBalance.lean` (historical path, retired/not in current tree)
- `InvolutionCancellation.lean` (historical path, retired/not in current tree) (a separate result: a sign-reversing pairing cancels a signed sum)
- Level 66 teaching note (`primitives__levels__level_66_signed_sum_character_refusal.md`, historical path, not in current tree)
- [Derivation DAG](../../../../dag/derivation_dag.json) (DER-02, DER-15, DER-155, DER-156, DER-192, OWE-20)
