# What a Rule-Follower Can Do

> You will picture a switch box where checking a setting is quick but finding one looks slow, and a pair of lamps that shows how "not" and "and" are built from a two-way flip. You will also see, in the project's own words, why none of this settles P versus NP.

## The toy
Take a row of 10 light switches on a board, each up or down. Wire a lamp so it lights only for one secret pattern or a few patterns. A friend sets the switches, and you check the lamp. Checking a setting takes one glance. Finding a lit setting when you do not know the wiring means trying settings: 10 switches give 1024 settings, 20 switches give over a million. Separately, take a coin or a two-sided card. Its only move is to flip it. Keep both toys on the table. The box is only a picture for "checking is easy, finding looks hard"; the project does not model switch boxes, so ignore the wiring.

## Play with it
1. Start with the flip. A card shows heads or tails. Flipping twice returns it, and flipping never leaves it alone. Name heads "no" and tails "yes". Flipping is "not". That is all you have.
2. Add a lamp that lights when two cards differ. Chain several such lamps with a card held fixed as a constant. Now flip one card and watch the final lamp. It either always flips or never flips, whatever the other cards show.
3. Try to build a lamp that lights only when both cards show "yes" (an "and"). The obvious thing fails. With "and", flipping card A changes the lamp only if card B is "yes". No chain of difference lamps can behave that way.
4. Now try the other way round. Use only "and" and "or" parts (no flips). Turn a switch from "no" to "yes". The lamp can only go from off to on, never from on to off. So "not" cannot be built from them.
5. Admit one new part: "not both" (NAND). Now build any lamp rule you like, by choosing on switch 1 which of two sub-rules to use, and repeating for each switch. Count the parts: with n switches it never takes more than 10 times 2^n, less 7.
6. Back to the box. Count the possible small wirings and compare with the possible lamp rules. If there are fewer small wirings than rules, some rule has no small wiring. Try with 1 switch and 3 gates: there are plenty of wirings, and every rule is wired. The counting argument needs its hypothesis.

## What you just noticed
Flipping is the **counterpart** move. A lamp built only from differences is **affine**: flipping one input flips the output the same way whatever the others do. "And" is not affine, so differences alone are not enough. "And" and "or" alone are **monotone**, and "not" is not. A single extra part, NAND, makes everything possible: that is **completeness**. Checking, here, means following a short recipe and confirming. Finding means searching a space that doubles with every switch. A rulebook where every program has a declared cost is a **cost model**.

## What the project actually establishes
| Statement | Status | Where |
|---|---|---|
| A two-slot carrier with a fixed-point-free flip is Bool with not | PROVED (`toBool_counterpart`) | `Computation/BooleFromDifference.lean` |
| Without the two-slot condition the reading fails | COUNTERMODEL (`toBool_counterpart_needs_two_slot`) | same file |
| Difference formulas are affine; "and" is not expressible from difference | PROVED (`xorForm_affine`, `and_not_xor_expressible`) | same file |
| Monotone formulas cannot express "not" | PROVED (`not_monotone_expressible`) | same file |
| Every n-input Boolean function has a NAND formula of size at most 10 times 2^n minus 7 | PROVED (`nand_complete`, `budget_closed`), with NAND admitted (`admitted_conjunction`) | same file |
| If fewer NAND circuits with at most s gates than truth tables, some function needs more gates | PROVED (`shannon_counting`) | `Computation/CircuitCounting.lean` |
| The counting hypothesis is needed (1 input, 3 gates) | COUNTERMODEL (`counting_conclusion_fails_1_3`) | same file |
| 2^n is not bounded by any c times (n+1)^k | PROVED (`two_pow_not_polyBounded`) | `Computation/PolyTimeClasses.lean` |
| A rewriting certificate of at most t steps is checked within a polynomial declared work measure | PROVED (`checkWork_poly`) | same file |
| P and NP over a declared cost model; in the degenerate model `fnModel`, NP is inside P | PROVED, model-relative (`fnModel_PEqualsNP`) | same file |
| Cost-model laws hold for Turing machines; the model classes equal the standard P and NP | OWED (OWE-54, OWE-62) | `dag/derivations/integration/computation_2026-11-11/REPORT.md` |
| P versus NP for the Turing cost model | OWED, open (OWE-51) | same report |
| NP-completeness of colouring and of step-bounded rewriting (Cook-Levin, Karp) | ADMITTED as imported (OWE-52, OWE-53) | same report |
| A reported refutation of the Exponential Time Hypothesis | NOT YET IN THE REPOSITORY as a checked result; unchecked report | Archived paper (`../../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/p_vs_np_and_eth_from_genesis.md`, historical path, not in current tree), section 5.2 |

The checking bound is an upper bound. Its task is checking a rewriting certificate for a fixed rule list. Its comparison class is a declared work measure, not machine steps. Its cost measure is that declared measure. The gate-count bound is a lower bound only within NAND straight-line circuits, measured in gate count.

## What this does not say
- The project does not claim to resolve P versus NP. The wave report says: "P versus NP is not settled here." The Lean file for P and NP says the question "is open (Clay problem) and no theorem here bears on it". The atlas README says it "remains an open question".
- P and NP in the Lean are relative to a declared cost model. The degenerate model satisfies every law and has NP inside P, so instantiating the laws does not give the standard classes. That is why OWE-62 exists.
- The source paper keeps its own limits. It calls its ETH material "reported and unchecked", says the manuscript "has not received a fresh complete proof audit", and describes its link between certificates and payment as a reading that "does not bear on its answer". The tag-colouring file adds: "nothing about P versus NP or ETH is claimed."
- The paper's remark that a boundary is crossed between one and two bits of tag holds only "assuming P not equal NP", and rests on an imported theorem.
- The diagonal halting result is about a declared class of deciders. Reading it as undecidability by computable deciders needs OWE-63.
- The counting lower bound is not a bound for arbitrary programs. It is about NAND circuits and gate counts.

## Try this next
Count the settings of a 12-switch box and compare with a polynomial such as 12 cubed. When does the doubling pass it? Hint: look for the first n where 2^n exceeds 100 times (n+1)^2. Then look at tag colouring: a one-bit tag is possible exactly when the graph has no odd cycle, but the project lists the harder two-bit case as imported.

## Words used here
- **Counterpart:** the flip move that returns when done twice and never leaves a mark unchanged.
- **Affine:** built only from differences and constants.
- **Monotone:** switching inputs on never switches the output off.
- **NAND:** the gate "not both"; admitted here, since differences alone cannot give it.
- **Certificate:** a short record a checker can follow to confirm an answer.
- **Cost model:** a declared rulebook that says what each program costs.
- **P and NP (here):** the classes defined inside a declared cost model, not yet shown equal to the standard ones.

## Where this lives
- [Boole from difference](../../../../fm/lean/Math/Computation/BooleFromDifference.lean)
- [Circuit counting](../../../../fm/lean/Math/Computation/CircuitCounting.lean)
- [P and NP over a declared cost model](../../../../fm/lean/Math/Computation/PolyTimeClasses.lean)
- [Tag colouring](../../../../fm/lean/Math/Computation/TagColouring.lean)
- [Diagonal halting](../../../../fm/lean/Math/Computation/DiagonalHalting.lean)
- [Wave report](../../../../dag/derivations/integration/computation_2026-11-11/REPORT.md)
- [Review ledger](../../../../dag/derivations/integration/computation_2026-11-11/REVIEW_LEDGER.md)
- Computation README (`../../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/README.md`, historical path, not in current tree)
- Source paper (`../../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/p_vs_np_and_eth_from_genesis.md`, historical path, not in current tree)
