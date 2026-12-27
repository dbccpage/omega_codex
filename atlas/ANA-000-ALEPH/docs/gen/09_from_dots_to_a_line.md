# From Dots to a Line

> You will picture a ruler that is only ever finitely marked, a few things that stay put as the marks get finer, and one thing that never settles. You will also see exactly where the project stops and the continuous line begins.

## The toy
Take a paper ring, like a bracelet. Mark it with 2 evenly spaced ticks. Make a second ring with 4 ticks, a third with 8, a fourth with 16. Each ring keeps every tick of the one before and adds new ticks halfway between. At every stage you hold a finite thing: you can count the ticks. The smooth circle, with no gaps at all, is never in your hands. It would be what the rings "agree on" if you could go on for ever. The toy cannot show that last step, and neither can the project. That is the point of this page.

## Play with it
1. Take the 8-tick ring. Put a pencil arrow at each tick. For "frequency 1", the arrow at tick x points x steps around a clock face that has 8 positions. The 8 arrows point in 8 evenly spread directions. Lay them tail to head on a table. They close up into a loop. The total push is nothing.
2. Now take frequency 2 on the same ring. The arrows go round twice. Lay them tail to head again. They still cancel. Do the same for frequency 3. The total is nothing every time you try a frequency that is not a multiple of 8.
3. Try frequency 0. Every arrow points the same way. They stack up and the total is 8 arrows long. Divide by the 8 ticks and you get exactly 1. So the average is 1 for frequency 0 and 0 for the others.
4. Here is where the obvious thing fails. On the coarse 2-tick ring, try frequency 2. Both arrows point the same way, so the average is 1, not 0. The coarse ring cannot tell frequency 2 from frequency 0. Move to the 4-tick ring and the 8-tick ring: frequency 2 now averages 0. The answer changed, then stopped changing. For frequency k it stays at "1 for 0, otherwise 0" from the first ring with more ticks than k.
5. Now the number game. At ring n (2^n ticks) write down a whole number t that stays below 2^n and satisfies "3 times t, leftover after dividing by 2^n, is 1". Then, going to the next ring, you may only keep t or add 2^n to it. Working this out by the written rule gives 0, 1, 3, 3, 11, 11, 43. Each entry, cut down to a coarser ring, agrees with the earlier entry. Look at the list for a whole number it could be settling to. It never settles: the numbers keep changing at the next new tick.
6. Last test. Pick any ring and any entry. A whole number with the same leftovers up to that ring exists (the entry itself). So no finite ring can tell this list from the list of an ordinary whole number.

## What you just noticed
Some things you computed stop changing once the ring is fine enough. In the arrow game the normalized total is **stable** from some ring on. Other things do not stop. The list in step 5 is a **thread**: one choice per ring, each choice agreeing with the coarser ring. The list in step 5 is a thread that belongs to no ordinary whole number, yet every finite piece of it looks like one. So the finite rings alone do not tell you "the line is made of whole numbers". That must be declared separately. The failure in step 4 is called **aliasing**: a coarse ring mistakes one frequency for another. The "total of arrows" is a **character sum**.

## What the project actually establishes
| Statement | Status | Where |
|---|---|---|
| On a ring of N ticks every character is a pairing, and characters tell points apart (one factor, and two factors) | PROVED | `FiniteToContinuum.FiniteCyclicDuality`, `lean4/FiniteToContinuum/FiniteCyclicDuality.lean` *(historical path, retired/not in current tree)* |
| A character sum is zero unless the character is trivial (needs no zero divisors) | PROVED | `FiniteToContinuum.CharacterOrthogonality` |
| Countermodel: in the group ring Z[C2] the sum `1 + g` is not zero, so the premise is needed | COUNTERMODEL | same file |
| Given a primitive N-th root, the normalized sum is `[k = 0]` at every level with 2^n above the frequency; the unnormalized sum for k = 0 grows | PROVED | `dyadic_normalized_stabilization`, `dyadic_stabilization`, `DyadicCharacterStabilization.lean` |
| Over the integers there is no primitive 2^n-th root for n at least 2 | PROVED | `no_integer_dyadic_root`, same file |
| The inverse-of-three thread is the thread of no integer; every finite prefix agrees with a natural number | PROVED | `third_thread_not_integer`, `third_prefix_is_natural`, `DyadicDualThreads.lean` |
| Maps commuting with both coboundaries fix the top zero | PROVED | `symmetry_fixes_zero2`, `CochainSymmetry.lean` |
| Interval and trapezoid algebra (for example the trapezoid error on x squared is exactly 1/(6N^2)); the Python checks themselves are not shown correct in Lean | PROVED (anchor); the computations are checks | `EnclosureAlgebra.lean`, `dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md` |
| Selecting the integers inside the thread group, and giving them the discrete topology | OWED (two admissions) | OWE-47 |
| The circle and its integral of characters | OWED | OWE-48 |
| One ring with primitive 2^n-th roots for every n | OWED | OWE-49 |
| A true bound on the error of a named observable | OWED | OWE-50 |

The six modules carry 103 theorems and are core Lean only, with axioms `propext` and `Quot.sound` (`dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md`).

The source programme also contained code that was not carried: for example the experimental float host and two files that import a missing model. The report says 16 source files (8 sources and their custody notes) were deleted on 2026-11-11 with the owner's approval, each carried by a node or listed as not carried, and six files were kept (including `circle_haar.lean`, the only Haar statement, which uses Mathlib). The reports do not mention the commit id; they name main `100541f` as the last commit that has the deleted files.

## What this does not say
- The continuum is not constructed. The circle, the topology and the integral are OWED. That the threads form the 2-adic integers is, in the project's words, "the written argument of the source note, not a constructed object here".
- "The dual is the integers, hence the dual of that is the circle" is a priced input, not a consequence of the finite rings. That is the main finding of the wave.
- Stability holds only for the normalized sum, and only given roots of unity that no ring in the repository yet supplies.
- The interval and extrapolation checks give enclosures only if the declared error constants are true; the Neville output is labelled `UNCERTIFIED_EXTRACTION_PROXY`. Nothing here is a statement about physics.
- The Meron numbers of the legacy sources are not reproduced; the source files that produce them do not run as shipped.

## Try this next
Redo the arrow game on a ring with 6 ticks (not a power of 2) and with frequency 3, then frequency 6. What changes? Hint: the stabilization statement is about rings of 2^n ticks, so ask which rings you would need to compare. Or find the next entries of the step 5 list and check each against "3 times t, leftover is 1".

## Words used here
- **Ring (level):** a finite set of N evenly spaced ticks, here N is a power of 2.
- **Character:** a rule giving each tick an arrow, so that going two ticks gives the two arrows combined.
- **Character sum:** the total of those arrows.
- **Stable:** unchanged from some finer ring onward.
- **Thread:** a choice at every ring that agrees with all coarser rings.
- **Aliasing:** a coarse ring taking two different frequencies for the same one.
- **Admission:** an assumption taken on purpose, with its price written down.

## Where this lives
- [Derivation note](../../../../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md)
- [Wave report](../../../../dag/derivations/08_finite_to_continuum/integration_2026-11-11/REPORT.md)
- [Owed items](../../../../dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md)
- [Finite cyclic duality](../../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean)
- [Character orthogonality](../../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean)
- [Dyadic stabilization](../../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean)
- [Dyadic threads](../../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean)
- [Cochain symmetry](../../../../fm/lean/Math/FiniteToContinuum/CochainSymmetry.lean)
- [Enclosure algebra](../../../../fm/lean/Math/FiniteToContinuum/EnclosureAlgebra.lean)
- Kept Haar statement (Mathlib) (`../../../../../experiments/ana_000_to_continuum/circle_haar.lean`, historical path, not in current tree)
