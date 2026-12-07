# Round 4

Quoted from round 3: "The one next calculation is the same gap (prime-power sign sum minus primes-only sign sum) at height 1600."

This round attacks that gap and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d70-a291-7fa1-b1f0-56e4eef0c000` | proposer | Gap at \(1600\). |
| `01a24d70-a291-7fa1-b1f0-56fe8287b0d0` | falsifier | Triangle inequality erases the signs that define the gap. |
| `01a24d70-a291-7fa1-b1f0-570a49b10904` | evaluator | \(c_{11}\) moves from \(0\) at \(800\) to \(-1\) at \(1600\) because \(1331=11^3\) contributes \(-1\). |
| `01a24d70-a291-7fa1-b1f0-571877721557` | falsifier | Gap \(11\) does not move \(\sigma=3/4\). |
| `01a24d70-a291-7fa1-b1f0-5726293456e0` | authorizer | Names the gap at \(3200\) and refuses the bound. |
| `01a24d70-a291-7fa1-b1f0-5735b7d6ca9e` | falsifier | One character does not imply every character. |
| `01a24d70-a292-7523-be55-f83bed57d94d` | evaluator | No sorry-free theorem states the bound. |
| `01a24d70-a292-7523-be55-f84bb7e9a895` | falsifier | A float scan is not a proof. |
| `01a24d70-a292-7523-be55-f859f0b88cd0` | proposer | The sign sum flips from \(+5\) at \(800\) to \(-1\) at \(1600\). |
| `01a24d70-a292-7523-be55-f86a6b811dd7` | evaluator | \(269^2=72361>1600\). The count still beats the square root. |

## Checked fact

The shipped test `coeff_vector_at_sixteen_hundred` calls the same functions and requires

\[
x=1600,\quad \mathrm{signed}=-1,\quad \mathrm{count}=269,\quad c_3=0,\quad c_5=4,\quad c_7=-1,\quad c_{11}=-1,\quad c_{13}=2,
\]

\[
\mathrm{coeffSum}=-1,\quad \mathrm{primeSum}=-12,\quad \mathrm{gap}=11,
\]

with \(269^2>1600\), and \(c_{11}(800)\neq c_{11}(1600)\). The gap is \((-1)-(-12)=11\). It grew by \(2\) from its value \(9\) at height \(800\). The sign sum changed sign. Neither change is the bound.

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the same gap (prime-power sign sum minus primes-only sign sum) at height 3200.

the bound is refused
