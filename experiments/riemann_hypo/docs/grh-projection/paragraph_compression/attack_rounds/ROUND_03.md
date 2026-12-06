# Round 3

Quoted from round 2: "The one next calculation is the gap (prime-power sign sum minus primes-only sign sum) at height 800."

This round attacks that gap and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d70-5244-7bc3-b1e9-16a28b4424f3` | proposer | Gap at \(800\): signed \(5\) minus primes-only \(-4\) is \(9\). |
| `01a24d70-5244-7bc3-b1e9-16b642ce10e2` | falsifier | Gap \(9\) being smaller than \(\sqrt{800}\) is not the log-weighted bound. |
| `01a24d70-5245-7fd2-9ad0-bc20108682a2` | evaluator | \(c_5\) moves from \(3\) at \(400\) to \(4\) at \(800\) because \(625=5^4\) contributes \(+1\). |
| `01a24d70-5245-7fd2-9ad0-bc3301346d9a` | falsifier | The gap does not force \(\sigma=3/4\) onto the line. |
| `01a24d70-5245-7fd2-9ad0-bc4995bfbf73` | authorizer | Names the gap at \(1600\) and refuses the bound. |
| `01a24d70-5245-7fd2-9ad0-bc52aa67fcfa` | proposer | The increase \(9-6=3\) is \(\chi_4\) on the new higher powers in \((400,800]\). |
| `01a24d70-5245-7fd2-9ad0-bc6717a38574` | falsifier | A float ratio is not a proof. |
| `01a24d70-5245-7fd2-9ad0-bc7b74e7ea80` | evaluator | No sorry-free theorem states the bound. |
| `01a24d70-5245-7fd2-9ad0-bc841674ed2d` | falsifier | One character does not imply every character. |
| `01a24d70-5245-7fd2-9ad0-bc9588262f4c` | proposer | \(c_3(800)=0\): \(729=3^6\) contributes \(+1\) and cancels the \(-1\) from \(243\). |

## Checked fact

The shipped test `coeff_vector_at_eight_hundred` calls the same functions and requires

\[
x=800,\quad \mathrm{signed}=5,\quad \mathrm{count}=153,\quad c_3=0,\quad c_5=4,\quad c_7=-1,\quad c_{11}=0,\quad c_{13}=2,
\]

\[
\mathrm{coeffSum}=5,\quad \mathrm{primeSum}=-4,\quad \mathrm{gap}=9,
\]

with \(153^2=23409>800\), and \(c_5(400)\neq c_5(800)\). The gap is \(5-(-4)=9\). Powers of \(2\) through \(512=2^9\) contribute \(0\). The gap grew by \(3\) from its value \(6\) at height \(400\). That increase is a finite sign sum of higher powers. It is not \(S(800)\), because each \(\log p\) has been replaced by \(1\) and the prime terms have been subtracted.

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the same gap (prime-power sign sum minus primes-only sign sum) at height 1600.

the bound is refused
