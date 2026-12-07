# Round 5

Quoted from round 4: "The one next calculation is the same gap (prime-power sign sum minus primes-only sign sum) at height 3200."

This round attacks that gap and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d70-a292-7523-be55-f873ebe686f5` | proposer | Gap at \(3200\): \(10-(-7)=17\). It grew by \(6\) from the gap \(11\) at \(1600\). |
| `01a24d70-a292-7523-be55-f882bec025d9` | falsifier | A count with \(478^2>3200\) shows only that the unsigned majorant sits above \(\sqrt{3200}\). |
| `01a24d70-a292-7523-be55-f8965ee006f2` | evaluator | \(c_3(3200)=-1\) and \(c_{13}(3200)=3\). |
| `01a24d70-a292-7523-be55-f8ae81946197` | falsifier | Gap \(17\) does not imply \(Z(D(3/4,1/2))\). |
| `01a24d70-a292-7523-be55-f8b19704aadc` | authorizer | Names \(c_3\) at \(200\) and at \(400\), and refuses the bound. |
| `01a24d70-a292-7523-be55-f8c021333c5b` | falsifier | One character does not imply every character. |
| `01a24d70-a292-7523-be55-f8d5ac75ba84` | evaluator | No sorry-free theorem states the bound. |
| `01a24d70-a292-7523-be55-f8ef33ca00ce` | falsifier | A float scan is not a proof. |
| `01a24d70-a292-7523-be55-f8f888db21d1` | proposer | The sign sum is positive again: \(10\) at \(3200\), against \(-1\) at \(1600\). |
| `01a24d70-a292-7523-be55-f901530f9a41` | evaluator | \(478^2>3200\). |

## Checked fact

The shipped test `coeff_vector_at_thirty_two_hundred` calls the same functions and requires

\[
x=3200,\quad \mathrm{signed}=10,\quad \mathrm{count}=478,\quad c_3=-1,\quad c_5=5,\quad c_7=0,\quad c_{11}=-1,\quad c_{13}=3,
\]

\[
\mathrm{coeffSum}=10,\quad \mathrm{primeSum}=-7,\quad \mathrm{gap}=17,
\]

with \(478^2>3200\). The gap is \(10-(-7)=17\). It is the sign sum of \(\chi_4\) on higher prime powers \(p^k\le 3200\) with \(k\ge 2\). It is not \(S(3200)\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the coefficient \(c_3\) at height 200 and at height 400 (the jump across \(243=3^5\)).

the bound is refused
