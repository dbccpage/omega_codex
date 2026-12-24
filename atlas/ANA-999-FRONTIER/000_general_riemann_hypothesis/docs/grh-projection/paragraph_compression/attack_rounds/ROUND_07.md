# Round 7

Quoted from round 6: "The one next calculation is the coefficient \(c_5\) at height 400 and at height 800."

This round attacks those two values and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d71-823b-7671-b6f4-14191645ce29` | proposer | \(c_5(400)=3\) and \(c_5(800)=4\). The difference is \(\chi_4(625)\). |
| `01a24d71-823b-7671-b6f4-1424638531ef` | falsifier | Every power of \(5\) contributes \(+1\). Growth of one coefficient is not square-root cancellation. |
| `01a24d71-823b-7671-b6f4-143a65e4805e` | evaluator | The only power of \(5\) in \((400,800]\) is \(625=5^4\). |
| `01a24d71-823b-7671-b6f4-1445e3f895d2` | authorizer | Names \(c_7\) at \(200\), \(400\), and \(3200\), and refuses the bound. |
| `01a24d71-823b-7671-b6f4-1456aac4f308` | falsifier | \(c_5\) does not move \(D(3/4,1/2)\) off \(1/16\). |
| `01a24d71-823b-7671-b6f4-1464e597e213` | evaluator | No sorry-free theorem states the bound. |
| `01a24d71-823b-7671-b6f4-1477d11e6f43` | falsifier | One prime is not the full sum. |
| `01a24d71-823b-7671-b6f4-1483f072c941` | proposer | Powers \(5,25,125,625\) are all \(+1\) under \(\chi_4\). |
| `01a24d71-823b-7671-b6f4-1497191bbca1` | falsifier | Replacing the integers \(3\) and \(4\) by a float is not the identity. |
| `01a24d71-823b-7671-b6f4-14a644fbff03` | evaluator | A monotone coefficient is not a uniform gap for \(D(\sigma,1/2)\). |

## Checked fact

`chi4_coeff_of` is the shipped coefficient. The tests `coeff_vector_at_four_hundred` and `coeff_vector_at_eight_hundred` require \(c_5(400)=3\) and \(c_5(800)=4\), and they assert those two calls differ.

Because \(5\equiv 1\pmod 4\), every power satisfies \(\chi_4(5^k)=+1\). The powers through \(800\) are \(5,25,125,625\). The partial sum through \(125\) is \(3\), and \(625>400\), so \(c_5(400)=3\). The single new summand at \(800\) is \(\chi_4(625)=+1\), so \(c_5(800)=4\). The next power \(3125=5^5\) is greater than \(800\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the coefficient \(c_7\) at heights 200, 400, and 3200.

the bound is refused
