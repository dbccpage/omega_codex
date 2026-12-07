# Round 6

Quoted from round 5: "The one next calculation is the coefficient \(c_3\) at height 200 and at height 400 (the jump across \(243=3^5\))."

This round attacks those two values and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d71-823b-7671-b6f4-137d6c2df376` | proposer | \(c_3(200)=0\) and \(c_3(400)=-1\). The difference is \(\chi_4(3^5)\). |
| `01a24d71-823b-7671-b6f4-1384276e4760` | falsifier | Two values of \(c_3\) do not put a real part on the critical line. |
| `01a24d71-823b-7671-b6f4-139e217b6bb5` | evaluator | \(3\equiv 3\pmod 4\), so \(\chi_4(3^k)=(-1)^k\). |
| `01a24d71-823b-7671-b6f4-13a0391942c3` | authorizer | Names \(c_5\) at \(400\) and at \(800\), and refuses the bound. |
| `01a24d71-823b-7671-b6f4-13babcea58f3` | falsifier | The triangle inequality does not evaluate \(c_3\). |
| `01a24d71-823b-7671-b6f4-13ccab2c1751` | evaluator | No sorry-free theorem states the bound. |
| `01a24d71-823b-7671-b6f4-13d95f76f1be` | falsifier | One character does not imply every character. |
| `01a24d71-823b-7671-b6f4-13e6a2d4b129` | proposer | \(81=3^4\) is inside both heights and contributes \(+1\). \(243=3^5\) is inside only \(400\). |
| `01a24d71-823b-7671-b6f4-13fa803ad588` | falsifier | A float scan is not a proof. |
| `01a24d71-823b-7671-b6f4-140d3a2c3122` | evaluator | One power is not the full sum \(S(x)\). |

## Checked fact

`chi4_coeff_of` is the shipped coefficient. The tests `coeff_vector_at_two_hundred` and `coeff_vector_at_four_hundred` require \(c_3(200)=0\) and \(c_3(400)=-1\), and they assert those two calls differ.

The powers of \(3\) are \(3,9,27,81,243,729\). Their signs under \(\chi_4\) are \(-1,+1,-1,+1,-1,+1\). Through \(81\) the partial sum is \(0\), and \(243>200\), so \(c_3(200)=0\). The single new summand at \(400\) is \(\chi_4(243)=-1\), so \(c_3(400)=-1\). The next power \(729=3^6\) is greater than \(400\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the coefficient \(c_5\) at height 400 and at height 800.

the bound is refused
