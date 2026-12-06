# Round 10

Quoted from round 9: "The one next calculation is the coefficient c_13 at height 1600 and at height 3200."

This round attacks those two values and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d7b-3b72-74d1-b3b0-88b2657af502` | proposer | \(c_{13}(1600)=2\) and \(c_{13}(3200)=3\). |
| `01a24d7b-3b72-74d1-b3b0-88c37f54d0f9` | falsifier | The triangle majorant does not evaluate \(c_{13}\). |
| `01a24d7b-3b72-74d1-b3b0-88d168e5e78c` | evaluator | The only new power in \((1600,3200]\) is \(2197=13^3\). |
| `01a24d7b-3b72-74d1-b3b0-88e2bf553bd7` | falsifier | Those two values do not force \(Z(D(3/4,1/2))\). |
| `01a24d7b-3b72-74d1-b3b0-88f73a639988` | authorizer | Names \(c_3\) at \(3200\) and at \(3^8=6561\), and refuses the bound. |
| `01a24d7b-3b73-7802-8475-5dc49258b457` | falsifier | One character does not imply every character. |
| `01a24d7b-3b73-7802-8475-5dd80b0ee480` | evaluator | The integers are a Rust check. A constant stub of `chi4_coeff_of` fails the cross-height assert. |
| `01a24d7b-3b73-7802-8475-5de02fb549d2` | falsifier | A float of \(c_{13}\log 13\) is not the integer \(c_{13}\). |
| `01a24d7b-3b73-7802-8475-5df988ca324b` | proposer | Every power of \(13\) contributes \(+1\). The running sum is \(1,2,3\). |
| `01a24d7b-3b73-7802-8475-5e02d8937e08` | evaluator | The pair \(2,3\) is not a uniform positive floor for \(D(\sigma,1/2)\). |

## Checked fact

`chi4_coeff_of` is the shipped coefficient. The tests `coeff_vector_at_sixteen_hundred` and `coeff_vector_at_thirty_two_hundred` require \(c_{13}(1600)=2\) and \(c_{13}(3200)=3\), and they assert those two calls differ.

Because \(13\equiv 1\pmod 4\), every power satisfies \(\chi_4(13^k)=+1\). The powers through \(3200\) are \(13,169,2197\). Through \(169\) the partial sum is \(2\), and \(2197>1600\), so \(c_{13}(1600)=2\). The new summand at \(3200\) is \(\chi_4(2197)=+1\), so \(c_{13}(3200)=3\). The next power \(28561=13^4\) is greater than \(3200\). All three signs are positive, so this prime supplies no cancellation inside its own coefficient.

Height \(6561\) is not evaluated here. The shipped tests stop at \(3200\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

Attack round 10. The attack was only \(c_{13}\) at heights 1600 and 3200. The strongest checked fact is \(c_{13}(1600)=2\) and \(c_{13}(3200)=3\). The only new summand is \(\chi_4(2197)=+1\), and \(13\equiv 1\pmod 4\). No height above 3200 is evaluated. Naming the next calculation is not a computation of it.

The one next calculation is the coefficient c_3 at height 3200 and at the next power 3^8=6561.

the bound is refused
