# Round 9

Quoted from round 8: "The one next calculation is the coefficient c_11 at height 800 and at height 1600."

This round attacks those two values and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d7a-685e-72f1-aa04-b90d34fe36d1` | proposer | \(c_{11}(800)=0\) and \(c_{11}(1600)=-1\). |
| `01a24d7a-685e-72f1-aa04-b91d6d9e692f` | falsifier | The triangle majorant does not evaluate \(c_{11}\). |
| `01a24d7a-685e-72f1-aa04-b92ff5b7e19e` | evaluator | The only new power in \((800,1600]\) is \(1331=11^3\). |
| `01a24d7a-685e-72f1-aa04-b936ee9158de` | falsifier | Those two values do not force \(Z(D(3/4,1/2))\). |
| `01a24d7a-685e-72f1-aa04-b94092358acf` | authorizer | Names \(c_{13}\) at \(1600\) and at \(3200\), and refuses the bound. |
| `01a24d7a-685e-72f1-aa04-b95741ce5008` | falsifier | One character does not imply every character. |
| `01a24d7a-685e-72f1-aa04-b96492b81f27` | evaluator | The integers are a Rust check. They are not a sorry-free Lean theorem of the bound. |
| `01a24d7a-685e-72f1-aa04-b97d0eb83ce9` | falsifier | A float of \(c_{11}\log 11\) is not the integer \(c_{11}\). |
| `01a24d7a-685e-72f1-aa04-b98fe55626ea` | proposer | Running signs \((-1)^k\) reach \(-1\) at \(1331\). |
| `01a24d7a-685e-72f1-aa04-b99b2f4aa984` | evaluator | The pair \(0,-1\) is not a uniform positive floor for \(D(\sigma,1/2)\). |

## Checked fact

`chi4_coeff_of` is the shipped coefficient. The tests `coeff_vector_at_eight_hundred` and `coeff_vector_at_sixteen_hundred` require \(c_{11}(800)=0\) and \(c_{11}(1600)=-1\), and they assert those two calls differ.

Because \(11\equiv 3\pmod 4\), \(\chi_4(11^k)=(-1)^k\). The powers through \(1600\) are \(11,121,1331\), with signs \(-1,+1,-1\). Through \(121\) the partial sum is \(0\), and \(1331>800\), so \(c_{11}(800)=0\). The new summand at \(1600\) is \(\chi_4(1331)=-1\), so \(c_{11}(1600)=-1\). The next power \(14641=11^4\) is greater than \(1600\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the coefficient c_13 at height 1600 and at height 3200.

the bound is refused
