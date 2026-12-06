# Round 8

Quoted from round 7: "The one next calculation is the coefficient \(c_7\) at heights 200, 400, and 3200."

This round attacks those three values and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d79-33cc-7470-8799-5a7c984e98bd` | proposer | \(c_7\) at \(200\), \(400\), and \(3200\). |
| `01a24d79-33ce-70a2-946a-fdf3165c918e` | falsifier | The triangle majorant does not evaluate \(c_7\). |
| `01a24d79-33ce-70a2-946a-fe0efe6a4943` | evaluator | The only new powers are \(343=7^3\) and \(2401=7^4\). |
| `01a24d79-33ce-70a2-946a-fe1826ca9fa4` | falsifier | Three values of \(c_7\) do not force \(Z(D(3/4,1/2))\). |
| `01a24d79-33ce-70a2-946a-fe21c96d5af4` | authorizer | Names \(c_{11}\) at \(800\) and at \(1600\), and refuses the bound. |
| `01a24d79-33ce-70a2-946a-fe336bda22b2` | falsifier | One character does not imply every character. |
| `01a24d79-33ce-70a2-946a-fe4d077942a9` | evaluator | The integers are a Rust check. They are not a sorry-free Lean theorem of the bound. |
| `01a24d79-33ce-70a2-946a-fe5ad16bd1e3` | falsifier | A float of \(c_7\log 7\) is not the integer \(c_7\). |
| `01a24d79-33ce-70a2-946a-fe64a734fb02` | proposer | Running signs \((-1)^k\) return to \(0\) at \(2401\). |
| `01a24d79-33ce-70a2-946a-fe7748ec6f86` | evaluator | \(c_7\in\{0,-1,0\}\) is not a uniform positive floor for \(D(\sigma,1/2)\). |

## Checked fact

`chi4_coeff_of` is the shipped coefficient. The tests `coeff_vector_at_two_hundred`, `coeff_vector_at_four_hundred`, and `coeff_vector_at_thirty_two_hundred` require

\[
c_7(200)=0,\qquad c_7(400)=-1,\qquad c_7(3200)=0.
\]

Because \(7\equiv 3\pmod 4\), \(\chi_4(7^k)=(-1)^k\). The powers are \(7,49,343,2401\), with signs \(-1,+1,-1,+1\). Through \(49\) the partial sum is \(0\), and \(343>200\), so \(c_7(200)=0\). The new summand at \(400\) is \(\chi_4(343)=-1\), so \(c_7(400)=-1\). The new summand at \(3200\) is \(\chi_4(2401)=+1\), so \(c_7(3200)=0\). The next power \(16807=7^5\) is greater than \(3200\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\).

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the coefficient c_11 at height 800 and at height 1600.

the bound is refused
