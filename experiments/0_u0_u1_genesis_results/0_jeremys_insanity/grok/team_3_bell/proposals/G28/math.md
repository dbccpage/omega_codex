# G28

AuthorityEffect: None. Pairwise inequality of three tuples. Two inequalities left as two statements. One score left as a score.

## Statement

Let

```text
Q2     = (3/5, 3/5, 4/5, −4/5)
S19    = (4/5, 4/5, 4/5, −2/5)
Wigner = (3/5, 4/5, 4/5, −3/5)
```

and let `S` be `e00 + e01 + e10 − e11`. Then

```text
Q2 ≠ S19,    Q2 ≠ Wigner,    S19 ≠ Wigner,
```

while

```text
S(Q2) = S(S19) = S(Wigner) = 14/5.
```

The three correlator tuples are different objects that can share a sum.

Separately, these two statements are not the same statement, and neither statement is one of the three tuples:

```text
(14 : Int) * 14 < 8 * (5 * 5)
(14 : Int) > 2 * 5
```

The first is `196 < 200`. The second is `14 > 10`. A comparison of `196` with `200` does not display the pair `(14, 10)`, and a comparison of `14` with `10` does not display the pair `(196, 200)`.

The fifth object is the isotropic score. It is the rational `score isotropic = 14/5` attached to the constant loss `3/20`. That rational equals `S(Q2)` and is not equal to the tuple `Q2`, because a rational is not a 4-tuple. The loss list `(3/20, 3/20, 3/20, 3/20)` differs from all three correlator tuples.

## Hypotheses

- Tuple inequality is inequality of ordered 4-tuples of rationals.
- The two integer sentences stay two sentences. Proving both is not a definition that they are one predicate, and it is not a definition that either predicate is a matrix.
- No hypothesis supplies a density operator, a trace, or an identification map from a true integer comparison onto a correlator list.

## Countermodel where a stronger reading fails

Stronger reading: equal CHSH sums identify the five objects, or the two true inequalities are one object and that object is a density matrix.

Countermodel, in coordinates:

| pair | witness of inequality | shared numeral, if any |
| --- | --- | --- |
| `Q2` vs `S19` | first coordinate `3/5 ≠ 4/5` | both have `S = 14/5` |
| `Q2` vs `Wigner` | second coordinate `3/5 ≠ 4/5` | both have `S = 14/5` |
| `S19` vs `Wigner` | fourth coordinate `−2/5 ≠ −3/5` | both have `S = 14/5` |
| either tuple vs `14 * 14 < 8 * 25` | one is a 4-tuple; the other compares `196` and `200` | the square gap is about `(14/5)^2` and `8`, not a tuple |
| `14 * 14 < 8 * 25` vs `14 > 2 * 5` | the integer pairs are `(196, 200)` and `(14, 10)` | none that makes the sentences identical |
| isotropic score vs `Q2` | a score is one rational; `Q2` has four | both numerals can be `14/5` |

The integer sentence `14 * 14 < 8 * 25` has no matrix entries. Calling it a density matrix adds a type the sentence does not have. The PR integers `4 * 4 > 8` show a third comparison that is neither of the two inequalities and is not a tuple with sum `14/5`.
