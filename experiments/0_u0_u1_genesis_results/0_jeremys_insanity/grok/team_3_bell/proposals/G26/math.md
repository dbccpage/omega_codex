# G26

AuthorityEffect: None. Statement, hypotheses, and one countermodel. No operator product is computed here.

## Statement

Write the CHSH combination

```text
S(e00, e01, e10, e11) = e00 + e01 + e10 − e11.
```

Let the three correlator tuples be

```text
Q2     = (3/5, 3/5, 4/5, −4/5)
S19    = (4/5, 4/5, 4/5, −2/5)
Wigner = (3/5, 4/5, 4/5, −3/5).
```

Then

```text
S(S19) = 4/5 + 4/5 + 4/5 − (−2/5) = 14/5,
S(Q2)  = 14/5,
S(Wigner) = 14/5,
```

and `S19 ≠ Q2` as ordered 4-tuples. The packet's own pair is `S19` against `Q2`. The third tuple is stated so the shared sum is not mistaken for a match of those two.

Componentwise, `S19` and `Q2` differ in the first place (`4/5 ≠ 3/5`), the second place (`4/5 ≠ 3/5`), and the fourth place (`−2/5 ≠ −4/5`). They agree in the third place. Agreement in one place is not equality of the tuples.

## Hypotheses

- The four entries are rationals, and `S` is the displayed sum. Nothing else is used to obtain `14/5`.
- `S19` is the section 19.11 list. `Q2` is the receipt list. `Wigner` is the tested list `[3/5, 4/5, 4/5, −3/5]`. Each list keeps the record it came from.
- Equality of tuples means equality in every coordinate. Equality of `S`-values is a separate predicate.

## Countermodel where a stronger reading fails

Stronger reading: one sum `14/5` is one correlator tuple, or the section 19.11 fixture is the Q2 representation because the sums match.

Countermodel: the three tuples above are pairwise unequal and all three have `S`-value `14/5`.

- `Q2 ≠ Wigner` because the second coordinates are `3/5` and `4/5`.
- `S19 ≠ Wigner` because the first coordinates are `4/5` and `3/5`.
- `S19 ≠ Q2` as above.

A further reading also fails: "anything with this sum lies in the quantum set." Section 19.11 specifies `S19` as `3/5` of the PR box plus `1/5` of the shared-bit model `a = b` plus `1/5` of uniform noise, and says a value below `2√2` does not by itself place that model in the quantum set. The shared sum is not that placement. It is not Tsirelson attainment, and it is not the integer inequality `14 * 14 < 8 * 25`, which does not display four correlators at all.
