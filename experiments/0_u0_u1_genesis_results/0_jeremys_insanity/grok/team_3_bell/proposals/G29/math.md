# G29

AuthorityEffect: None. Kill. The obstruction is the statement. Do not convert it into a theorem that a model attains `2√2` or lies in the quantum set.

## Statement

This packet contains no term `2√2` and no equality between `14/5` and `2√2`.

The three correlator tuples

```text
Q2     = (3/5, 3/5, 4/5, −4/5)
S19    = (4/5, 4/5, 4/5, −2/5)
Wigner = (3/5, 4/5, 4/5, −3/5)
```

remain pairwise unequal, and `S` of each equals `14/5`. That common sum is not attainment.

The obstruction witnessed in integers is the strict gap

```text
(14 : Int) * 14 < 8 * (5 * 5),
```

equivalently `196 < 200`, so `(14/5)^2 ≠ 8`. The receipt's slack `8 − 196/25 = 4/25` is the same gap written as a rational. A strict gap refutes ` (14/5)^2 = 8 `. It does not assert the positive sentence "this correlation attains the bound," and it does not assert "this correlation is quantum."

If a decimal comparison is written, its only permitted reading is

```text
14/5 < 2 * 1.4143,
```

labeled a decimal comparison. In cleared form, `1.4143 = 14143/10000` and

```text
(14143/10000)^2 = 200024449/100000000 ≠ 2,
2 * 1.4143 = 28286/10000,
14/5 < 28286/10000    because    140000 < 141430.
```

The sentence `140000 < 141430` is not the sentence `196 < 200`. Neither sentence is a proof of the quantum set.

## Hypotheses

- Integer arithmetic and rational arithmetic, as displayed.
- The three tuples and the receipt fields `chsh`, `chsh_squared`, and `operator_square_slack` are records, not a fresh operator product.
- No hypothesis of this packet supplies a real square root, a Hilbert space, or a definition of the quantum set. A conditional bound proved elsewhere under those hypotheses is not restated here as an attainment.

## Countermodel where a stronger reading fails

Stronger reading: some packet attains Tsirelson's `2√2`, or `14/5 < 2 * 1.4143` proves that the rational witness is in the quantum set, or any one of the three tuples is that attainment because its sum is `14/5`.

Countermodel:

1. `(14/5)^2 = 196/25` and `8 = 200/25`. These rationals differ by `4/25 ≠ 0`. If a surrounding theory defines `(2√2)^2 = 8`, this rational is not that value. This packet does not need to construct `√2` in order to refuse the equality of `196` and `200`.
2. The decimal stand-in fails to be a square root of `2`, because its square is `2.00024449` in decimal, not `2`. A comparison against the stand-in is not a comparison against `2√2`.
3. `S19` has the same sum `14/5` and is specified as `3/5` of the PR box plus `1/5` of the shared-bit model `a = b` plus `1/5` of uniform noise. The monograph says a value below `2√2` does not by itself place that model in the quantum set. Same sum, refused placement. Therefore the sum is not a certificate of the quantum set, for `S19` or for the other two tuples.
4. `chsh(1, 1, 1, −1) = 4` satisfies `4 * 4 > 8`. It is not a stand-in for the missing attainment, and it is not the quantum bound.

The kill is that refusal. There is no positive theorem on the other side of it in this packet.
