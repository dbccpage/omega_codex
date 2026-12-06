# Slice C stall at C2

C2 is not proved. C3, C4, and C5 were not started. No numerical search was run, and no exact algebraic counterexample was produced.

## Unresolved statement

Slice C, Section 2, lines 83–97. Let H be a dephased 6×6 complex Hadamard. For every pair of distinct rows r ≠ s, the quotient tuple u_c = conj(H_rc) * H_sc is, up to one global phase, either

- (a) each cube root of unity twice, or
- (b) a rotated regular hexagon {l, −l, lm, −lm, lm², −lm²}.

No other closed unit hexagon occurs. A proof has to use the column-sum constraints. The row condition alone leaves a 4-real-parameter family of zero-sum unit 6-tuples.

## Last verified result

`lake build MUB.ConditionalGap` from `experiments/mub_derivations/lean4` completed with exit 0. The module has zero `sorry` and zero `axiom`.

C0 proves one conditional theorem, `conditional_gap`, for every rational `Reading` whose gram defect is zero and which satisfies `ResidualLower`. A `Reading` is a map `Fin 126 → Rat` plus a rational gram defect. The theorem does not quantify over orthonormal bases of `ℂ^6`. Gram defect zero is not orthonormality, and `1/√6` is not a value of the type.

The only field of `ResidualLower` is the residual inequality

`1 / 10^(12756 * 9^156) ≤ residual10`.

The formal eta is the original slice value `10^(-6400 * N)`, with `N = 9^156`. `proof.md` states the sharpened `10^(-6379 * N)`. This development does not use that sharpened exponent. The conclusion is that some coordinate of the rational reading differs from `1/6` by more than eta. The proof route is: if every absolute deviation is at most `2 * eta`, the residual is strictly below that lower bound.

C1, over a commutative star ring with injective natural-number cast, proves the dephased identities that are actually true: the first row sum and the first column sum are the ring's 6; every other row sum and column sum is zero; each row quotient is a unit and, for distinct rows, the quotient sum is zero (row orthogonality only); `S_00` equals the ring's 6, so its squared modulus is 36, which is not 1. Two fully dephased Hadamards are therefore not a complex Hadamard pair with every cross sum of modulus 1.

`fourier_column_opposite` proves that a vanishing order-3 Fourier sum forces `d1 j = - d0 j`. That is the bridge step from `proof.md` Section 2. It does not classify order-6 row quotients.

## Why this is not CET

Row-sum vanishing, quotient sums, and one Fourier inversion do not exclude a generic unit hexagon. The column-sum constraints are proved as separate identities and are not consumed as a classification. Sun's Theorem 8.2 and the identification of `10μ` as a root of the critical determinant are not theorems.

The geometric clock-extraction sentence is unresolved. For every ordered exact mutually unbiased triple of orthonormal bases of `ℂ^6`, the sentence asks for a relabeling, a global unitary, and unit phases such that the gauged triple is `(I, K_ξ, V)` and the six rays of `V` are setwise invariant under `D = diag_j(ω^j I_2)`. The missing positivity step is Sun's Theorem 8.2 applied to the assumed normal form `(I, K_ξ, V)` with the six rays of `V` setwise `D`-invariant, after the Section 0 bridge (gauge, flattening, Fourier inversion, and the `K_ξ` form). The order-6 quotient dichotomy is the separate unresolved C2 statement (Section 2, lines 83–97), not a premise of applying an assumed clock. Neither that positivity step nor the quotient dichotomy is proved in this module.

The multivariate face and critical identities are also not proved. The missing coefficient identity, on the face of `F` cut out by the standard-basis and dephasing coordinates, is

`x_i^9 = -t^{-1} * ∂F_S/∂x_i`,

together with the equality of coefficients obtained by substituting that right-hand side for every factor `x_i^9` in the cleared critical polynomial. `cleared_critical` is only the univariate derivative identity `deriv(10*f + t*x^10) = 10*(deriv f + t*x^9)`. `positive_rat_root_lower` is a univariate rational-root bound. It is not applied to the residual polynomial and is not a lower bound for a real number `10μ`.

`ResidualLower` is the open input of `conditional_gap`. It is the residual inequality above, not the geometric sentence.
