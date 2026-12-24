# Dirichlet strip debate

**Statement** For every supplied rational $\sigma$, $(\sigma-1/2)^2=0$ exactly when $\sigma=1/2$. A finite list has zero total squared displacement exactly when every entry equals $1/2$.

**Holds On (Terms)** The Lean carrier is rational. The cycle flags, geometric scale and finite character values in the 24 turns below are supplied inputs.

**Discharges / Extends** `shirt_identity` names the scalar equivalence. `total_zero_iff_all_on_line` proves the finite-list form. The four roles below record which proposed implications the declarations support.

**Counterexamples / Excluded Scope** The rational controls test the proposed inferences. Locating the real parts of zeros of complex Dirichlet $L$-functions remains open on this route.

**Lean / Rust / Receipt Pointers** [Lean declarations](DirichletC0.lean) · [Degree-zero controls](DIRICHLET_C0.md) · [Character-sum proofs and Rust replay](CHI4_LAMBDA.md) · [Public identity](TSHIRT.txt)

countermodel: The reflected rational pair $\{1/4,3/4\}$ has mean $1/2$ and total squared displacement $1/8$.

obstructs: Reflection symmetry and the mean alone do not force the displacement of each coordinate to vanish.

## Turns

### Turn 1 — Proposer

Candidate, marked refused. For every integer \(q \ge 1\), every complex Dirichlet character \(\chi \bmod q\), and all real \(\beta,t\), the proposed implication is that \(0 < \beta < 1\) and \(L(\beta+it, \chi)=0\) imply \((\beta-1/2)^2=0\) in \(\mathbb R\). No declaration in `DirichletC0.lean` states that. Refused.

### Turn 2 — Proposer

The proved identity is `displacement_zero_iff`: for every rational \(\sigma\), \(Z(D(\sigma, 1/2))\) if and only if \(\sigma = 1/2\). Here \(D(u, v) = (u - v)^2\) and \(Z(r)\) means \(r = 0\).

### Turn 3 — Evaluator

Accepts `displacement_zero_iff`. The proof rewrites \(D\) as a square, uses `mul_self_eq_zero` and `sub_eq_zero`, and imports only Init. It does not mention an \(L\)-value.

### Turn 4 — Proposer

`shirt_identity` is the same biconditional, named so the public line has one declaration: `Z (D σ (1/2)) ↔ σ = 1/2`.

### Turn 5 — Evaluator

Accepts `shirt_identity` as a rename of `displacement_zero_iff`. The evaluator does not accept it as the strip. The hypothesis \(L(\rho, \chi) = 0\) is not in the statement.

### Turn 6 — Proposer

`half_lt_not_Z` says that if \(1/2 < \sigma\), then \(\neg Z(D(\sigma, 1/2))\).

### Turn 7 — Evaluator

Accepts `half_lt_not_Z`. It is `displacement_zero_iff` plus `Rat.ne_of_lt`. A rational to the right of \(1/2\) is off the line. That still does not say a zero of \(L\) cannot sit there.

### Turn 8 — Proposer

Repair, marked refused. Reflection \(\sigma \mapsto 1 - \sigma\) preserves \(D\) (`reflection_preserves_displacement`), and both test pairs have mean \(1/2\) (`both_pairs_have_mean_half`). The proposer claims those two facts force every real part onto \(1/2\).

### Turn 9 — Falsifier

Countermodel `reflection_mean_countermodel`. The pair \(\{1/4, 3/4\}\) is reflection-closed, its mean is \(1/2\), and `quantity` of that displacement record is \(1/8\), not \(0\). Also \(\neg Z(D(1/4, 1/2))\). The Lean file evaluates this.

### Turn 10 — Evaluator

Accepts `reflection_mean_countermodel` and `off_line_displacement_total`. The mean-and-reflection repair is dead.

### Turn 11 — Proposer

Repair, marked refused. The two cycle systems at geometric scale \(u=16^{3/4}=8\) carry the same flags `exactRecovery` and `costPreservingReversal`. The proposer claims the flags determine the readout.

### Turn 12 — Falsifier

Countermodel `same_flags_do_not_determine_readout`. `quantity` of the keep cycle at geometric scale \(u=16^{3/4}=8\) is \(0\), and `quantity` of the drop cycle is \(-1\). The formulas are \((1 - 8/u)/(1 - 16/u)\) and \(1/(1 - 16/u)\). Same flags, different readouts.

### Turn 13 — Proposer

Repair, marked refused. `falseStripZero` says that every rational \(\sigma\) with \(1/2 < \sigma < 1\) satisfies \(Z(D(\sigma, 1/2))\).

### Turn 14 — Falsifier

Countermodel `strip_zero_inequality_countermodel` and `falseStripZero_fails`. At \(\sigma = 3/4\), one has \(1/2 < 3/4 < 1\), \(D(3/4, 1/2) = 1/16\), and \(\neg Z(D(3/4, 1/2))\). The universal strip-shaped arithmetic claim is false. This point still satisfies every proved identity, because those identities do not assert \(Z\) off the line.

### Turn 15 — Evaluator

Accepts `falseStripZero_fails`. The evaluated witness is inside the open interval, so the refused universal claim is not a boundary trick.

### Turn 16 — Proposer

Repair, marked refused. There exists \(\varepsilon > 0\) such that every rational \(\sigma > 1/2\) satisfies \(\varepsilon \le D(\sigma, 1/2)\).

### Turn 17 — Falsifier

Countermodel `no_uniform_positive_gap`. For every \(\varepsilon > 0\), \(\delta = \varepsilon/(\varepsilon + 1)\) and \(\sigma = 1/2 + \delta\) give \(D(\sigma, 1/2) = \delta^2 < \varepsilon\).

### Turn 18 — Evaluator

Accepts `quantity_separates_both_controls`. One arithmetic quantity, `quantity`, reads \(0\) on \(\{1/2, 1/2\}\), \(1/8\) on \(\{1/4, 3/4\}\), \(0\) on the keep cycle at geometric scale \(u=16^{3/4}=8\), and \(-1\) on the drop cycle. The flags are not that quantity.

### Turn 19 — Proposer

Repair, marked refused. Truncated `Nat` subtraction is the detector \(D\). In particular \((49 : \mathrm{Nat}) - 56\) is offered as evidence that the integer gap is \(0\).

### Turn 20 — Falsifier

Countermodel `truncated_sub_is_not_D`. The truncated difference prints \(0\), while `DNat 49 56 = 7` and \(\neg Z_{\mathbb{N}}(DNat\ 49\ 56)\). `truncationReport` prints `truncatedNat 0 detector 7`.

### Turn 21 — Falsifier

`chi4_prime_sum_to_twenty` gives \(-1\) for the signed sum over primes through \(20\). Including higher prime powers gives \(0\) at the same cutoff. The finite checks omit the weights \(\log p\) and give no asymptotic estimate.

### Turn 22 — Evaluator

`conjugate_character_differs` shows \(i\) is not fixed by conjugation and \(i^2 = -1\). `finite_euler_factor_nonzero` shows the rational \(1 - 1/2 \ne 0\). `principal_mod_two_euler_marker` keeps the principal character modulo \(2\) equal to \(0\) at \(n = 2\) and \(1\) at \(n = 1\). The analytic functional equation and Euler product remain outside these finite checks. The pole at \(s=1\) concerns principal characters. The locations of trivial zeros depend on character parity.

### Turn 23 — Falsifier

`total_zero_iff_all_on_line` survived. The off-line pair was the attack. Its total is \(1/8\), not \(0\), which is what the theorem requires when a point leaves \(1/2\). No countermodel to this theorem was found. `reflection_preserves_displacement` likewise survived: reflection preserves \(D\) and does not move a point onto the line.

### Turn 24 — Authorizer

Lean checks `shirt_identity`, `total_zero_iff_all_on_line` and `quantity_separates_both_controls`. At the supplied coordinate \(3/4\) the displacement is \(1/16\). This refutes the inference from interval membership alone. The example supplies only the coordinate. `five_coordinates_repeat_the_obstruction` gives the same total \(1/16\) after adjoining four copies of \(1/2\). The separate `four_is_square_of_prime_two` checks that \(2\) is prime and its square \(4\) is composite.

The open implication is over real \(\beta,t\). For every integer \(q\ge1\) and Dirichlet character \(\chi\bmod q\), the hypotheses \(0<\beta<1\) and \(L(\beta+it,\chi)=0\) must imply \(\beta=1/2\). The analytic problem allows arbitrary real parts in the strip. The weighted square-root estimate for \(\chi_4\) is one open arithmetic case. The finite sums above leave `CLAIM-RH` open. [Weighted target and finite replay](CHI4_LAMBDA.md)

the strip is refused

## T-shirt equation

The authorizer refused the strip, so the shirt prints only `shirt_identity`.

∀σ:ℚ, Z(D(σ,1/2)) ↔ σ=1/2
