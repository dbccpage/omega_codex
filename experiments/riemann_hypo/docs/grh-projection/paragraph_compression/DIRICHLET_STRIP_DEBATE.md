# Dirichlet strip debate

Twenty-four attributed turns. Roles: proposer, evaluator, falsifier, authorizer. A claim is accepted only when it names a declaration in `DirichletC0.lean`. The strip candidate has no such declaration, so it is refused. The t-shirt line is only the proved identity.

## Turns

### Turn 1 — Proposer

Candidate, marked refused. For every integer \(q \ge 1\), every complex Dirichlet character \(\chi \bmod q\), and every \(\rho = \beta + it\), the proposer asks the kernel to accept \(0 < \beta < 1\) and \(L(\rho, \chi) = 0\) implies \(Z(D(\beta, 1/2))\). No declaration in `DirichletC0.lean` states that. Refused.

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

Repair, marked refused. The two cycle systems at \(q = 8\) carry the same flags `exactRecovery` and `costPreservingReversal`. The proposer claims the flags determine the readout.

### Turn 12 — Falsifier

Countermodel `same_flags_do_not_determine_readout`. `quantity` of the keep cycle at \(q = 8\) is \(0\), and `quantity` of the drop cycle is \(-1\). The formulas are \((1 - 8/q)/(1 - 16/q)\) and \(1/(1 - 16/q)\). Same flags, different readouts.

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

Accepts `quantity_separates_both_controls`. One arithmetic quantity, `quantity`, reads \(0\) on \(\{1/2, 1/2\}\), \(1/8\) on \(\{1/4, 3/4\}\), \(0\) on the keep cycle at \(q = 8\), and \(-1\) on the drop cycle. The flags are not that quantity.

### Turn 19 — Proposer

Repair, marked refused. Truncated `Nat` subtraction is the detector \(D\). In particular \((49 : \mathrm{Nat}) - 56\) is offered as evidence that the integer gap is \(0\).

### Turn 20 — Falsifier

Countermodel `truncated_sub_is_not_D`. The truncated difference prints \(0\), while `DNat 49 56 = 7` and \(\neg Z_{\mathbb{N}}(DNat\ 49\ 56)\). `truncationReport` prints `truncatedNat 0 detector 7`.

### Turn 21 — Falsifier

`chi4_prime_sum_to_twenty` survives as an integer identity: the signed sum of \(\chi_4\) on primes through \(20\) equals \(-1\). The attack that this bound is \(|\sum_{n \le x} \Lambda(n) \chi_4(n)| \le C_\varepsilon x^{1/2 + \varepsilon}\) is refused. The finite sum does not quantify \(x\) or \(\varepsilon\). The proved theorem survived. The analytic bound did not.

### Turn 22 — Evaluator

`conjugate_character_differs` shows \(i\) is not fixed by conjugation and \(i^2 = -1\). `finite_euler_factor_nonzero` shows the rational \(1 - 1/2 \ne 0\). `principal_mod_two_euler_marker` keeps the principal character modulo \(2\) equal to \(0\) at \(n = 2\) and \(1\) at \(n = 1\). These are not the functional equation, not the analytic Euler product, and not a deletion of the pole at \(s = 1\) or of the negative even zeros. Those analytic steps stay refused.

### Turn 23 — Falsifier

`total_zero_iff_all_on_line` survived. The off-line pair was the attack. Its total is \(1/8\), not \(0\), which is what the theorem requires when a point leaves \(1/2\). No countermodel to this theorem was found. `reflection_preserves_displacement` likewise survived: reflection preserves \(D\) and does not move a point onto the line.

### Turn 24 — Authorizer

The strongest kernel-checked theorems are `shirt_identity`, `displacement_zero_iff`, `half_lt_not_Z`, and `total_zero_iff_all_on_line`, together with `quantity_separates_both_controls`. The checks that were run are the Init proofs and the two control evaluations. Still unrun is any identification of a complex zero of \(L(\,\cdot\,, \chi)\) with a rational real part. The countermodel that still satisfies the proved terms is \(\sigma = 3/4\), where \(D(3/4, 1/2) = 1/16\) and \(Z\) fails. The one next calculation is \(|\sum_{n \le x} \Lambda(n) \chi_4(n)| \le C_\varepsilon x^{1/2 + \varepsilon}\).

The missing implication, which is not a theorem of this file, is: for every integer \(q \ge 1\), every Dirichlet character \(\chi \bmod q\), and every real \(\beta, t\), \(0 < \beta < 1\) and \(L(\beta + it, \chi) = 0\) imply \(Z(D(\beta, 1/2))\). Citing the frozen endpoint proofs would not be a new derivation, and this debate does not use them as inputs. `CLAIM-RH` stays open.

the strip is refused

## T-shirt equation

The authorizer refused the strip, so the shirt prints only `shirt_identity`.

∀σ:ℚ, Z(D(σ,1/2)) ↔ σ=1/2
