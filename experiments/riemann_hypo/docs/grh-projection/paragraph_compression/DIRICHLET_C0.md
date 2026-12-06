# Degree-zero displacement for Dirichlet zeros

For every integer \(q \ge 1\), every complex Dirichlet character \(\chi \bmod q\), and every \(\rho = \beta + it\),

\[
0 < \beta < 1,\qquad L(\rho,\chi) = 0
\quad\Longrightarrow\quad
Z\bigl(D(\beta,\tfrac12)\bigr),
\qquad
D(u,v) = (u-v)^2,
\qquad
Z(r) \iff r = 0.
\]

This implication is not proved. The five frozen endpoint types stay the comparison target and are not redefined: right-half-plane nonvanishing, with the principal-character exception at \(s = 1\); zeros on the critical line for every character; the same statement for primitive characters; and the two zeta specializations `RiemannHypothesis` and `RiemannZetaZerosOnLine`, the second of which keeps the pole at \(s = 1\) and the negative even zeros. Conjugation of characters in the functional equation, and the finite Euler factors in primitive descent, stay part of that target. Reaching any of the five by citing `New.grh`, `New.zeros_on_line`, or `New.zeta_zeros_on_line` is not a derivation. This note does not cite those theorems as inputs. The files under `experiments/riemann_hypo/lean4/grh-compact/src` are unchanged. `CLAIM-RH` in `experiments/riemann_hypo/docs/CURRENT_STATUS.md` stays open.

The repository's 3,000-token atlas packet is not present. The paragraph-compression readme already records that the Atlas CLI and the offline sqlite cache were unavailable. The pinned local sources are `Statements.lean`, `Main.lean`, `PrimeMomentDisplacement.lean`, the necklace at \(s = 3/4\) in `DualAccountAmplification.lean`, and the DDC modules under `code/rust/wdp/ddc`.

## Decisive inequality

**Theorem** (`half_lt_not_Z`, `displacement_zero_iff`). For every rational \(\sigma\),

\[
Z\bigl(D(\sigma,\tfrac12)\bigr) \iff \sigma = \tfrac12.
\]

In particular, \(1/2 < \sigma\) implies \(\neg Z(D(\sigma, 1/2))\).

**Proof.** \(D(\sigma, 1/2) = (\sigma - 1/2)^2\). For every rational \(a\), \(a \cdot a = 0\) if and only if \(a = 0\) (`mul_self_eq_zero`, from `Rat.mul_eq_zero`), and \(a - b = 0\) if and only if \(a = b\) (`sub_eq_zero`, from `Rat.sub_add_cancel`). Squares are nonnegative (`mul_self_nonneg`, from `Rat.mul_nonneg` and `Rat.le_total`). The strict inequality \(1/2 < \sigma\) forbids \(\sigma = 1/2\) (`Rat.ne_of_lt`).

**How the inequality would exclude every hypothetical \(\beta > 1/2\).** Suppose \(0 < \beta < 1\), \(\beta\) is rational, \(\beta > 1/2\), and \(L(\beta + it, \chi) = 0\). The missing implication below would give \(Z(D(\beta, 1/2))\). The theorem would then force \(\beta = 1/2\). The gap \(\beta - 1/2\) may be any positive rational. The proof never divides by a fixed \(\varepsilon\).

The uniform strengthening is false (`no_uniform_positive_gap`). There is no rational \(\varepsilon > 0\) such that every rational \(\sigma > 1/2\) satisfies \(\varepsilon \le D(\sigma, 1/2)\). Given \(\varepsilon > 0\), the witness is

\[
\sigma = \tfrac12 + \frac{\varepsilon}{\varepsilon + 1}.
\]

Then \(1/2 < \sigma\) and \(D(\sigma, 1/2) < \varepsilon\). A fixed positive budget cannot see every off-line rational, however small the gap is. The pointwise failure of \(Z\) still holds for each such \(\sigma\).

**Multiset form** (`total_zero_iff_all_on_line`). For every finite list of rationals, the sum of \(D(\sigma, 1/2)\) is zero if and only if every entry equals \(1/2\). A sum of nonnegative rationals vanishes if and only if each term does (`sum_eq_zero_iff`, `add_eq_zero_of_nonneg`). An off-line point cannot hide inside a cancelling total at degree zero.

## The \(C^0\) quantity

Degree \(k = 0\). One record carries one rational. The presentation index \(n\) enumerates records. \(S(0)\) expresses that rational, what a symmetry preserves, and the demand that remains. It does not express the ordinate \(t\), a second presentation, or a triangle of comparisons. No cochain is built: a \(C^1\) comparison and a \(C^2\) triangle are not adopted, because the obstruction below is an invariant and an indistinguishable pair, not a cocycle.

The arithmetic quantity is `quantity`, available for a genuine Dirichlet character. A record is either

* a finite list of rational real parts of hypothetical zeros of \(L(s, \chi)\), or
* a cycle probe \((\mathrm{keepNumerator}, q)\) at a conductor marker \(q\) of \(\chi\).

On a list, `quantity` is the total squared horizontal displacement \(\sum D(\sigma, 1/2)\). On a probe it is the necklace ratio from `DualAccountAmplification.lean`, evaluated as a rational function of \(q\):

\[
\frac{1 - 8/q}{1 - 16/q}
\quad\text{if the numerator constant is kept,}
\qquad
\frac{1}{1 - 16/q}
\quad\text{if it is dropped.}
\]

At \(s = 3/4\) one has \(16^{3/4} = 8\), so these are the two geometric readouts \((1 - 8 \cdot 16^{-s}) / (1 - 16 \cdot 16^{-s})\) and \(1 / (1 - 16 \cdot 16^{-s})\). The flags exact recovery and cost-preserving reversal are not inputs. The character is the index of the record: the list is a list of real parts for that \(L\)-function, and \(q\) is a conductor. The control uses the legitimate conductor \(q = 8\).

**What a degree-zero record can distinguish.** Two records whose rationals differ. It cannot distinguish two zeros with the same real part and different heights. It cannot distinguish two flag pairs that share a readout.

**Allowed moves.** Permute the list. Replace \(\sigma\) by \(1 - \sigma\). This preserves each displacement (`reflection_preserves_displacement`, from `reflect_shift` and `square_neg`). Replace the attached character by another character with the same list and the same probe. Changing `keepNumerator` is not an allowed move.

**How the answer is read.** \(Z(r)\) means \(r = 0\). For a one-point list \([\beta]\), the target conclusion is \(Z(D(\beta, 1/2))\), which is `quantity` of that list being zero, which holds if and only if \(\beta = 1/2\). For a finite list, the total is zero if and only if every real part is \(1/2\).

## Both controls

Checked in `quantity_separates_both_controls`, `reflection_mean_countermodel`, and `same_flags_do_not_determine_readout`.

| Record | `quantity` |
| --- | --- |
| displacement of \(\{1/2, 1/2\}\) | \(0\) |
| displacement of \(\{1/4, 3/4\}\) | \(1/8\) |
| cycle, numerator kept, \(q = 8\) | \(0\) |
| cycle, numerator dropped, \(q = 8\) | \(-1\) |

Both multisets are reflection-invariant and have mean \(1/2\) (`both_pairs_have_mean_half`, `off_pair_is_reflection_closed`). The off-line total is \(1/8\), not \(0\). Reflection and the mean do not force the line.

The two cycle systems carry the same flags (`exactRecovery = true`, `costPreservingReversal = true`) and read \(0\) and \(-1\) at \(q = 8\). The formula in the prompt is the same pair: \((1 - 8/q)/(1 - 16/q) = 0\) and \(1/(1 - 16/q) = -1\). The flags do not determine the readout. `quantity` does.

Truncated `Nat` subtraction is not the detector. `(49 : Nat) - 56 = 0`, while `DNat 49 56 = 7` and \(Z\) fails (`truncated_sub_is_not_D`). The Lean log prints `truncatedNat 0 detector 7` on a separate line from the displacement totals.

## Refuted repairs

Each of these was the cheapest repair of its kind. Each has a countermodel. None is reopened: the countermodels still satisfy the hypotheses that were used.

1. "A reflection-invariant multiset of mean \(1/2\) lies on the line." Countermodel \(\{1/4, 3/4\}\) (`reflection_mean_countermodel`).
2. "Exact recovery and cost-preserving reversal determine the readout at \(3/4\)." Countermodel \(q = 8\), readouts \(0\) and \(-1\) (`same_flags_do_not_determine_readout`).
3. "For every rational \(\sigma\) with \(1/2 < \sigma < 1\), \(Z(D(\sigma, 1/2))\)." Countermodel \(\sigma = 3/4\), where \(D = 1/16\) (`falseStripZero_fails`, `strip_zero_inequality_countermodel`).
4. "Some fixed \(\varepsilon > 0\) bounds \(D\) from below on the whole half-line \(\sigma > 1/2\)." Countermodel \(\sigma = 1/2 + \varepsilon/(\varepsilon+1)\) (`no_uniform_positive_gap`).

The invariant preserved by every allowed displacement move is \(D\) itself, hence the total. The indistinguishable pair is the two flag systems: same flags, different required readouts. That pair is a declared finite domain of two points. Degree-zero moves that preserve the flags cannot separate them. The quantity `quantity` can. Those facts do not produce \(L(\rho, \chi) = 0\).

## Character arithmetic

These are kernel-checked and do not identify a zero of an \(L\)-function.

* `chi4_residue_sum`: the non-principal character modulo \(4\) sums to \(0\) on a complete set of residues. There is no constant term of size \(\varphi(q)\) to make a principal pole.
* `principal_mod_eight_sum`: the principal character modulo \(8\) sums to \(4 = \varphi(8)\). The same flags can sit on a vanishing character sum and on a non-vanishing one; the cycle probe is the comparison that sees the difference at \(q = 8\).
* `principal_mod_two_euler_marker`: the principal character modulo \(2\) vanishes at \(n = 2\) and equals \(1\) at \(n = 1\). The principal character modulo \(1\) equals \(1\) at \(n = 2\). The finite Euler factor removed in primitive descent is visible at this prime.
* `finite_euler_factor_nonzero`: the rational specialization \(1 - 1/2\) is nonzero. Deleting that factor does not create a rational zero at this specialization. **Unchecked:** the identity of analytic functions \(L(s, \chi_0) = \zeta(s) \prod_{p \mid q} (1 - p^{-s})\).
* `conjugate_character_differs`: for the Gaussian value \(i\), which is the image of a generator under a character modulo \(5\) of order \(4\), one has \(i^2 = -1\), \(i^3 = -i\), and \(\overline{i} = -i \ne i\). The functional equation must be allowed to use the conjugate character. **Unchecked:** the functional equation itself.
* `chi4_prime_sum_to_twenty`: the signed sum of \(\chi_4(p)\) over primes \(p \le 20\) equals \(-1\). This is a value of the character on primes. It is not a prime-number theorem.

No Alpöge–Sernau lemma is an input. Nothing from the compact proof is eliminated by being replaced with a shorter proof of the same endpoint. The false repairs above are eliminated. What replaces them is `half_lt_not_Z` together with the refusal to treat flags, reflection, or a uniform \(\varepsilon\) as a proof of the strip.

The shared-height branch is not taken. A common determinant that pays an error once is a different obstruction. The integral shear with Gram determinant one, already in the projection notes, is not re-proved here and is not used as a lemma. The missing step in this argument is the analytic transfer, not a new lattice identity.

## Open run

**Strongest theorem proved.** For every rational \(\sigma\), \(Z(D(\sigma, 1/2))\) if and only if \(\sigma = 1/2\), and \(1/2 < \sigma\) implies the negation. For every finite list of rationals, the total squared displacement vanishes if and only if every entry is \(1/2\). Reflection preserves \(D\). The quantity `quantity` separates both controls. The character, Euler, conjugation, and prime-sum evaluations listed above hold as integer or rational identities. The detector on `Nat` is the absolute difference, and truncated subtraction is not that detector.

**Checks run.** `lean` on `DirichletC0.lean` under the toolchain `leanprover/lean4:v4.33.0`, importing `Init` only. `#print axioms` on every theorem in that file is a subset of `propext`, `Classical.choice`, and `Quot.sound`. The file contains no `sorry`. The control line is `displacement 0 1/8 readouts 0 -1`.

**Checks still unrun.** Partial summation. Landau's theorem taking a prime-sum bound to the absence of a pole of \(-L'/L\) to the right of \(1/2\). The functional equation, including the conjugate character. The finite Euler product as an identity of Dirichlet series. A Mathlib build of the compact proof on Lean 4.35.0. The published Rust kernel replay of the frozen endpoints. That replay is optional corroboration of the historical proof. This note does not modify that proof, so the replay is not a gate.

**First missing implication.** For every integer \(q \ge 1\), every Dirichlet character \(\chi \bmod q\), and every real \(\beta, t\),

\[
0 < \beta \land \beta < 1 \land L(\beta + it, \chi) = 0
\longrightarrow
Z\bigl(D(\beta, \tfrac12)\bigr).
\]

**Countermodel that still satisfies the present terms.** \(\beta = 3/4\) has \(D(3/4, 1/2) = 1/16 \ne 0\). Nothing proved here says \(L(3/4 + it, \chi) \ne 0\). The same-flag cycle at \(q = 8\) still reads \(0\) and \(-1\).

**Next calculation.** For the non-principal character \(\chi_4\), decide whether

\[
\Bigl|\sum_{n \le x} \Lambda(n)\, \chi_4(n)\Bigr| \le C_{\varepsilon}\, x^{1/2 + \varepsilon}
\]

holds for every \(\varepsilon > 0\) and all sufficiently large \(x\). Choose \(\varepsilon < \beta - 1/2\) for a proposed zero with real part \(\beta\). The constants may depend on \(\chi_4\). The Euler product for \(\operatorname{Re} s > 1\) and partial summation from that bound to a pole of \(-L'/L\) are the unchecked analytic steps. `chi4PrimeSumTo 20 = -1` does not decide the bound. The principal pole at \(s = 1\) stays excluded by the character-sum distinction above. It is not deleted.

## Dependency line

Named inputs of `half_lt_not_Z` and `total_zero_iff_all_on_line`: the definitions `D`, `Z`, `totalSqDisp`, and `quantity` in `DirichletC0.lean`, and Init lemmas `Rat.mul_eq_zero`, `Rat.mul_nonneg`, `Rat.le_total`, `Rat.sub_add_cancel`, `Rat.nonneg_antisymm`, `Rat.ne_of_lt`, `List.sum_cons`, `List.sum_nil`, `List.mem_cons`, `List.mem_map`. Transitive dependencies are Init. They do not include the five endpoints and they do not include a GRH-equivalent statement taken from those endpoints.

| Step in this note | Status |
| --- | --- |
| \(D\) and \(Z\) | `D`, `Z` |
| Both controls | `quantity_separates_both_controls` |
| Reflection preserves \(D\) | `reflection_preserves_displacement` |
| Pointwise inequality | `half_lt_not_Z` |
| No uniform gap | `no_uniform_positive_gap` |
| Sum of squares | `total_zero_iff_all_on_line` |
| Flag collision | `same_flags_do_not_determine_readout` |
| Reflection-mean countermodel | `reflection_mean_countermodel` |
| False strip-wide \(Z\) | `falseStripZero_fails` |
| \(\chi_4\) sum, principal sums | `chi4_residue_sum`, `principal_mod_eight_sum` |
| Finite Euler marker | `principal_mod_two_euler_marker`, `finite_euler_factor_nonzero` |
| Conjugation on \(i\) | `conjugate_character_differs` |
| Signed primes through \(20\) | `chi4_prime_sum_to_twenty` |
| Truncation is not \(D\) | `truncated_sub_is_not_D` |
| \(L(\rho,\chi) = 0 \Rightarrow Z(D(\beta,1/2))\) | unchecked |
| Partial summation, Landau, functional equation, analytic Euler product | unchecked |
| Five frozen endpoints | not inputs; historical proof left frozen |
