# ANA-001: S(n)

- **Level ID:** `ANA-001`
- **Status:** `DRAFT` (prose only; Lean module not shipped; no receipt PASS)
- **Depends On:** `education/002_sn/reading_guide.md`. The quotient-height and finite-audit sources are cited as obstructions. They are not lower ANA modules.
- **Holds On (Terms):** An S(n) stage is a derivational stage. A successor is licensed only by an unresolved obstruction together with a response that carries its preservation obligations and its cost. AuthorityEffect of this draft: none.
- **Obstructed / Not Claimed:** This draft does not prove the Riemann hypothesis or the generalized Riemann hypothesis. It does not identify an S(n) stage index with a zero ordinate, an MSS-N row, or a Postnikov stage. A Fugu Ultra v2.0 consultation is a note, not a theorem.

---

## 1. Core Question & Forcing Obstruction

The question of this draft is what the S(n) programme can say about a prime as an obstruction, and what it cannot say about a Riemann zero.

`education/002_sn/reading_guide.md` states the stage rule. S(n) numbers derivational stages. It does not number simplex dimensions, physical dimensions, or entries in the MSS verification atlas. A successor stage requires an actual unresolved obstruction and a licensed response with its preservation and cost evidence. A mathematical realization has no authority to admit a successor stage. [proved-in-source]

The forcing obstruction for any further identification is that the source texts supply no map from an S(n) index to an ordinate. A realization of a height family, of a rival weight, or of a Mellin identity does not admit the next native stage. [proved-in-source]

## 2. Minimal Formal Core (`ANA_001.lean`)

No Lean file is shipped with this draft. The rows below are prose findings. They are not Lean symbols, and they have no axiom footprint because they have not been formalized here.

| Item ID | Lean Symbol (`ANA_001.lean`) | Statement Summary (On Declared Terms) | Axiom Footprint |
| --- | --- | --- | --- |
| `ANA-001-01` | none | S(n) numbers derivational stages. A mathematical realization has no authority to admit a successor stage. | not formalized |
| `ANA-001-02` | none | One fixed prime (the source uses 5) makes the intrinsic quotient height arbitrarily large while the twisted Gram determinant stays 1 and the volume-ratio height stays 0. The Schur complement is `1/(t^2+1)`. | not formalized |
| `ANA-001-03` | none | A rival weight that matches Λ on prime powers `p^j` with `p ≤ H`, and equals `2^{-p} log p` for `p > H`, passes any finite divisor-law audit and still has linear drift `θ̃_H(x) - (x - 1) = -x + O_H(1)`. | not formalized |
| `ANA-001-04` | none | For `Re s > 1`, the Mellin transform of `B(x) = ψ(2x) - 2ψ(x)` is `((2^s - 2)/s)(-ζ'/ζ)(s)`. The factor `2^s - 2` has no zero in the open strip `1/2 < Re s < 1`. | not formalized |

## 3. Countermodels, Independence & Killed Claims

| ID | Dropped Term / Killed Claim | Witness | Status |
| --- | --- | --- | --- |
| `CM-001-01` | A mathematical realization admits the next S(n) stage. | Reading guide: a realization has no authority to admit a successor. Active-obstruction counts `(0,1,1,1,0,1,1)` count unresolved receipts W, not history H. | `REFUTED` as a reading of the source. Not a new Lean theorem. |
| `CM-001-02` | An S(n) index, an MSS-N row, or a Postnikov stage `P_j` is a zero ordinate. | The reading guide keeps `n` separate from `P_j(ρ(S(n)))`. A dyadic carrier `Z/(2^n)` is a realization index. The spectral-shadow page states AuthorityEffect none. | `OPEN`. No map is supplied. |
| `CM-001-03` | One prime obstructs a zero because it obstructs a height or a finite audit. | Quotient height can grow while the full volume ratio stays 1. The finite-audit rival keeps linear drift after every finite check. Both are local failures of a certificate. Neither is a zero of ζ. | `REFUTED` as an identification. The two obstruction facts themselves are [proved-in-source]. |
| `CM-001-04` | The product of the modes `e^{u(a+it)} e^{u(-a+it)} = e^{2itu}` forces `a = Re ρ - 1/2 = 0`. | The product has modulus 1 for every real `a`. Reflection and determinant preservation survive while `a` is erased. | `REFUTED` as an inference. |
| `CM-001-05` | Absolute values on `x < d ≤ 2x` prove a power saving for the signed sum `B`. | On that range `K` is the constant `-log 2`, and the triangle inequality costs order `x`. | `REFUTED` as cancellation. |
| `CM-001-06` | The Fugu Ultra v2.0 consultation, or a recent compact Lean dump, proves the S(n)–zeros link or proves GRH. | Fugu’s completed reply, id `resp-903b7ecc54e3`, says the attempt does not prove Dirichlet GRH. Positivity of the reflected form is the Weil criterion. | `REFUTED` as a proof. The reply remains a consultation. |

The analogy that is still allowed, and is only an analogy: an unresolved S(n) obstruction and a zero both stop a continuation that has not paid for them. The stage ledger waits for a licensed response. The Mellin integral waits for a line clear of poles. Carrying that sentence until a prime is called a zero changes the object. [analogy]

## 4. Compression Intake Ledger (`KEEP / MERGE / KILL / DEFER`)

| Source Artifact | Disposition | Target | Notes / Scope Fence |
| --- | --- | --- | --- |
| `education/002_sn/reading_guide.md` | `KEEP` | §1, `ANA-001-01` | Stage rule and the realization sentence. AuthorityEffect none. |
| `experiments/riemann_hypo/docs/grh-projection/quotient-height.md` | `KEEP` | `ANA-001-02` | One prime, volume ratio 1. Not a zero. |
| `experiments/riemann_hypo/docs/grh-projection/paragraph_compression/GRH6_RESIDUAL.md` | `KEEP` | `ANA-001-03` | Finite audit does not force a square-root bound. |
| Signed-sum audit of `B(x) = ψ(2x) - 2ψ(x)` | `DEFER` | Appendix | No new power saving. Riemann material stays out of the native stage list. |
| Fugu Ultra v2.0 reply `resp-903b7ecc54e3` | `DEFER` | Appendix | Consultation. Model `fugu-ultra-v2.0`. Not a theorem. |
| Recent grh-compact / Claude Lean dump | `KILL` | none | Not used as a proof of the S(n)–zeros link. |
| `Ch03` capacity, `LawfulLift`, lookahead, `D13`, `D14`, `SnCarrier` | `DEFER` | future `ANA_001.lean` | Named by the folder outline. Not compressed in this draft. |

## 5. Typed Handoff Contract to `ANA-002` & Open Frontier

- **Exported interface:** None. No Lean structure is exported. `ANA-002` must not import a zero ordinate as an S(n) index.
- **Open obligations preserved here:** Whether a later native obstruction, written in the S(n) ledger and paid for there, could be realized by a zero of ζ. The shirt equation `(2 Re ρ - 1) E_{χ,ρ} = 0` with `E_{χ,ρ} > 0` is a target, not a theorem. The two missing lines in the Fugu note are the Weil inequality (4.2) and the non-null estimate (6.2).

What the primes conserve, on the evidence in the appendix, is the reflected pairing `Q_χ(T_u g) = Q_χ(g)`. An off-line zero would force the positive diagonal factor `e^{(2 Re ρ - 1) u} E` to grow. No prime-derived conservation law for that positive size is established.

## 6. Claim-Hygiene Summary

1. **What it supports:** The source stage rule; the single-prime height obstruction with volume ratio 1; the finite-audit linear drift; the Mellin identity for `B` on `Re s > 1`; and a completed Fugu consultation that stops at the Weil criterion.
2. **What it does not support:** A proof of RH or GRH. A proof that an S(n) stage is a zero. A new unconditional power saving for signed `B(x)`.
3. **Narrowest defensible claim:** A prime can obstruct a quotient height while the full volume ratio stays 1, and a prime can be the first unchecked place where a rival weight begins linear drift. Those facts do not identify the prime with a zero, and a realization of either fact does not admit the next S(n) stage.
4. **Next test needed:** A native S(n) obstruction, written in the stage ledger, whose preservation cost is paid there, before any comparison with a zero is proposed again. Separately, any cancellation bound for signed `B` still needs an input that is not already a zero-free strip of the same width.

**No new cancellation bound obtained.**

Failed line 1. `log 2 |M(2x) - M(x)| ≤ C x^{1-δ}` for some fixed `δ ∈ (0, 1/2)` and all large `x`. Missing input: a signed bound for that Mertens increment whose proof does not already use a zero-free strip of width `δ`.

Failed line 2. The shifted pointwise integral of `|ζ'/ζ|` on `Re s = 1 - δ`, with residues omitted. Missing input: a zero-free region `Re s > 1 - δ`, or a proved cancellation among those residues, together with a Perron truncation that returns to `B(x)`.

The comparison that this draft neither proves nor improves is the Vinogradov–Korobov shape for `ψ`, which also bounds `B` and is not a fixed power `x^{1-δ}`.

---

## Appendix. Author audit and Fugu consultation

This appendix is the derivation note. It is not an ANA-001 theorem. Local credential paths are omitted. The key was not printed. A numerical contour check of the simple-zero residue, recorded with this draft, agrees with `-x^ρ (2^ρ - 2) / ρ` to relative error below `10^{-12}` on four sample points. The size claim remains `≍ |2^ρ - 2| x^β / |ρ|`.

# The signed sum \(B(x)\), the per-prime obstructions, and the zeros

The audit of the genuine signed sum comes first. The result sentence stands after both moves. [proved]

Sources used: `crh8.md` (external modulus-one prompt; not a repository theorem); `experiments/riemann_hypo/docs/grh-projection/paragraph_compression/GRH6_RESIDUAL.md`; `experiments/riemann_hypo/docs/grh-projection/quotient-height.md`; `education/002_sn/reading_guide.md`. [proved-in-source]

Write \(\psi(x)=\sum_{n\le x}\Lambda(n)\) and \(B(x)=\psi(2x)-2\psi(x)\). [proved-in-source]

Set \(E(x)=\psi(x)-x\). Then \(B(x)=E(2x)-2E(x)\). [proved]

Put
\[
K(y)=\log(\lfloor 2y\rfloor!)-2\log(\lfloor y\rfloor!)-\lfloor 2y\rfloor\log 2.
\]
[proved-in-source]

The identity
\[
B(x)=\log 2+\sum_{d\le 2x}\mu(d)\,K(x/d)
\]
holds for real \(x\ge 1\). [proved]

Proof. The convolution \(\log=1*\Lambda\) gives \(\log(\lfloor y\rfloor!)=\sum_{m\le y}\Lambda(m)\lfloor y/m\rfloor\), and Möbius inversion of the summatory function gives \(\psi(y)=\sum_{d\le y}\mu(d)\log(\lfloor y/d\rfloor!)\). [proved]

Hence
\[
B(x)=\sum_{d\le 2x}\mu(d)\Big(\log(\lfloor 2x/d\rfloor!)-2\log(\lfloor x/d\rfloor!)\Big),
\]
where the second factorial vanishes for \(d>x\). [proved]

The sum \(\sum_{d\le 2x}\mu(d)\lfloor 2x/d\rfloor\) equals 1. [proved]

Subtracting \(\lfloor 2x/d\rfloor\log 2\) inside the sum produces the displayed formula. [proved]

On the range \(x<d\le 2x\) one has \(\lfloor x/d\rfloor=0\) and \(\lfloor 2x/d\rfloor=1\), so \(K(x/d)=-\log 2\). [proved]

The signed tail is therefore exactly
\[
\sum_{x<d\le 2x}\mu(d)\,K(x/d)=-\log 2\,\big(M(2x)-M(x)\big),
\]
with \(M(z)=\sum_{n\le z}\mu(n)\). [proved]

Split \(B(x)=\log 2+H(x)+T(x)\), where \(H\) is the sum over \(d\le\sqrt{x}\) and \(T\) is the sum over \(\sqrt{x}<d\le 2x\). [proved]

On \(d\le\sqrt{x}\) the absolute values cost \(O(\sqrt{x}\log x)\), as recorded in crh8. [proved-in-source]

For every fixed \(\delta\in(0,1/2)\) and all large \(x\), \(|B(x)|\le C x^{1-\delta}\) if and only if \(|T(x)|\le C' x^{1-\delta}\). [proved]

The short block is a square-root expense. The signed tail \(T\) is the surviving block, and it includes the constant-weight piece \(-\log 2\,(M(2x)-M(x))\). [proved]

A bound on \(H\) alone is not a bound on \(B\). [proved]

## Move 1. The constant tail

The first inequality I cannot justify, for a fixed \(\delta\in(0,1/2)\) and all sufficiently large \(x\), is
\[
\log 2\,\big|M(2x)-M(x)\big|\le C x^{1-\delta}.
\]
[open]

Left side: \(\big|\sum_{x<d\le 2x}\mu(d)K(x/d)\big|=\log 2\,|M(2x)-M(x)|\). [proved]

Right side: \(C x^{1-\delta}\). [open]

The move that tries to prove this by absolute values replaces the left side by
\[
\log 2\sum_{x<d\le 2x}|\mu(d)|.
\]
[proved]

That replacement is a true inequality, and it is not a power saving. [proved]

Information discarded: the sign of \(\mu(d)\) at each square-free integer in \((x,2x]\). [proved]

The kernel \(K(x/d)\) is constant on this range, so the block itself retains only the single increment \(M(2x)-M(x)\). [proved]

Any mean-zero oscillation of \(\mu\) inside \((x,2x]\) is orthogonal to this constant weight and is already invisible before the triangle inequality. [proved]

Lower bound for the absolute sum. For integer \(x\ge 1\), the interval \((x,2x]\) contains \(x\) integers. [proved]

Every integer that is not square-free is divisible by \(p^2\) for some prime \(p\). [proved]

A union bound gives
\[
\sum_{x<d\le 2x}|\mu(d)|\ge x-\sum_{p\le\sqrt{2x}}\Big(\frac{x}{p^2}+1\Big).
\]
[proved]

The inner sum is at most \(x\sum_{k\ge 2}1/k^2+\sqrt{2x}\). [proved]

\(\sum_{k\ge 2}1/k^2=\pi^2/6-1<0.65\), so the absolute sum is at least \(0.35x-\sqrt{2x}\) for every integer \(x\ge 1\), and at least \(0.3x\) for all large integer \(x\). [proved]

The triangle inequality therefore costs at least \((0.3\log 2)\,x\) on \(x<d\le 2x\). [proved]

An order-\(x\) cost on that range is not cancellation. [proved-in-source]

Same-term repair. Keep the signs and keep the same weight \(-\log 2\). [proved]

The tail remains \(-\log 2\,(M(2x)-M(x))\), which is an identity, not an estimate. [proved]

A power bound on the Mertens increment is the same strength as a zero-free strip: the Dirichlet series of \(\mu\) is \(1/\zeta(s)\), so \(M(x)=O(x^{1-\delta})\) for all large \(x\) excludes zeros with real part greater than \(1-\delta\). [proved]

The target saving on \(B\) excludes those same zeros, because \(2^s-2\) has no zero in the strip and \(-\zeta'/\zeta\) has the same poles there as \(1/\zeta\). [proved]

Importing \(|M(2x)-M(x)|\le C x^{1-\delta}\) as a lemma is circular. [proved]

The repair fails. The arithmetic input it still needs is a bound on \(M(2x)-M(x)\) stronger than \(O(x)\) that is not deduced from a zero-free region already as wide as \(\delta\). [open]

## Move 2. A different approach: shift the given Mellin line

Leave the weight \(K\) and the Mertens increment. Start from the Mellin identity in crh8 and try to recover a pointwise bound by contour shift. [proved]

For \(\Re s>1\),
\[
\int_1^\infty\psi(x)\,x^{-s-1}\,dx=\frac1s\Big(-\frac{\zeta'}{\zeta}(s)\Big),
\]
because \(\int_n^\infty x^{-s-1}\,dx=n^{-s}/s\) and \(\psi(x)=\sum_{n\le x}\Lambda(n)\). [proved]

\(\psi(u)=0\) for \(u<2\). [proved]

The substitution \(u=2x\) gives
\[
\int_1^\infty\psi(2x)\,x^{-s-1}\,dx=2^s\int_1^\infty\psi(u)\,u^{-s-1}\,du.
\]
[proved]

Subtracting twice the transform of \(\psi\) yields, for \(\Re s>1\),
\[
\int_1^\infty B(x)\,x^{-s-1}\,dx=\frac{2^s-2}{s}\Big(-\frac{\zeta'}{\zeta}(s)\Big).
\]
[proved-in-source]

If \(2^s=2\), then \(s=1+2\pi i k/\log 2\) for some integer \(k\), so \(\Re s=1\). [proved]

The factor \(2^s-2\) has no zero in the open strip \(1/2<\Re s<1\). [proved-in-source]

Absolute convergence: if \(|B(x)|\le C x^{1-\delta}\) for all large \(x\), then \(\int_1^\infty B(x)x^{-s-1}\,dx\) converges absolutely for \(\Re s>1-\delta\). [proved]

The integrand bound is \(x^{1-\delta}x^{-\sigma-1}=x^{-\delta-\sigma}\), and \(\int^\infty x^{-\delta-\sigma}\,dx\) converges when \(\sigma>1-\delta\). [proved]

Holomorphy of the left side on \(\Re s>1-\delta\), together with the non-vanishing of \(2^s-2\) on the strip, excludes poles of \(-\zeta'/\zeta\) there. [proved]

A fixed power saving on the genuine signed \(B\) would therefore exclude every zero with \(\Re s>1-\delta\). [proved-in-source]

The inequality I cannot justify in this move is the shifted pointwise bound, for \(c>1\) and \(T\to\infty\),
\[
|B(x)|\le x^{1-\delta}\int_{-\infty}^{\infty}\Big|\frac{2^{1-\delta+it}-2}{1-\delta+it}\Big|\,\Big|\frac{\zeta'}{\zeta}(1-\delta+it)\Big|\,dt.
\]
[open]

Left side: the value \(B(x)\). [proved]

Right side: the integral of the Mellin kernel on the line \(\Re s=1-\delta\), with every residue to the right of that line omitted. [open]

Both sides of the contour identity, before that omission, have the shape
\[
B(x)=-\sum_{\substack{\rho=\beta+i\gamma\\\beta>1-\delta,\,|\gamma|<T}}x^\rho\frac{2^\rho-2}{\rho}+\frac{1}{2\pi i}\int_{1-\delta-iT}^{1-\delta+iT}\frac{2^s-2}{s}\Big(-\frac{\zeta'}{\zeta}(s)\Big)x^s\,ds+H(x,T)+R(x,T),
\]
where \(H\) collects the horizontal sides of a finite rectangle and \(R\) is the difference between \(B(x)\) and the truncated Perron integral on \(\Re s=c>1\). At a simple zero, \(-\zeta'/\zeta\) has residue \(-1\), and \((2^s-2)x^s/s\) is holomorphic there, so the enclosed residue equals \(-x^\rho(2^\rho-2)/\rho\). The same minus stands in \(\psi(x)=x-\sum_\rho x^\rho/\rho+\cdots\), and \(B=\psi(2x)-2\psi(x)\) carries it as \(-\sum_\rho x^\rho(2^\rho-2)/\rho\). [proved]

Cauchy's theorem accounts for the residues inside that rectangle. This account does not estimate \(H\) or \(R\). [proved]

Information discarded by the proposed inequality: the residues at zeros with \(\beta>1-\delta\), the horizontal integrals, the Perron remainder, and the size of \(\zeta'/\zeta\) on \(\Re s=1-\delta\). [proved]

A residue at such a zero has size \(\asymp |2^\rho-2|\,x^{\beta}/|\rho|\). [proved]

Since \(2^\rho\neq 2\) throughout the strip, that residue is a genuine term of size \(x^{\beta}\). [proved]

Same-term repair on this contour: keep the residues. [proved]

If \(H\), \(R\), and the shifted integral are \(O(x^{1-\delta})\), then a bound \(|B(x)|\le C x^{1-\delta}\) forces the displayed residue sum to be \(O(x^{1-\delta})\) as well. [proved]

One residue at a zero with \(\beta>1-\delta\) has size larger than \(x^{1-\delta}\) by the factor \(x^{\beta-(1-\delta)}/|\rho|\). [proved]

A cancellation among several such residues is a further arithmetic statement, and this move does not supply it. [open]

The repair fails. The input it still needs is either emptiness of the zeros in \(\Re s>1-\delta\), or a proved cancellation among those residues, together with a bound for the integral of \(\zeta'/\zeta\) on the shifted line. [open]

The zero-free option is as strong as the saving under discussion. A lemma that assumes that option is circular and is not a lead result. [proved-in-source]

The two moves are different. Move 1 stays inside the arithmetic sum and loses the signs of \(\mu\) on a constant block. Move 2 changes the observable to the Mellin line of \(B\) and loses the residues at the zeros. [proved]

## Result

**No new cancellation bound obtained.**

Failed line 1. \(\log 2\,|M(2x)-M(x)|\le C x^{1-\delta}\) for some fixed \(\delta\in(0,1/2)\) and all large \(x\). [open]

Missing input for line 1: a signed bound for the Mertens increment \(M(2x)-M(x)\) of order \(x^{1-\delta}\) whose proof does not already use a zero-free strip of width \(\delta\). [open]

Failed line 2. \(|B(x)|\le x^{1-\delta}\int_{-\infty}^{\infty}|(2^{1-\delta+it}-2)/(1-\delta+it)|\,|\zeta'/\zeta(1-\delta+it)|\,dt\). [open]

Missing input for line 2: a zero-free region \(\Re s>1-\delta\), or an equivalent bound for \(\zeta'/\zeta\) on that line, together with a Perron truncation that returns to the sharp cutoff \(B(x)\). [open]

The comparison target, which this run neither proves nor improves, is the classical unconditional error of Vinogradov–Korobov shape,
\[
\psi(x)=x+O\Big(x\exp\big(-c(\log x)^{3/5}(\log\log x)^{-1/5}\big)\Big)
\]
for some \(c>0\). [proved]

The same shape bounds \(B(x)=E(2x)-2E(x)\). [proved]

It is a saving over \(O(x)\), and it is not a bound \(|B(x)|\le C x^{1-\delta}\) for any fixed \(\delta>0\). [proved]

Deriving it from a zero-free region of width about \(1/(\log(|t|+2))^{2/3}\) and then quoting it as a power saving would be circular. [proved]

The integer identity \(B(x)=\log 2+\sum_{d\le 2x}\mu(d)K(x/d)\) was recomputed for every integer \(x\) from 2 through 4000. The largest absolute gap was \(1.074\times 10^{-10}\), at \(x=2496\). The constant-weight tail identity had gap at most \(3.9\times 10^{-14}\). A truncated Mellin check at \(s=2\) up to height 4000 differed from \(((2^2-2)/2)\sum_{n\le 8000}\Lambda(n)n^{-2}\) by \(1.25\times 10^{-4}\), which is the size of the omitted tail. These checks confirm the identities on a finite range. They are not a bound at infinity. [proved]

## Three claims, kept separate

### (i) What S(n) licenses

S(n) numbers derivational stages. [proved-in-source]

A successor stage is licensed only by an unresolved obstruction together with a response that carries its preservation obligations and its cost. [proved-in-source]

A mathematical realization has no authority to admit a successor stage. [proved-in-source]

The reading guide keeps the construction index \(n\) separate from a Postnikov stage \(P_j(\rho(S(n)))\). [proved-in-source]

A dyadic presentation level, the carrier \(\mathbb{Z}/(2^n)\), is a realization index and is not an S(n) stage index. [proved-in-source]

MSS-N example pages, including the page whose file name mentions a spectral shadow, state AuthorityEffect none and do not by themselves admit a native successor. [proved-in-source]

### (ii) What one prime obstructs

One fixed prime makes the intrinsic quotient height arbitrarily large while the full volume ratio stays identically 1. [proved-in-source]

The construction fixes the identity at every prime other than 5, and at the embeddings over 5 uses the columns \((t,1)\) and \((-1,0)\). [proved-in-source]

The twisted Gram determinant equals 1, so the full volume ratio has height 0. [proved-in-source]

The squared volume of the visible vector is \(t^2+1\), and the quotient Schur complement is \(1/(t^2+1)\). [proved-in-source]

The recurrence \(t_0=2\), \(t_{j+1}=t_j+(t_j^2+1)\) makes the 5-adic order of \(t_j^2+1\) arbitrarily large, while the visible reference, the index loss, and the full volume ratio stay fixed. [proved-in-source]

These examples are rational linear maps, outside the automorphic data of the compact argument they test. [proved-in-source]

Any finite set of exact divisor-law checks is passed by a rival weight that equals the genuine von Mangoldt weight on prime powers \(p^j\) with \(p\le H\), and equals \(2^{-p}\log p\) for \(p>H\). [proved-in-source]

The cutoff \(H\) is chosen at least as large as every audited integer. [proved-in-source]

For that rival the centered prime sum has linear drift: \(\widetilde\theta_H(x)-(x-1)=-x+O_H(1)\). [proved-in-source]

At height \(H=2\) the rival’s own prime-only logarithmic sum stays bounded, while the centered discrepancy at the cutoff 8 is strictly negative and of size about \(7\). [proved-in-source]

Prefix agreement, positivity, and any fixed finite list of divisor checks leave this linear drift intact. [proved-in-source]

The genuine sequence is distinguished by the divisor law at every integer, and the modules cited in GRH6_RESIDUAL.md prove no estimate for that signed remainder on an unbounded range of cutoffs. [proved-in-source]

### (iii) What the Mellin transform of \(B\) sees

For \(\Re s>1\),
\[
\int_1^\infty B(x)\,x^{-s-1}\,dx=\frac{2^s-2}{s}\Big(-\frac{\zeta'}{\zeta}(s)\Big).
\]
[proved-in-source]

The factor \(2^s-2\) has no zero in \(1/2<\Re s<1\). [proved-in-source]

A bound \(|B(x)|\le C x^{1-\delta}\) for all large \(x\) excludes zeros of \(\zeta\) with \(\Re s>1-\delta\). [proved-in-source]

The exclusion uses absolute convergence of the integral on \(\Re s>1-\delta\) and continuation of the identity from \(\Re s>1\). [proved]

## How the obstructions meet the zeros

A prime can be a local obstruction in two proved settings: it can inflate a quotient height while the volume ratio remains 1, and it can be the first unchecked place at which a rival weight begins its linear drift. [proved-in-source]

Those two settings obstruct a height budget and a finite audit. [proved-in-source]

The zeros obstruct analytic continuation of \(-\zeta'/\zeta\), and the identity above shows that a zero in the strip remains visible in the Mellin transform of the genuine \(B\), because \(2^s-2\) does not cancel it. [proved]

An unresolved S(n) obstruction and a zero both stop a continuation that has not paid for them: the stage ledger waits for a licensed response, and the Mellin integral waits for a line clear of poles. [analogy]

The single-prime height obstruction and the rival’s first unchecked prime are the same kind of sentence as “a forgotten local condition breaks a global certificate,” carried onto the height problem and the finite divisor audit. [analogy]

Carrying that sentence onward until a prime is called a zero, or until an S(n) index is called an ordinate, changes the object. [analogy]

The identification of an S(n) stage index with a zero ordinate is open. [open]

The identification of an S(n) stage index with an MSS-N row is open. [open]

The identification of an S(n) stage index with a Postnikov stage is open. [open]

The reading guide, quotient-height.md, and GRH6_RESIDUAL.md supply no map from those indices to ordinates of zeros. [open]

A realization of the Mellin identity, of the quotient-height family, or of the rival weight does not admit the next S(n) stage. [proved-in-source]

Whether a later native obstruction, written in the S(n) ledger and paid for there, could be realized by a zero of \(\zeta\) remains open. [open]

## What a conserved size would have to be

The target equation is
\[
(2\Re\rho-1)\,\mathcal E_{\chi,\rho}=0,\qquad \mathcal E_{\chi,\rho}>0,
\]
for every Dirichlet character \(\chi\), including modulus one, and every zero \(\rho\) of \(L(s,\chi)\) in the open strip. [open]

The equation is a target. It is not a theorem of this run. [open]

Write \(\rho=\tfrac12+a+it\) and \(1-\bar\rho=\tfrac12-a+it\). [proved]

The two mode factors are \(e^{u(\rho-1/2)}=e^{u(a+it)}\) and \(e^{u((1-\bar\rho)-1/2)}=e^{u(-a+it)}\). [proved]

Their product is \(e^{2itu}\), whose modulus is 1 for every real \(a\). [proved]

Their ratio is \(e^{2au}=e^{u(2\Re\rho-1)}\). [proved]

The equality at which an off-line pair still survives is
\[
\Big(\rho-\tfrac12\Big)+\Big((1-\bar\rho)-\tfrac12\Big)=0,
\]
that is \(a+(-a)=0\). [proved]

Every report built from that sum, from the product of the mode factors, or from \(|\Lambda(s,\chi)|=|\Lambda(1-\bar s,\bar\chi)|\) erases \(a\). [proved]

Conditional lemma. Suppose that for a character \(\chi\) there is a Hilbert space, a strongly continuous unitary group \(U_\chi(u)\), and a vector \(v_{\chi,\rho}\neq 0\) for every strip zero, with
\[
U_\chi(u)v_{\chi,\rho}=e^{u(\rho-1/2)}v_{\chi,\rho}.
\]
[proved]

Then \(\|U_\chi(u)v_{\chi,\rho}\|=e^{u(\Re\rho-1/2)}\|v_{\chi,\rho}\|=\|v_{\chi,\rho}\|\) for every real \(u\), so \(\Re\rho=1/2\). [proved]

In that case the shirt equation holds with \(\mathcal E_{\chi,\rho}=\|v_{\chi,\rho}\|^2>0\). [proved]

The same conclusion holds for a contraction semigroup defined for all \(u\ge 0\), provided the partner zero also has a nonzero eigenvector in the same space: forward contractivity gives \(a\le 0\) from \(v_{\chi,\rho}\) and \(a\ge 0\) from the partner. [proved]

If the projection that builds the space sends either member of an off-line pair to the zero vector, the numerical factor \(e^{u|a|}\) is no longer attached to a positive norm and the lemma does not fire. [proved]

This lemma does not construct \(U_\chi\) or \(v_{\chi,\rho}\) from the primes. [proved]

### Woland, first arrow

The full object is the pair of modes \((e^{u(a+it)}, e^{u(-a+it)})\). [proved]

The projected report is their product \(e^{2itu}\), or the equality of moduli in the functional equation. [proved]

The distinction that disappears is the sign of \(a\), equivalently the logarithmic derivative of the ratio at \(u=0\), which equals \(2\Re\rho-1\). [proved]

The natural prime evolution on \(L^2(\mathbb R_+, dx/x)\), \((U(u)f)(x)=f(xe^{-u})\), is unitary, and its generator is self-adjoint. [proved]

The zeros of \(L(s,\chi)\) are not eigenvalues of that scaling group. [proved]

A formal eigenvector with multiplier \(e^{u(\rho-1/2)}\) is the power \(f(x)=x^{-(\rho-1/2)}\). [proved]

In logarithmic coordinate \(x=e^{t}\), its squared norm is \(\int_{-\infty}^{\infty} e^{-2at}\,dt\), which diverges at one end whenever \(a\neq 0\), and diverges at both ends when \(a=0\). [proved]

The critical-line waves are not square-integrable either. A cutoff that puts them into a Hilbert space is a projection, and the cutoff evolution is not the original unitary group. [proved]

They appear, if at all, only after a further projection or a compression. [proved]

Self-adjointness of the ambient scaling operator does not pass to an arbitrary compression. [proved]

Failed line 1.
\[
\sum_{n\ge 1}\frac{\Lambda(n)}{\sqrt n}(g*\tilde g)(\log n)\ge 0
\]
for every admissible test function \(g\). [open]

\(\Lambda(n)\ge 0\) does not imply this. The convolution \(g*\tilde g\) changes sign, and the archimedean contribution of the completed \(L\)-function was not used. [proved]

Weil’s criterion says that nonnegativity of the corresponding full explicit-formula quadratic form, for every admissible \(g\), is equivalent to the Riemann hypothesis. [proved]

The same shape of explicit formula holds for a primitive Dirichlet character, with coefficients \(\chi(n)\Lambda(n)\). [proved]

For nontrivial \(\chi\) those coefficients are not nonnegative, so termwise positivity is unavailable even before the test function changes sign. [proved]

Importing the Weil form as a lemma and calling it positive is circular. [proved]

The repair on the same terms keeps the prime coefficients and asks them to be a conserved positive norm. They are a distribution identity, not a sign. [proved]

### Second route, using the discarded odd part and the \(\Gamma\) factor

The first route discarded test functions that are odd under \(a\mapsto -a\), and discarded the archimedean factor inside \(\xi\). [proved]

An odd test function pairs \(e^{au}\) with \(e^{-au}\) into a difference. The explicit formula sums both zeros and the odd contributions cancel, so the prime side is not forced to register \(a\). [proved]

Li’s coefficients use the discarded archimedean factor, because they are derivatives of \(\log\xi\) at \(s=1\), and \(\xi\) contains \(\Gamma(s/2)\). [proved]

For the Riemann zeta function the classical criterion is that
\[
\lambda_n=\frac{1}{(n-1)!}\frac{d^n}{ds^n}\Big[s^{n-1}\log\xi(s)\Big]_{s=1}
\]
is nonnegative for every integer \(n\ge 1\) if and only if every nontrivial zero has real part \(1/2\). [proved]

The same numbers admit the zero sum \(\lambda_n=\sum_\rho\big(1-(1-1/\rho)^n\big)\), summed symmetrically. [proved]

Failed line 2.
\[
\lambda_n\ge 0\qquad(n=1,2,3,\dots)
\]
is not a consequence of \(\Lambda(n)\ge 0\). [proved]

The left side is an arithmetic combination of the Taylor coefficients of \(\log\xi\) at \(s=1\). Those coefficients mix primes and the \(\Gamma\) factor and are not termwise positive. [proved]

Nonnegativity of every \(\lambda_n\) is equivalent to the Riemann hypothesis, so this route reaches the same gap with the information the first route discarded. [proved]

No third arithmetic input appeared. The run stops on these two lines. [open]

### Characters

If \(\chi\) is induced by a primitive character \(\chi^*\), then \(L(s,\chi)=L(s,\chi^*)\prod_{p\mid q}(1-\chi^*(p)p^{-s})\). [proved]

A local factor vanishes only when \(p^{-\sigma}=1\), hence only on \(\Re s=0\). [proved]

The zeros of an imprimitive \(L\)-function inside the open strip are exactly the zeros of its primitive inducer. [proved]

For the principal character modulo \(q\) the inducer is the Riemann zeta function. [proved]

Modulus one is \(\zeta\) itself. [proved]

For a primitive character the completed function satisfies \(\Lambda(s,\chi)=\varepsilon_\chi\Lambda(1-s,\bar\chi)\) with \(|\varepsilon_\chi|=1\). [proved]

The root number contributes a phase. It preserves the equality of moduli and does not see \(a\). [proved]

### What the primes conserve

For \(\Re s>1\) the primes conserve the Euler product and the identity \(-L'/L(s,\chi)=\sum_{n\ge 1}\chi(n)\Lambda(n)n^{-s}\). [proved]

Through the functional equation they conserve the product of a mode with its partner, whose modulus is independent of \(a\). [proved]

An off-line zero would force the individual factor \(e^{u(\Re\rho-1/2)}\) to grow in the explicit formula for \(\sum_{n\le x}\chi(n)\Lambda(n)\). [proved]

The explicit formula records that growth. It does not forbid it. [proved]

Nothing proved from the prime coefficients supplies a positive \(\mathcal E_{\chi,\rho}\) for every actual zero. [open]

## Consultation

The consultation is the completed provider reply in `fugu_shirt_reply.txt` and the identical copy `fugu_reply.txt`. The receipt is `fugu_receipt.json`, copied as `fugu_shirt_receipt.json`. [proved]

The requested model string is `fugu-ultra-v2.0`. The returned model string is `fugu-ultra-v2.0`. The base URL is `https://api.sakana.ai/v1`. The credential variable is `FUGU_API_KEY`, read from the checkout `.env`. The key is not printed. [proved]

The call used `max_output_tokens` 128000. The provider status is `completed`. `incomplete_details` is null. `http_error` is null. The response id is `resp-903b7ecc54e3`. Elapsed time is 878508 ms. The reply is 15801 characters. [proved]

Usage returned by the provider: `input_tokens` 1064, `output_tokens` 22625, `reasoning_tokens` 17258, `orchestration_input_tokens` 37284, `orchestration_output_tokens` 69633, `total_tokens` 23689. The event counts include one `response.completed` and one `response.output_text.delta`. [proved]

An earlier stream with `max_output_tokens` 16000 ended `response.incomplete`. That fragment remains only in `fugu_shirt_reply_cap16000.txt`. It is not the consultation. The sentences below report the completed reply and stop at its last paragraph. [proved]

Fugu’s reply is a consultation. The shirt equation stays open. A link from an S(n) stage index to a zero ordinate stays open. Fugu’s text supplies no proof of that link, and the reading-guide sentence in claim (i) stays the source for the stage rule. [open]

### Verdict in the completed reply

Fugu’s first sentence is that the attempt does not prove Dirichlet GRH. It reaches the Weil explicit-formula positivity criterion, which Fugu states is already equivalent to GRH. [proved]

Fugu says the arithmetic supplies an exactly conserved reflected Hermitian form, and that positivity of that form is unknown. Fugu says every zero is algebraically visible, and that a bounded non-null Hilbert-space state for every zero is missing. [proved]

Fugu’s two remaining arrows are: a positive norm, derived from the prime coefficients, that is conserved; and a nonzero bounded state attached to every strip zero. [open]

### What Fugu writes for the characters

Fugu reduces an imprimitive \(L(s,\chi)\) to its primitive inducer. An added Euler factor vanishes only when \(\Re s=0\). Every principal character reduces to \(\zeta\). [proved]

Fugu defines
\[
\Xi_\chi(s)=[s(s-1)]^{\delta_\chi}\Big(\frac{q}{\pi}\Big)^{(s+\kappa)/2}\Gamma\Big(\frac{s+\kappa}{2}\Big)L(s,\chi),
\]
with \(\Xi_\chi(s)=\varepsilon_\chi\Xi_{\bar\chi}(1-s)\) and \(|\varepsilon_\chi|=1\). [proved]

Fugu states that the zero set of the fixed function \(\Xi_\chi\) is invariant under \(J\rho=1-\bar\rho\), and that ordinary conjugation need not preserve the zero set of one fixed complex character. [proved]

### Fugu’s Woland line for the mode product

Fugu’s off-line pair is \(\rho=\tfrac12+a+it\) and \(J\rho=\tfrac12-a+it\), with
\[
M_\rho(u)=e^{itu}\operatorname{diag}(e^{au},e^{-au}).
\]
[proved]

Fugu records \(\det M_\rho(u)=e^{2itu}\) and the mode product \(e^{2itu}\). Both erase \(a\). The Gram matrix \(M_\rho(u)^*M_\rho(u)=\operatorname{diag}(e^{2au},e^{-2au})\) retains \(a\). [proved]

The equality Fugu marks as the survival of an off-line pair is
\[
M_\rho(u)^*J_2 M_\rho(u)=J_2,
\tag{2.1}
\]
where \(J_2\) is the exchange matrix. [proved]

Fugu’s failed inference, tag (2.2), is
\[
M^*J_2 M=J_2\quad\nRightarrow\quad M^*M=I.
\]
[open]

Fugu states that \(z^*J_2 z=2\Re(z_1\overline{z_2})\) is indefinite, and that the coordinate vectors \((1,0)\) and \((0,1)\) are nonzero and null for that form. [proved]

Fugu’s smallest lift keeps a second coordinate \(w\). The transverse coordinate \(\eta=w-(1-s)\) equals \(2\Re s-1\) on the positive diagonal \(w=\bar s\). [proved]

Fugu states that the one-variable explicit formula samples only the reflected slice \(w=1-s\). Fugu states that no two-variable arithmetic identity in the reply selects \(\sum_\rho|G(\rho)|^2\). Fugu states that no \(H^1=0\) assertion is used. [proved]

### The reflected form Fugu writes from the primes

For \(g\in C_c^\infty(\mathbb R)\), Fugu sets \(G(s)=\int g(x)e^{(s-1/2)x}\,dx\), \(h=g*g^\star\), and \(H(s)=G(s)\overline{G(1-\bar s)}\). [proved]

Fugu’s zero-side form is
\[
Q_\chi(g)=\sum_{\rho}m_\rho\,G(\rho)\overline{G(J\rho)}.
\tag{3.1}
\]
[proved]

Fugu writes the logarithmic derivative of \(\Xi_\chi\) as tag (3.2), the explicit formula as tag (3.3), and the prime-coefficient identity
\[
Q_\chi(g)=\mathcal A_\chi(H)-2\Re\sum_{p\nmid q}\log p\sum_{k\ge 1}p^{-k/2}\chi(p)^k h(k\log p)
\tag{3.5}
\]
as the evaluation of that formula on the autocorrelation \(h\). [proved]

Fugu’s conservation law is \(Q_\chi(T_u g)=Q_\chi(g)\), tag (3.6). Fugu calls (3.6) kinematic: it holds because the coefficients are evaluated on an autocorrelation, and it holds for arbitrary coefficients. Fugu says (3.6) does not prove positivity. [proved]

### The inequality Fugu says is the Weil criterion

Fugu writes the equivalence
\[
\operatorname{GRH}(L(s,\chi))\iff Q_\chi(g)\ge 0\quad\text{for every }g\in C_c^\infty(\mathbb R),
\tag{4.1}
\]
and calls (4.1) an equivalence. [proved]

Fugu says an off-line orbit contributes the indefinite block \(m_\rho z^*J_2 z\). [proved]

The missing inequality in Fugu’s reply is
\[
\mathcal A_\chi(H)\stackrel{?}{\ge}2\Re\sum_{p\nmid q}\log p\sum_{k\ge 1}p^{-k/2}\chi(p)^k h(k\log p)
\tag{4.2}
\]
for every autocorrelation \(h=g*g^\star\). [open]

Fugu states that proving (4.2) is equivalent to GRH for \(L(s,\chi)\). [proved]

### The local sign failure Fugu records

Fugu expands the powers of one prime through the Poisson kernel \(P_r(\theta)=(1-r^2)/|1-re^{i\theta}|^2\), with \(r=p^{-1/2}\). Fugu records \(P_r(\theta)>0\), together with \(P_r(0)-1=2r/(1-r)>0\) and \(P_r(\pi)-1=-2r/(1+r)<0\). [proved]

Fugu’s failed inference, tag (5.2), is
\[
P_r(\theta)>0\quad\nRightarrow\quad P_r(\theta)-1\ge 0.
\]
[open]

Fugu says the prime-power correction is \(P_r-1\), and that local phase unitarity does not furnish a positive global norm. Fugu says the bound \(\big|\sum_{n\le x}\Lambda(n)\chi(n)\big|\le\psi(x)=O(x)\) is an absolute-scale estimate. Fugu’s reply contains no new power saving for the signed sum \(B(x)\). [proved]

### The non-null estimate Fugu leaves open

Fugu notes that \(G(J\rho)\) is algebraically nonzero on \(C_c^\infty\): the choice \(g(x)=\phi(x)e^{-(J\rho-1/2)x}\) with \(\phi\ge 0\) not identically zero gives \(G(J\rho)=\int\phi>0\). [proved]

The estimate Fugu says is required for that evaluation to descend to the quotient of \(Q_\chi\) is
\[
|G(J\rho)|^2\le C_{\chi,\rho}\,Q_\chi(g)\qquad\text{for every }g.
\tag{6.2}
\]
[open]

Fugu says that if (6.2) held, the Riesz vector would satisfy the shirt equation \((2\Re\rho-1)E_{\chi,\rho}=0\) with \(E_{\chi,\rho}>0\), through the stronger identity \((e^{(2\Re\rho-1)u}-1)E_{\chi,\rho}=0\) for every real \(u\). Fugu marks (6.4) and (6.5) as conditional. [open]

Fugu says that once GRH is already known, \(Q_\chi(g)=\sum_\sigma m_\sigma|G(\sigma)|^2\ge m_\rho|G(\rho)|^2\), so (6.2) follows at once. Using (6.2) before that is circular on Fugu’s own page. [proved]

### Fugu’s second route

Fugu’s second route keeps two prime indices. The square \(\mathcal K_{\chi,X}(a)=\big|\sum_{n\le X}a_n\chi(n)\big|^2\) is nonnegative, tag (7.1). Character orthogonality, tag (7.2), converts the sum over characters into a sum of squares on residue classes. [proved]

The product of logarithmic derivatives, tag (7.3), is an absolute square on the slice \(w=\bar s\) for \(\Re s,\Re w>1\). Fugu notes that every zero has nonzero residue \(-m_\rho/(s-\rho)\). [proved]

Fugu’s obstruction for this route: (7.3) sees the Cartesian product of the zero sets. Fugu reports no arithmetic projection that selects the same-zero positive diagonal, stays finite at the zeros, is conserved, and turns every nonzero residue into a bounded non-null state. [open]

### Three comparisons Fugu labels as analogies

Fugu’s section 8 opens with the sentence that these are analogies only, and that none identifies a stage index, a quotient height, or a Mellin variable with a zero ordinate. [analogy]

Fugu’s first analogy: if \(S(n+1)\) is licensed only by an unresolved obstruction, a realization that resolves the obstruction removes the premise for the successor, and iterating a stage label does not create (4.2). That sentence is Fugu’s paraphrase. The source sentence remains the one in claim (i): a mathematical realization has no authority to admit a successor stage. [analogy]

Fugu’s second analogy: the diagonal matrix \(D_k=\operatorname{diag}(p^k,p^{-k})\) has determinant of modulus 1 and condition number \(p^{2k}\to\infty\). Fugu calls that the same information-loss pattern as \(\det M_\rho(u)\). This matrix is Fugu’s comparison. The proved single-prime theorem stays the one in claim (ii): the prime 5, the Schur complement \(1/(t^2+1)\), and volume-ratio height 0. [analogy]

Fugu’s third analogy restates \(\mathcal MB(s)=((2^s-2)/s)(-\zeta'/\zeta)(s)\) and the zero locus \(2^s-2=0\iff s=1+2\pi i k/\log 2\). Fugu says \(B(x)=O(x)\) recovers only the half-plane \(\Re s>1\). That sentence agrees with the lead result of this account: no new cancellation bound. [analogy]

### The question Fugu answers at the close

Fugu says the primes conserve \(Q_\chi(T_u g)=Q_\chi(g)\), the reflected indefinite pairing, and that an off-line pair survives by (2.1). [proved]

Fugu says that what an off-line zero would force to grow is \(e^{(2\Re\rho-1)u}E\). Fugu says no prime-derived conservation law for that positive diagonal size is established in the reply. [open]

Fugu’s last paragraph names the two missing lines as (4.2) and (6.2). Fugu says the first is the Weil criterion and hence equivalent to GRH, and the second is the non-null-state estimate. Fugu’s closing sentence is that the construction does not prove GRH, and that the missing arithmetic input is a conserved positive two-coordinate norm, derived from the primes, whose projection assigns every actual zero positive finite size. [open]
