# Quantum waves from classical action: what it supplies exactly, and what must be added

Draft for the author's review.

This revision adds the periodic pendulum check in §6.1 to the previous manuscript. [Pinned draft](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/atlas/classical_action_waves/quantum_waves_from_classical_action.md) · [Companion references](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/atlas/classical_action_waves/references.md)

The status tags mark how each result was obtained.

- **Derived**: proved algebraically. A result checked by a proof checker says so; an argument given only on this page says so.
- **Witnessed**: checked by exact symbolic or exact rational computation, with its scope stated.
- **Computed** identifies numerical comparisons with their solver and sampling settings.
- **Supplied**: an assumption, an interpretation or a claim taken from a source, not established here.

The companion references list the proofs, the computations and how to rerun them. A separate review on the same subject checks the 2026 paper of Lohmiller and Slotine claim by claim. This page does not repeat that review. It takes up the same question and answers it in its own way.

## Abstract

Can the Schrödinger wave be computed exactly from classical action? Lohmiller and Slotine (2026) answer yes: each branch built from a classical action and its transported density is exact, and the general wave is a superposition of such branches. We answer the same question as an account. One exact identity, with no term dropped, splits the Schrödinger residual of a branch into three parts: the Hamilton–Jacobi residual, the continuity residual and the curvature of the amplitude. Classical action and transport remove the first two. The third is $-Q\psi$, the term of Madelung and Bohm. So a classical branch is exact if and only if its amplitude is harmonic. Every classical branch the 2026 paper works out explicitly has this property, and no normalised single branch on the whole line can have it. Closing the gap costs one term: add $Q$ to the Hamilton–Jacobi equation. That term is the variation of a Fisher term in the action, the paths are then no longer classical, and the coefficient is chosen, not derived. A finite version of the amplitude identity is checked over the integers. Its link to the density, and its passage to the continuum, are stated as imports or left open. We list each import, why it is needed and where it first enters.

## 1. The question and the method

The 2026 paper builds a wave in two steps. First, solve the classical Hamilton–Jacobi equation for a phase $\varphi$, and carry a density $\rho$ along the classical paths. Second, form $\psi=\sqrt\rho\,e^{i\varphi/\hbar}$ on each branch and add the branches. Its Lemma 3.1 says each branch is an exact solution. Its Theorem 3.2 says the superposition, integrated against initial data, gives the Schrödinger evolution. A follow-up by the same authors (October 2026) states that the method requires the square root of the density to be harmonic along each path, and proposes a changed equation for the other cases; section 5 relates that equation to this account.

We do not start by asking whether that is true. We ask a narrower question that has an exact answer: given only the classical phase and the transported density, how far is the branch from a solution, term by term? Once that distance is written down exactly, the rest follows: when the distance is zero, what it costs to make it zero in general, and which steps a proof checker can confirm.

The inputs are a mass $m>0$, a constant $\hbar>0$, a real potential $V$, a real phase $\varphi$ and a density $\rho>0$, all functions of position and time on a declared open domain. We assume one time derivative and two position derivatives of $a=\sqrt\rho$ and $\varphi$, continuous where used. There is no vector potential. These analytic hypotheses are **Supplied**. The proof checker works with a commutative ring with derivations, supplied inverses and a supplied derivative rule for the phase factor. It does not construct real functions or solve differential equations. Reading its statements as statements about functions uses ordinary calculus.

## 2. One identity with nothing dropped

Write $a=\sqrt\rho$ and $E=e^{i\varphi/\hbar}$, and name the three residuals

- Hamilton–Jacobi: $H=\partial_t\varphi+\tfrac{1}{2m}|\nabla\varphi|^2+V$,
- continuity: $C=\partial_t\rho+\nabla\cdot(\rho\,\nabla\varphi/m)$,
- Schrödinger: $S[\psi]=i\hbar\,\partial_t\psi+\tfrac{\hbar^2}{2m}\Delta\psi-V\psi$.

Then

$$a\,S[aE]=E\left(\frac{i\hbar}{2}\,C-a^2H+\frac{\hbar^2}{2m}\,a\,\Delta a\right).$$

**Derived**: checked by a proof checker in one and three dimensions, from the product rule, the chain rule and the derivative rule $\partial E=(i/\hbar)(\partial\varphi)E$. **Witnessed** also by exact symbolic computation. The identity assumes neither $H=0$ nor $C=0$.

Each of the three terms has one source. The first measures failure of transport. The second measures failure of the classical action. The third depends on the amplitude alone and contains no phase. This is the whole account: nothing else stands between a classical branch and an exact wave.

## 3. When classical action is enough

If the phase solves Hamilton–Jacobi and the density obeys continuity, $H=C=0$ and the identity becomes

$$S[\psi]=\frac{\hbar^2}{2m}(\Delta a)\,E=-Q\psi,\qquad Q=-\frac{\hbar^2}{2m}\frac{\Delta a}{a}.$$

**Theorem A (Derived, checked by a proof checker in one and three dimensions).** Under the hypotheses of section 1 and $H=C=0$, a branch is an exact solution if and only if $\Delta\sqrt\rho=0$.

This is a necessary and sufficient condition, and it names the residual exactly when the condition fails.

**Examples that pass (Witnessed).** Each of these has $H=C=S=0$ on its domain; $r=|x|$, $p$ is real, $\omega>0$, and constant factors are omitted.

| Branch | Amplitude | Phase and potential | Domain |
| --- | --- | --- | --- |
| Free point source, one dimension | $t^{-1/2}$ | $mx^2/(2t)$, $V=0$ | $t>0$ |
| Free point source, two dimensions | $1/t$ | $mr^2/(2t)$, $V=0$ | $t>0$ |
| Oscillator point source, one dimension | $(\sin\omega t)^{-1/2}$ | $m\omega x^2\cot(\omega t)/2$, $V=m\omega^2x^2/2$ | $0<\omega t<\pi$ |
| Outgoing radial wave, three dimensions | $1/r$ | $pr-p^2t/(2m)$, $V=0$ | $r>0$ |
| Constant amplitude | $1$ | $px-p^2t/(2m)$, $V=0$ | all $x,t$ |

Each amplitude has zero Laplacian, which is why each is exact. The criterion also predicts failures: the two-dimensional outgoing radial wave with amplitude $r^{-1/2}$ has $H=C=0$ but $\Delta a=\tfrac14r^{-5/2}\neq0$, and its residual is not zero (**Witnessed**).

**A limit on the method (Derived by the argument here, not by the proof checker).** In one dimension on the whole line, $a''=0$ at a fixed time forces $a=ux+v$, and

$$\int_{-R}^{R}(ux+v)^2\,dx=\frac23R\,(R^2u^2+3v^2),$$

which grows without bound unless $u=v=0$ (the integral is **Witnessed**). So no normalised smooth single branch on the whole line is exact by classical action alone. The exact branches are kernels and unnormalised waves, as in the table. Normalised states can only come from superposition.

**A normalised case (Witnessed).** Take $V=0$, every path at rest, and initial positions with density $\rho_0(x)=e^{-x^2/(2\sigma^2)}/(\sqrt{2\pi}\,\sigma)$, which integrates to 1. Then $\varphi=0$, $\rho=\rho_0$ for all time, $H=C=0$, and the branch $\psi=(2\pi\sigma^2)^{-1/4}e^{-x^2/(4\sigma^2)}$ has

$$S[\psi]=\frac{\hbar^2}{8m\sigma^4}\,(x^2-2\sigma^2)\,\psi\neq0.$$

The exact free solution from the same initial wave spreads, with peak density $\frac{1}{\sqrt{2\pi}\,\sigma}(1+\hbar^2t^2/4m^2\sigma^4)^{-1/2}$. The classical branch keeps its peak fixed. The missing spreading is exactly the $-Q\psi$ term.

## 4. Superposition, and what it requires

The residual is linear: $S[\sum_j\psi_j]=\sum_jS[\psi_j]$ (**Derived**, proof checker). A finite sum of exact branches is exact. Residuals of inexact branches can also cancel: with $V=0$ and phase zero, $2+\cos x$ and $2-\cos x$ each fail, and their sum is an exact constant (**Witnessed**).

This is the step the 2026 paper uses for its Theorem 3.2: integrate exact kernel branches against initial data. A normalised Gaussian is then not one branch but an integral of point-source kernels, each of which passes Theorem A. Nothing on this page contradicts that construction. To make it a theorem one must also show that the kernels tend to a point mass of the right weight as $t\to0^+$, compose correctly, and give a unitary evolution on a stated domain with stated boundary conditions, and that the integral over branches converges. Some of these may follow from others. None is established here, and Theorem 3.2 is **not refuted** here.

## 5. The toll for every density: one added term

**Theorem B (Derived, checked by a proof checker in one and three dimensions).** Assume the hypotheses of section 1 and $C=0$.

1. If $H+Q=0$, then $aE$ is an exact solution.
2. If $H=0$ instead, the residual is $-Q\,aE$.

Part 1 is Madelung's form of the Schrödinger equation (**Supplied**, attribution). It shows exactly what must be paid to make the construction work for every density: the Hamilton–Jacobi equation gains the term $Q$. The cost is real. $Q$ depends on $\rho$, so phase and density are now coupled; the velocity $\nabla\varphi/m$ is no longer the velocity of the classical paths; and the theorem gives no existence of solutions, says nothing where $\rho=0$, and supplies no propagator.

**The same toll as one complex equation (Witnessed, exact symbolic computation, one and three dimensions).** Write the wave as $\psi=e^{iW/\hbar}$ with a complex action $W$, and set

$$K[W]=\partial_tW+\frac{\nabla W\cdot\nabla W}{2m}+V-\frac{i\hbar}{2m}\Delta W,\qquad
\nabla W\cdot\nabla W:=\sum_j(\partial_jW)^2 .$$

The contraction is complex bilinear; no conjugation is taken. This matches the follow-up, which writes the term with a transpose. With a conjugated square the first identity below fails: for the oscillator ground state written as $W=-\hbar\omega t/2+i m\omega x^2/2$, the bilinear form gives $K[W]=0$ and the conjugated form gives $m\omega^2x^2$ (**Witnessed**).

Then, for an unspecified $W$, and in the second identity for real $\varphi$ and $a>0$,

$$S\big[e^{iW/\hbar}\big]=-K[W]\,e^{iW/\hbar},\qquad
K[\varphi-i\hbar\ln a]=(H+Q)-\frac{i\hbar}{2a^2}\,C .$$

For a supplied smooth $W$, the first says that $e^{iW/\hbar}$ solves the Schrödinger equation exactly when $K[W]=0$. In the other direction the statement is local: on a part of the domain where $\psi\neq0$, after a smooth logarithm is chosen, $W=-i\hbar\log\psi$ turns the Schrödinger equation into $K[W]=0$. A single-valued $W$ on the whole domain needs a further condition on the phase. Example (**Witnessed**): $\psi=x+iy$ with $V=0$, on the domain with the axis $x=y=0$ removed, is nowhere zero and solves the free equation, yet $\oint d\psi/\psi=2\pi i$ around the axis, where a single-valued $W$ would give $0$.

For a real phase and positive amplitude, $K[W]=0$ is the pair $H+Q=0$, $C=0$ of Theorem B in one line. In that splitting $Q=-(\hbar^2/2m)\,(\Delta\ln a+|\nabla\ln a|^2)$, with $\ln a$ real: the first part is the added term acting on the imaginary part $-\hbar\ln a$ of $W$, and the second comes from the bilinear square, in which the term $-i\hbar\nabla\ln a$ of $\nabla W$ contributes $-\hbar^2|\nabla\ln a|^2$ (**Witnessed**, same computation).

The October follow-up to the 2026 paper adopts $K[W]=0$ in place of the Hamilton–Jacobi equation and reads the last term as a stress of a classical continuum (**Supplied**, the authors' reading). So the toll $Q$ is paid in the follow-up's equation as well, through the imaginary part of the action: the equation solved is equivalent to the Schrödinger equation, and the Hamilton–Jacobi equation of the 2026 paper is no longer the input.

**Where the added term comes from.** Take the density and phase action

$$\mathcal A[\rho,\varphi]=\int dt\,d^dx\left[\rho\left(\partial_t\varphi+\frac{|\nabla\varphi|^2}{2m}+V\right)+\frac{\hbar^2}{8m}\frac{|\nabla\rho|^2}{\rho}\right].$$

**Theorem C (Derived, checked by a proof checker in one, two and three dimensions).** For $\rho=a^2>0$ and a constant $k$, the Euler–Lagrange expression of $k|\nabla\rho|^2/\rho$ is $-4k\,\Delta a/a$. With $k=\hbar^2/(8m)$ it equals $Q$.

With variations of compact support, or boundary conditions that remove boundary terms, and with the integrals finite, integration by parts gives $\delta\mathcal A/\delta\varphi=-C$ and $\delta\mathcal A/\delta\rho=H+Q$. The integration, the admissible variations and the boundary conditions are **Supplied**; the proof checker confirms the algebra only. The coefficient $\hbar^2/(8m)$ is chosen so that the result is the Schrödinger equation. It is not derived from classical transport.

So the account closes as follows. Classical action gives the first two terms of the residual. The Fisher term of the action gives the third. Without the Fisher term the method is exact only for harmonic amplitudes.

## 6. Stationary waves

An exact stationary wave need not have a harmonic amplitude, because it need not have a classical phase. The oscillator ground state, $a=e^{-m\omega x^2/(2\hbar)}$, $\varphi=-\hbar\omega t/2$, $V=m\omega^2x^2/2$, has $C=S=0$ and

$$H=V-\frac{\hbar\omega}{2},\qquad Q=\frac{\hbar\omega}{2}-V,$$

so $H+Q=0$ while neither $H$ nor $\Delta a$ is zero (**Witnessed**). Theorem A therefore says nothing about such waves. A method that reaches them through a change of variables, such as the Duru–Kleinert mapping used by the 2026 paper for hydrogen, must be judged by the operator equivalence it asserts, the transformation of the measure, and its domain and boundary conditions. That is not checked here.

### 6.1 The periodic pendulum in the October follow-up

Set $m=\omega=\hbar=1$ and impose periodic values and first derivatives on $[0,2\pi]$. The stationary Schrödinger operator of Example 3 is $L=-\tfrac12\partial_q^2+\tfrac12\sin^2 q$. For $g_\alpha=e^{\alpha(\cos q-1)}$, the substitution $\psi=g_\alpha u$ gives

$$
L\psi=E\psi
\quad\Longleftrightarrow\quad
u''-2\alpha\sin q\,u'+
\bigl(2E-\alpha\cos q-(1-\alpha^2)\sin^2q\bigr)u=0 .
$$

**Derived.** Equation (23) is the transformed equation for $\alpha=1$ with coefficient $\lambda=2E$. The displayed wave uses $\alpha=1/2$. The multiplication by $g_\alpha$ is invertible, smooth and periodic, and preserves the periodic boundary conditions. Two consistent constructions follow. Keep equation (23) and reconstruct with $g_1$, or keep the displayed multiplier $g_{1/2}$ and use the transformed ODE at $\alpha=1/2$. Under the printed equation and multiplier together, the ground branch gives local energies $\lambda/2-1/4$ and $\lambda/2+1/4$ at $0$ and $\pi$. [October follow-up, Example 3](https://arxiv.org/html/2609.14480v2) · [Derivation](pendulum_followup_check.md)

**Computed.** On Brev we solved the periodic shooting problem in the even and odd sectors for seven modes. The direct Schrödinger equation reduces to Mathieu's equation with characteristic value $2E-1/2$ and parameter $-1/4$. Both ODEs, with the matched energy conversion, recovered the Mathieu energies within $1.2\times10^{-12}$. The printed reconstructed waves differed from the normalized Mathieu waves by $0.251$ to $0.390$ in sampled $L^2$. Each matched reconstruction agreed within $4.1\times10^{-12}$. The comparison fixes periodicity and the wave reconstruction as distinct obligations in a stationary change of variables. [Mathieu equation](https://dlmf.nist.gov/28.2.E1) · [Shooting receipt](pendulum_shooting_receipt.json) · [Wavefunction samples](pendulum_shooting_wavefunctions.csv)

## 7. A finite version

Let $a_0,\ldots,a_n$ be integers, $n\ge2$, with $\rho_k=a_k^2$, and set

$$G(a)=\sum_{k=0}^{n-1}(a_{k+1}-a_k)^2,\qquad L_j=a_{j+1}+a_{j-1}-2a_j .$$

$G$ is a finite analogue of $\int|\nabla a|^2$, and $L_j$ of $\Delta a$. No mesh, measure or limit is specified.

1. **Amplitude (Derived, proof checker).** Moving one interior entry by an integer $e$ changes $G$ by exactly $-2eL_j+2e^2$. The first-order part vanishes exactly when $L_j=0$, the finite form of Theorem A's condition.
2. **Density (Derived identities, Supplied extension).** The same move changes $\rho_j$ by $2a_je+e^2$. If entries are allowed to be rational and the positive square root is chosen, $a_j>0$, the ratio of the two first-order coefficients is $-L_j/a_j$, the finite form of $-\Delta a/a$. This ratio is not the ratio of the finite changes: neighbours $1,1$, centre $2$, $e=1$ give changes $6$ and $5$ but coefficient ratio $1$. And the densities alone do not fix $G$: centre $+1$ or $-1$ between neighbours $1,1$ gives the same densities and $G=0$ or $8$. These examples are **Witnessed**, and the ratio is **Witnessed** at all 5994 sites of 1080 closed rings with entries 1 to 3.
3. **Limit (open).** No result here shows that a scaled $-L_j/a_j$ tends to $-\Delta a/a$, or that finite variation tends to the variation of section 5.

The finite version reproduces the structure of the account: the amplitude curvature appears as a second difference, and the passage to the density needs two declared imports, rational entries and a sign.

## 8. What is imported, why, and where

| Import | Why it is needed | First use | Status |
| --- | --- | --- | --- |
| Real functions, derivatives, positive density | Read the ring identity as a statement about waves; divide by $a$ | Section 2 | Supplied |
| Phase factor and its derivative rule | Form $aE$ | Section 2 | Supplied to the proof checker |
| A solution of the classical pair | Apply Theorem A | Section 3 | Existence not addressed |
| Kernel limits, composition, unitarity, convergence of superposition | Turn exact branches into an evolution | Section 4 | Open |
| A solution of the changed pair $H+Q=C=0$ | Apply Theorem B | Section 5 | Existence not addressed |
| Integrals, admissible variations, boundary terms | Variation of the action | Section 5 | Supplied |
| The coefficient $\hbar^2/(8m)$ | Recover the Schrödinger equation | Section 5 | Chosen |
| Operator equivalence of a change of variables | Reach stationary waves | Section 6 | Derived for the periodic pendulum multiplier. The Duru–Kleinert mapping remains open here. |
| Rational entries and the positive square root | Density coefficient in the finite version | Section 7 | Supplied |
| Mesh, measure and limit | Identify the finite version with the continuum | Section 7 | Open |
| Probability rule for $\lvert\psi\rvert^2$ | Read the density as measurement probability | Not used | Postulate, kept separate |

Agreement among reviewers discharges no item in this table.

## 9. Where this account advances the 2026 paper

| Question | The 2026 paper | This account | Status here |
| --- | --- | --- | --- |
| How far is a classical branch from exact? | Lemma 3.1 states it is exact; the proof treats the density as varying only along paths | The residual is written with no term dropped, as three named parts | Derived, proof checker |
| When is a classical branch exact? | Stated as true for each branch; the October follow-up states in its abstract that a harmonic square-root density is required | If and only if $\Delta\sqrt\rho=0$ | Derived, proof checker |
| What is missing otherwise? | Not named in the lemma; the follow-up adds the term $-(i\hbar/2m)\Delta W$ to the Hamilton–Jacobi equation for a complex action | Exactly $-Q\psi$, the Madelung–Bohm term | Derived |
| Which densities are excluded? | Broad initial densities admitted | No normalised single branch on the whole line; a normalised Gaussian at rest is a case where the branch fails | Derived by argument; Witnessed |
| Why the paper's examples work | Each example computed separately | Each has harmonic amplitude; the criterion also predicts failures | Witnessed |
| What it costs to cover every density | Not stated in the paper; the follow-up reads its added term as a stress of a classical continuum | One added term, coupling of phase and density, non-classical paths, a chosen coefficient; the follow-up's equation is the Schrödinger equation written for the complex action | Derived algebra; Witnessed identity; Supplied analysis |
| Where the added term comes from | Not stated | The Fisher term of the density and phase action | Derived algebra; Supplied variation |
| Finite form | None | Integer identity for the amplitude; density link with two named imports; limit open | Derived and Witnessed; limit open |
| Ledger of assumptions | Not given | Section 8 | This page |
| Reflection between walls and step matching | Equal-sign branches; matching conditions as printed | A sign per reflection gives the sine product; the printed step conditions admit only the zero solution | Witnessed (reflection for mode $k=1$, factorisation by hand for every $k$) |
| Stationary pendulum | Equation (23) and the displayed exponential use different multipliers | Match the ODE and the reconstruction factor, then verify periodic closure and compare with Mathieu | Derived substitution and computed comparison |

Where the 2026 paper goes further than this account, and where this account does not advance it:

- **Theorem 3.2.** Superposition of exact kernels against initial data. Not proved and not refuted here; section 4 lists what a proof must contain.
- **Relativistic equations and the hydrogen spectrum.** Not addressed.
- **Measurement and the probability rule.** Not addressed; kept as a postulate.
- **Stationary waves by change of variables.** Section 6.1 checks the periodic pendulum multiplier. The Duru–Kleinert mapping and its domain and measure conditions remain open here.

## 10. Related programmes

Barbour and Smolin (1992) build dynamics on finite graphs where each vertex is told apart from every other by its neighbourhood. For finite connected simple graphs, that property is equivalent to having only the identity automorphism (**Derived**, proof checker), and no such graph exists on 2, 3 or 4 vertices. An exact census finds 144 such graphs on seven vertices up to isomorphism (**Witnessed**). These results contain no dynamics. Smolin (2015) derives a Fisher term from a many-particle limit. The continuum variation in section 5 agrees with his under its assumptions; his limit itself is not checked here. Neither programme is used in sections 2 to 7.

## 11. What is open

1. A propagator theorem for the kernels of section 4.
2. Existence of solutions of the changed pair for given initial data, and behaviour where $\rho=0$.
3. A derivation of the coefficient $\hbar^2/(8m)$, or a reason it must be chosen.
4. The limit from the finite version to the continuum, for values and for variations.
5. The Duru–Kleinert operator equivalence, including the measure and domain conditions.

## 12. In plain words

Classical action gives the phase of the wave exactly, and classical transport gives the density exactly. What they leave out is one term that depends only on how the amplitude curves. When the amplitude does not curve, as for the point-source kernels, classical action alone gives an exact wave. When it does, the wave misses by exactly that term. Adding the term back is the Schrödinger equation in Madelung's form; it is the price of covering every density, and once it is paid the paths are no longer classical. Each step above says whether a proof checker confirmed it, an exact computation confirmed it, or it was assumed.
