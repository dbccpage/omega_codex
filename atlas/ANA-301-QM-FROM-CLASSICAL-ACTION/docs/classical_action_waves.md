# Classical action, amplitude, and exact Schrödinger waves

Draft for the author's review.

- **Derived**: proved algebraically; proof-checker results and arguments on this page are distinguished explicitly.
- **Witnessed**: checked by exact symbolic or rational computation, with the scope stated.
- **Supplied**: an assumption, interpretation or source claim not established here.

The companion references identify the proofs, computations, source editions and reproduction instructions.

## Abstract

For a wave $\psi=\sqrt\rho\,e^{i\varphi/\hbar}$ built from a classical Hamilton–Jacobi solution and a transported density, the Schrödinger residual is exactly $-Q\psi$, where $Q=-(\hbar^2/2m)\Delta\sqrt\rho/\sqrt\rho$. Under the hypotheses below, a branch is exact if and only if its amplitude is harmonic. Several explicit branches used by Lohmiller and Slotine satisfy this condition. A normalised Gaussian ensemble at rest satisfies the broad density premises of their printed Lemma 3.1 and gives a counterexample to its branchwise assertion. Their later restriction to distributional kernels is a different assertion, and Theorem 3.2 is not refuted here. Adding $Q$ to the Hamilton–Jacobi equation gives the conditional Madelung reconstruction; it changes the classical dynamics. We state the density/phase action whose variation gives that pair, distinguish its algebra from the required analytic assumptions, and compare it with finite amplitude identities. The coefficient ratio for density variation requires division and a choice of sign; convergence to a continuum expression remains open.

## 1. Setting and scope

The construction under study solves the classical Hamilton–Jacobi and continuity equations, then forms $\psi=\sqrt\rho\,e^{i\varphi/\hbar}$ on each branch. Branch waves may subsequently be summed or integrated.

For the real-function statements below, let $m>0$ and $\hbar>0$ be constant, let $V$ and $\varphi$ be real, and let $\rho>0$ on a declared open domain of position and time. Assume sufficient regularity for the displayed derivatives: one time derivative and two position derivatives of $a=\sqrt\rho$ and $\varphi$, continuously where used. There is no vector potential and the kinetic term uses a constant scalar mass. Integration and variation require the additional hypotheses in section 8. All local statements exclude singularities and zeros of $\rho$.

These are **Supplied** analytic hypotheses. The proof checker establishes identities over a commutative ring with derivations and supplied inverse elements and derivative laws. It does not construct the functions, establish their domains, or prove a theorem about solutions of a partial differential equation. Reading the ring statements as the real-function formulas uses ordinary differential calculus; the companion states the exact translation.

## 2. The residual identity

Write $a=\sqrt\rho$ and $E=e^{i\varphi/\hbar}$. Define

- $H=\partial_t\varphi+\tfrac{1}{2m}|\nabla\varphi|^2+V$,
- $C=\partial_t\rho+\nabla\cdot(\rho\,\nabla\varphi/m)$,
- $S[\psi]=i\hbar\,\partial_t\psi+\tfrac{\hbar^2}{2m}\Delta\psi-V\psi$.

Product and chain rules give

$$a\,S[aE]=E\left(\tfrac{i\hbar}{2}C-a^2H+\tfrac{\hbar^2}{2m}a\,\Delta a\right).$$

**Derived**, as ring algebra checked in one and three dimensions, and **Witnessed** by exact symbolic computation in those dimensions. The phase derivative rule $\partial E=(i/\hbar)(\partial\varphi)E$ is supplied to the proof checker. The identity does not assume $H=0$ or $C=0$.

## 3. Exactness of a classical branch

If $H=C=0$, the identity reduces to

$$S[\psi]=\frac{\hbar^2}{2m}(\Delta a)E=-Q\psi,\qquad
Q=-\frac{\hbar^2}{2m}\frac{\Delta a}{a}.$$

**Theorem A (Derived, conditional checked algebra).** Under the regularity and positivity assumptions of section 1, and with both classical equations $H=C=0$, a branch solves the Schrödinger equation exactly if and only if $\Delta a=0$. The checked one- and three-dimensional ring versions require the amplitude, phase factor, mass and $\hbar$ to be invertible. The analytic interpretation satisfies those conditions locally.

This criterion concerns a branch whose phase solves the classical equation. It does not impose harmonic amplitude on an arbitrary exact quantum wave or on a sum of branches.

**Whole-line consequence in one dimension (Derived by the following argument).** At each fixed time, $a''=0$ on the whole real line implies $a=ux+v$. Moreover,

$$\int_{-R}^{R}(ux+v)^2\,dx=\frac23R(R^2u^2+3v^2),$$

an integral also **Witnessed** by exact computation. For real $u,v$ it diverges as $R\to\infty$ unless both are zero. Thus no normalised smooth single branch on the whole line satisfies the criterion. This argument is not a proof-checker result. It does not apply unchanged to a bounded interval, several branches, or distributional kernels. For example, a free point-source kernel has amplitude constant in position and is not itself a normalised state.

The expression $Q$ is the usual quantum potential in the Madelung–Bohm formulation (**Supplied**, historical attribution). The residual identity states precisely when it can be omitted in this construction.

## 4. Explicit branches that pass the local test

The following choices have $H=C=S=0$ on the stated domains (**Witnessed**). Overall nonzero constant factors are omitted. Here $r=|x|$, $p$ is real, and $\omega>0$.

| Branch | Amplitude $a$ | Phase $\varphi$ and potential $V$ | Domain |
| --- | --- | --- | --- |
| Free point-source kernel, one dimension | $t^{-1/2}$ | $\varphi=mx^2/(2t)$, $V=0$ | $t>0$ |
| Stationary outgoing radial branch, three dimensions | $1/r$ | $\varphi=pr-p^2t/(2m)$, $V=0$ | $r>0$ |
| Constant-amplitude free branch | $1$ | $\varphi=px-p^2t/(2m)$, $V=0$ | all $x,t$ |
| Oscillator point-source kernel, one dimension | $(\sin\omega t)^{-1/2}$ | $\varphi=m\omega x^2\cot(\omega t)/2$, $V=m\omega^2x^2/2$ | $0<\omega t<\pi$ |
| Free point-source kernel, two dimensions | $1/t$ | $\varphi=mr^2/(2t)$, $V=0$ | $t>0$ |

Each amplitude has zero Laplacian on its domain. The stationary $1/r$ branch is not the time-dependent free kernel in three dimensions, whose amplitude is proportional to $t^{-3/2}$. The latter is also constant in position. None of these local checks establishes a propagator's normalisation, initial delta limit, composition law, or wall boundary conditions.

For comparison, the stationary outgoing radial choice $a=r^{-1/2}$ in two dimensions, with the same radial phase and $V=0$, satisfies $H=C=0$ but has $\Delta a=\tfrac14r^{-5/2}\ne0$ for $r>0$. Its wave is not exact (**Witnessed**).

## 5. Counterexample to Lemma 3.1 as printed

The printed lemma applies its branch formula to a classical action field and the density transported by the preceding path integral. Its proof removes position derivatives of that density because it is evaluated along a path. Evaluation along paths does not remove derivatives of the field $\rho(x,t)$.

Take $m,\hbar,\sigma>0$, $V=0$, fixed initial momentum $p_0=0$, and initial positions with density

$$\rho_0(x)=\frac{1}{\sqrt{2\pi}\sigma}e^{-x^2/(2\sigma^2)},
\qquad \int_{\mathbb R}\rho_0(x)\,dx=1.$$

Every path is $x(t)=x_0$, the action is $\varphi=0$, and the path-density formula gives $\rho(x,t)=\rho_0(x)$. Both classical residuals vanish. The constructed wave is static:

$$\psi(x,t)=(2\pi\sigma^2)^{-1/4}e^{-x^2/(4\sigma^2)},$$

$$S[\psi]=\frac{\hbar^2}{8m\sigma^4}(x^2-2\sigma^2)\psi.$$

The residual is **not identically zero**: at $x=0$ it equals $-\hbar^2\psi(0)/(4m\sigma^2)\ne0$. It does vanish at $x=\pm\sqrt2\,\sigma$. Normalisation, transport, both classical equations and this residual are **Witnessed** by exact symbolic computation.

The premise comparison is as follows.

| Printed requirement | This example |
| --- | --- |
| Piecewise twice differentiable Hamiltonian; invertible mass | $p^2/(2m)$ is smooth and $m>0$ |
| Classical extremal action with initial position or momentum specified | Fix $p_0=0$; the single field $\varphi=0$ gives the rest paths for all $x_0$ |
| Allowed paths and constraints | No wall or active constraint; $\dot x=0$ and $\dot p=0$ |
| Transported density in the path formula | $\Delta\varphi/m=0$, so the exponential transport factor is 1 |
| Normalised initial ensemble density | One ensemble member of weight 1 with the Gaussian position density above |
| Branch regularity | No branch point; the wave is smooth everywhere |

The table was compared with the publisher's edition of the article: Theorem 2.4 with its density formula and normalisation sentence, Lemma 3.1 with its proof, and Theorem 3.2.

Thus Lemma 3.1 as printed fails on its broad reading allowing the initial ensemble density specified by Theorem 2.4. The later restriction to distributional kernels excludes this normalised single-branch density. The Gaussian does not refute that restricted assertion or a correct reconstruction by integration against a propagator.

**Derived in conditional ring form:** the proof checker verifies the classical equations and closed residual for an amplitude $G$ obeying $D_tG=0$ and $2D_xG=-xG/\sigma^2$. Its proof that the residual is a nonzero ring element also requires $D_xx=1$, the stated constant derivative laws, invertible $G,m,\hbar,\sigma$, and $2\ne0$. It does not assert pointwise nonvanishing. The concrete Gaussian and its derivative rules are supplied to this interpretation, not constructed by the proof checker.

The exact free solution from the same initial wave spreads. In particular,

$$|\psi_{\rm free}(0,t)|^2=
\frac{1}{\sqrt{2\pi}\sigma}
\left(1+\frac{\hbar^2t^2}{4m^2\sigma^4}\right)^{-1/2}.$$

The solution, its initial value, its density formula and its integral 1 at every real $t$ are **Witnessed** symbolically. The classical construction instead keeps the initial peak constant.

**A second, local example.** Let $\lambda\ne0$, $c=3\lambda/(2m)$,
$\varphi=\lambda tx^3$, $a=(1+cxt^2)^{-1}$ and
$V=-\lambda x^3-9\lambda^2t^2x^4/(2m)$, on $1+cxt^2>0$.
Then $H=C=0$ and

$$S[aE]=\frac{\hbar^2c^2t^4}{m(1+cxt^2)^3}E.$$

At $t=0$ the amplitude is 1, the phase is 0, and the residual is 0; at $t\ne0$ the displayed residual is nonzero on this domain. The algebra is **Derived** conditionally and the explicit functions are **Witnessed**. This density is not normalisable on the whole line, so this example challenges only a local reading that admits such initial data.

## 6. Other claims and boundary conditions

| Step | Result and scope | Evidence |
| --- | --- | --- |
| Finite branch sums | $S[\sum_j\psi_j]=\sum_jS[\psi_j]$. Exact branches give an exact sum; nonzero residuals can also cancel. With $V=0$ and phase zero, $2+\cos x$ and $2-\cos x$ fail separately but sum to a constant exact wave. | Derived by the proof checker; explicit example Witnessed |
| Reflection between two walls | The four equal-amplitude phases printed in the example give a cosine product. A minus sign on each singly reflected branch gives the sine product required by Dirichlet walls. | Hand algebra below; computation Witnessed for mode $k=1$ |
| Step potential | For $0<p_T<p_0$, the printed matching system admits only zero incident/transmitted/reflected densities. A nonzero incident density therefore cannot satisfy it. The final displayed wave is the standard matched wave. | Witnessed |
| Quaternion phase derivative | A scalar-style exponential derivative can fail when the quaternion direction varies; the checked fixed-direction case passes. | Witnessed; not a verdict on the full relativistic construction |
| Measurement update and Born rule | A density update to the recorded outcome is imposed; the probability rule is retained as a postulate. | Supplied by the source |
| Relativistic equations and hydrogen spectrum | No verdict on their complete derivations follows from the nonrelativistic local identity alone. | Not checked here |
| Oscillator spectrum | The reply describes obtaining eigenfunctions through expansion of the kernel. This is distinct from importing an eigenfunction as initial data. | Supplied source description; full spectral argument not checked here |

For the reflection row, let $X=\pi kx/L$, $Y=\pi kx_0/L$, with integer $k\ge1$. After using $e^{2\pi ik}=1$, the equal-sign terms are
$e^{i(X-Y)},e^{i(X+Y)},e^{-i(X+Y)},e^{-i(X-Y)}$.
Their sum is $4\cos X\cos Y$. Replacing the signs by $(+,-,-,+)$ gives $4\sin X\sin Y$. These are **Derived** elementary factorizations for every such $k$; the symbolic receipt tests $k=1$ only. The cosine sum generally fails at the walls. A phase convention producing the reflected signs must be stated or derived.

## 7. Conditional reconstruction with the quantum potential

**Theorem B (Derived, conditional checked algebra, one and three dimensions).** Assume the regularity and positivity conditions of section 1 and the phase derivative rule. Assume $C=0$.

1. If $H+Q=0$, then $S[aE]=0$.
2. If instead $H=0$, then $S[aE]=-QaE$.

Part 1 is the Madelung reconstruction. It replaces the classical Hamilton–Jacobi equation; it does not retain $H=0$ as an additional premise. Because $Q$ depends on $\rho$, the phase and density equations are coupled. The resulting velocity field need not describe the original classical trajectories.

The theorem proves neither existence for given initial data nor continuation for all time. It does not treat zeros of $\rho$, singular initial kernels, operator domains, or unitarity.

## 8. The action and its variation

**Theorem C (Derived, conditional checked algebra).** For $\rho=a^2>0$ and a constant $k$, the Euler–Lagrange expression of $f=k|\nabla\rho|^2/\rho$ is

$$\frac{\partial f}{\partial\rho}
-\nabla\cdot\frac{\partial f}{\partial(\nabla\rho)}
=k\frac{|\nabla\rho|^2}{\rho^2}-2k\frac{\Delta\rho}{\rho}
=-4k\frac{\Delta a}{a}.$$

This algebra is checked in one, two and three dimensions. With $k=\hbar^2/(8m)$ the expression equals $Q$.

To specify the variational claim, use the density/phase functional

$$\mathcal A[\rho,\varphi]=
\int dt\,d^dx\left[
\rho\left(\partial_t\varphi+\frac{|\nabla\varphi|^2}{2m}+V\right)
+\frac{\hbar^2}{8m}\frac{|\nabla\rho|^2}{\rho}\right].$$

Take smooth variations with compact support, or impose conditions that make all boundary terms vanish, and require the displayed integrals to exist. Integration by parts gives
$\delta\mathcal A/\delta\varphi=-C$ and
$\delta\mathcal A/\delta\rho=H+Q$.
The overall negative of this functional gives the same stationary equations. The spatial integral of the Fisher term at a fixed time is an energy; its time integral is the term in this action.

Integration, admissible variations and integration by parts are **Supplied**. The proof checker verifies the algebraic Euler–Lagrange expression, not this functional-analytic statement. The positive coefficient is chosen, not derived from classical transport. Smolin's proposed many-particle route to it has separate assumptions discussed below.

## 9. A finite analogue in three parts

Take integers $a_0,\ldots,a_n$ with $n\ge2$, define $\rho_k=a_k^2$, and put

$$G(a)=\sum_{k=0}^{n-1}(a_{k+1}-a_k)^2,\qquad
L_j=a_{j+1}+a_{j-1}-2a_j,\quad 1\le j<n.$$

This nearest-neighbour sum is a candidate finite analogue of $\int|\nabla a|^2$; mesh, measure and convergence have not been specified.

**D1. Amplitude move (Derived, proof checker).** Changing one interior entry by an integer $e$ changes $G$ by exactly $-2eL_j+2e^2$. The coefficient of $e$ vanishes precisely when $L_j=0$; then every nonzero integer move increases $G$. This varies $a$, not $\rho$.

**D2. Density coefficient (two checked identities, a supplied extension and a computed ratio).** The same move changes $\rho_j$ by $2a_je+e^2$ (**Derived**). Extend the polynomial formulas to rational entries, choose positive amplitudes, and extract the coefficients of $e$ along this parametrized move. Their ratio is

$$\frac{[e]\big(G(a+e\,\delta_j)-G(a)\big)}
{[e]\big((a_j+e)^2-a_j^2\big)}
=-\frac{L_j}{a_j}.$$

Here $[e]$ means the coefficient of the first power of the formal variable $e$. It is well defined because $a_j>0$. It is not a derivative defined on an integer table, nor a claim that every positive rational density has a rational square root. The extension to rational amplitudes and the sign choice are **Supplied**; the pinned proof-checker statements give the integer coefficients separately and do not state their ratio.

For the weight $U_d=(\hbar^2/2m)G$, the coefficient ratio is multiplied by the supplied constant $\hbar^2/(2m)$, giving $-(\hbar^2/2m)L_j/a_j$. This has the form of $Q$ but does not establish a continuum limit.

It is not the ratio of actual finite changes. With neighbours $1,1$, centre $2$ and $e=1$, the two changes are $6$ and $5$, whereas the coefficient ratio is $1$. Nor do densities alone determine $G$ without a sign choice: neighbours $1,1$ and centre $+1$ or $-1$ give the same three densities but $G=0$ or $8$.

**Witnessed:** on 1080 closed rings of 3 to 6 entries, each entry 1 to 3, exact coefficient extraction gives $-L_j/a_j$ at all 5994 sites. The finite-move and sign examples above are also checked exactly.

**D3. Convergence (open).** No claim is proved that a scaled $-L_j/a_j$ tends to $-\Delta a/a$, or that finite variation tends to the variational expression of section 8.

**Alternative density quotients.** For positive rational $a,b$, compare the following fractions with $4(b-a)^2$:

| Denominator for $(b^2-a^2)^2$ | Difference from $4(b-a)^2$ |
| --- | --- |
| $(a+b)^2/4$ | $0$ |
| $a^2$ | $(b-a)^3(b+3a)/a^2$, which can have either sign |
| $(a^2+b^2)/2$ | $-2(b-a)^4/(a^2+b^2)\le0$ |

The underlying cross-multiplied integer identities are **Derived** by the proof checker. These quotient interpretations additionally use division by the stated nonzero denominators and positivity; they are elementary algebra, not the literal integer theorem statements.

**Witnessed coefficient comparisons:** on those rings the second and third quotient sums each agree with the first sum's coefficient $-4L_j/a_j$ at 666 of 5994 sites, differing at the other 5328. All three agree on constant rings. For $(M,M+1,M,M-1)$, the relative difference of the second sum's coefficient at the second site is $7111/532400$, $6105601/41212040000$ and $6010506001/4012012004000000$ at $M=10,100,1000$ respectively. These three values decrease; no limit or general formula for this difference is proved.

**Witnessed amplitude checks:** the ring step identity passes 29970 cases, and only constant rings in this census have every second difference zero. These are bounded computations, distinct from the integer proof.

## 10. Assumptions and outstanding work

| Import or assumption | Purpose and first use | Evidence or outstanding obligation |
| --- | --- | --- |
| Real functions, derivatives, constants and positive density | Interpret section 2 and divide by amplitude | Supplied; the checked ring is not a construction of this analytic model |
| Phase factor and its derivative rule | Form $aE$ in section 2 | Supplied to the proof checker |
| Gaussian function, derivative rules and integral | Counterexample in section 5 | Witnessed symbolically; no proof-checker construction of the function |
| A solution of the changed pair | Apply section 7 | Existence and duration are not addressed |
| Integrals and admissible variations | Section 8 | Supplied integration by parts and boundary conditions |
| Rational amplitude extension, division and positive branch | Coefficient ratio and quotient table in section 9 | Stated assumptions; integer cleared identities do not supply them |
| Mesh, scaling, measure and convergence | Identify section 9 with section 8 | Open, separately for values and variations |
| Probability rule for measurements | Interpret $|\psi|^2$ as measurement probabilities | Retained as a source postulate; normalising a classical density does not derive it |
| Measurement update | Source's collapse claim | Supplied update rule |
| Kernel initial limit, operator domain and evolution law | Source's Theorem 3.2 | Must be established for the proposed kernel and boundary conditions |
| Many-particle limit and normalisation | Smolin's proposed Fisher term | Not established here |
| Choice of variety, time and kinetic term | Barbour and Smolin's dynamics | Supplied by that programme |

D1 and the cleared polynomial identities use only integers, finite sums and products. The quotient table additionally needs the division assumptions. No item is discharged by agreement among reviewers.

## 11. Related finite and continuum proposals

**Barbour and Smolin (1992).** For finite connected undirected simple graphs, with neighbourhoods taken as induced graphs with the central vertex marked, distinguishing every pair at some radius is equivalent to having only the identity automorphism (**Derived**, proof checker). The equivalence uses all radii; the formal reduction to radius at most $N-1$ is a separate open item. Nonexistence on 2, 3 and 4 vertices is also checked. An exact census through seven vertices finds 144 connected asymmetric graphs at seven vertices **up to isomorphism**, or 725760 labelled graphs (**Witnessed**). These statements contain no dynamics. The programme's continuum and quantum steps are not established by this census.

**Smolin (2015).** The continuum Fisher variation agrees with section 8 under its assumptions. The many-particle limit, finite-number corrections and physical reading of the density remain separate. The finite sum in section 9 is a declared analogue, not a derivation of that limit from the graph census or the source's particle model.

## 12. Kernels, stationary mappings and what remains open

The authors' September reply acknowledges the harmonicity assumption and distinguishes a kernel branch from a general wave obtained by integrating kernels against initial data. A superposed wave can have nonzero $Q$ even when the individual classical kernels have zero $Q$. The Gaussian counterexample does not contradict that distinction.

For a kernel branch with $H=C=0$ in the original variables, Theorem A gives the local criterion. It does not itself classify potentials for which the required classical kernels exist. The free and oscillator kernels provide examples, not that classification.

A composition of the particular form $a(x,t)=R(T(x,t))$ satisfies

$$\Delta a=R''(T)|\nabla T|^2+R'(T)\Delta T.$$

This chain rule is **Witnessed** symbolically. A position-dependent $T$ need not make the expression nonzero: $T=x$, $R(T)=T$ gives zero. Nor does it make it zero automatically. The calculation applies to that composition, not to every meaning of time rescaling.

The authors describe the Duru–Kleinert step instead as a fixed-energy equivalence of stationary differential operators, followed by $\psi_k(q,t)=e^{-iE_kt/\hbar}\Psi_k(q)$. That route must be assessed through its operator identity, transformation of the measure, and domain and boundary hypotheses. It does not imply that the polar phase of the final eigenfunction solves the classical Hamilton–Jacobi equation.

For example, the oscillator ground state has
$a=e^{-m\omega x^2/(2\hbar)}$,
$\varphi=-\hbar\omega t/2$ and $V=m\omega^2x^2/2$.
Here $C=S=0$ but

$$H=V-\frac{\hbar\omega}{2},\qquad
Q=\frac{\hbar\omega}{2}-V,\qquad
\frac{a''}{a}=\frac{m^2\omega^2x^2}{\hbar^2}-\frac{m\omega}{\hbar}.$$

These equalities are **Witnessed**. Thus exact stationary eigenwaves need $H+Q=0$, not generally $H=0$ or harmonic amplitude. Applying the classical criterion to them would require the additional classical premise.

Finally, a local kernel solution is not yet a propagator. A sufficient evolution theorem must handle the normalised delta initial limit, operator domain and boundary conditions, uniqueness, and the resulting composition and unitarity properties. Some of these properties may follow from the others under appropriate hypotheses; they need not all be independent axioms. Continuous superposition also requires justified integration and convergence. None is established by the finite-sum proof alone.

**The follow-up of October 2026 (Supplied; its second version was read in full).** Its abstract states that the method of the 2026 paper "requires that the propagated classical square root density along each stationary action path is harmonic", and that in other cases residual terms of Bohm type were to be removed by a time rescaling. That is the condition of Theorem A, now stated by the authors. The follow-up then replaces the Hamilton–Jacobi equation by $K[W]=0$ for a complex action $W$, with $\psi=e^{iW/\hbar}$, where (written here with constant mass and no vector potential)

$$K[W]=\partial_tW+\frac{\nabla W\cdot\nabla W}{2m}+V-\frac{i\hbar}{2m}\Delta W,\qquad
\nabla W\cdot\nabla W:=\sum_j(\partial_jW)^2 .$$

The contraction is complex bilinear; no conjugation is taken. This matches the follow-up, which writes the term with a transpose. With a conjugated square the first identity below fails: for the oscillator ground state written as $W=-\hbar\omega t/2+i m\omega x^2/2$, the bilinear form gives $K[W]=0$ and the conjugated form gives $m\omega^2x^2$ (**Witnessed**).

Two identities relate this equation to the present page. They hold for an unspecified complex $W$, and in the second for real $\varphi$ and $a>0$ (**Witnessed**, exact symbolic computation, one and three dimensions):

$$S\big[e^{iW/\hbar}\big]=-K[W]\,e^{iW/\hbar},\qquad
K[\varphi-i\hbar\ln a]=(H+Q)-\frac{i\hbar}{2a^2}\,C .$$

For a supplied smooth $W$, the first says that $e^{iW/\hbar}$ solves the Schrödinger equation exactly when $K[W]=0$. In the other direction the statement is local: on a part of the domain where $\psi\neq0$, after a smooth logarithm is chosen, $W=-i\hbar\log\psi$ turns the Schrödinger equation into $K[W]=0$. A single-valued $W$ on the whole domain needs a further condition on the phase. Example (**Witnessed**): $\psi=x+iy$ with $V=0$, on the domain with the axis $x=y=0$ removed, is nowhere zero and solves the free equation, yet $\oint d\psi/\psi=2\pi i$ around the axis, where a single-valued $W$ would give $0$. The follow-up itself notes that this transformation is known. The second says that, for a branch written with a real phase and a positive amplitude, the new equation holds exactly when $H+Q=0$ and $C=0$, the changed pair of Theorem B. In that splitting $Q=-(\hbar^2/2m)\,(\Delta\ln a+|\nabla\ln a|^2)$, with $\ln a$ real: the first part is the added term acting on the imaginary part $-\hbar\ln a$ of $W$, and the second comes from the bilinear square, in which the term $-i\hbar\nabla\ln a$ of $\nabla W$ contributes $-\hbar^2|\nabla\ln a|^2$ (**Witnessed**, same computation). The correction $Q$ is therefore present in the follow-up's equation; it is carried by the imaginary part of the action and is not written as a separate potential.

The follow-up reads the added term as the volumetric stress of a classical continuum, with real velocities, paths and stresses when the stationary action is imaginary. It states that the Bohm term is then always zero and that its construction differs from Madelung's. That reading is the authors' (**Supplied**) and is not assessed here. What the identities establish is narrower: the input of the follow-up's construction is a solution of an equation equivalent to the Schrödinger equation, and no longer a solution of the Hamilton–Jacobi equation used in the 2026 paper. Its eigenvalue procedure and its worked examples (a relativistic propagator, the oscillator, a pendulum, two slits) were read and not checked.

**Theorem 3.2 is not refuted here. Lemma 3.1 as printed, with its broad initial-density premises, fails.**

## 13. What a corrected statement must specify

1. For a branch with classical $H=C=0$, require $\Delta\sqrt{\rho_j}=0$ in the variables of the claimed Schrödinger equation. The abstract of the October follow-up states this requirement; the printed lemma does not.
2. State the admissible kernel data and potential class explicitly; do not extend a kernel result to every normalised single-branch density.
3. For a transformed stationary equation, state and prove the actual operator equivalence. Harmonicity of the final eigenfunction is not a necessary condition in general.
4. Establish the evolution theorem for the kernels used in Theorem 3.2, with initial and boundary conditions.
5. Derive or supply reflection signs and step matching.
6. Keep the probability and measurement-update assumptions distinct from the residual identity.

A correction with those hypotheses would be consistent with the local criterion. Retaining the broad printed branchwise lemma retains the Gaussian counterexample.

## 14. Limits of this review

The proof-checker results are conditional algebra. Exact symbolic checks support the explicit functions; bounded rational computations support the listed finite cases. No result here establishes analytic existence, convergence from finite tables, behavior at amplitude zeros or caustics, a general propagator, or the complete relativistic and hydrogen constructions. The companion records the source editions and access limitations.

The established mathematical conclusion is local and precise: under the classical pair the residual is $-Q\psi$; under the changed pair $H+Q=C=0$ it vanishes. The finite identities give a separate algebraic analogue whose continuum interpretation remains open.