# When does classical action give an exact quantum wave?

**Jeremy H. Carroll**

Working paper · 20 November 2026

## Abstract

A classical action supplies a phase. A transported ensemble supplies an amplitude. Under what terms does their product solve the Schrödinger equation? For a smooth positive branch the spatial Laplacian of the amplitude must vanish. I test this condition on a point source in the potential $V(x)=\lambda x^4$. Along the central ray the classical transport gives a Schrödinger residual per unit wave of $3\lambda\hbar^2t^2/(10m^2)$. Even a smooth reweighting of the initial momenta cannot remove it throughout a time interval. Two boundary examples expose independent requirements. A box propagator needs the odd reflection signs and the normalization of a two-point kernel. A transmitted wave at a finite step needs a common total energy as well as interface matching. These calculations identify what classical transport supplies, what the boundary problem supplies, and which claims about a sum over paths remain open.

## The claim under examination

Lohmiller and Slotine construct branch waves from a real classical action and a transported density. Their published Lemma 3.1 allows a normalized initial density. Their subsequent reply focuses on propagation from a given initial position or momentum. The distinction matters. A prepared wave is a function of the arrival coordinate. A position-space propagator has both a source and an arrival coordinate, and must reproduce arbitrary input by integration. Its individual branches need not be normalizable states. The October follow-up explicitly requires harmonic branch amplitudes for the earlier construction and proposes modified dynamics for other potentials. I examine the original dynamics in the original position and time variables. [Published article, pp. 5–6](https://doi.org/10.1098/rspa.2025.0413) · [Authors’ reply, v5](https://arxiv.org/abs/2605.20443v5) · [Follow-up, v2](https://arxiv.org/abs/2609.14480v2)

## What one branch supplies

Let $m,\hbar>0$ be constants, $V$ a real scalar potential, $\phi$ a real action, $a=\sqrt{\rho}>0$, and $\psi=au$ with $u=e^{i\phi/\hbar}$. Use one continuous time derivative and two continuous spatial derivatives where the calculation calls for them. Write

$$
\mathcal S=i\hbar\partial_t+\frac{\hbar^2}{2m}\Delta-V,\qquad
H=\partial_t\phi+\frac{|\nabla\phi|^2}{2m}+V,\qquad
C=\partial_t(a^2)+\nabla\!\cdot\!\left(a^2\frac{\nabla\phi}{m}\right).
$$

$H=0$ is the classical Hamilton–Jacobi equation. $C=0$ transports density along its velocity field. The product rule gives

$$
\frac{\Delta(au)}{u}=\Delta a+\frac{i}{\hbar}(2\nabla a\cdot\nabla\phi+a\Delta\phi)
-\frac{a}{\hbar^2}|\nabla\phi|^2,\qquad
i\hbar\frac{\partial_t(au)}{u}=i\hbar\partial_ta-a\partial_t\phi .
$$

Multiplying by $a$ and collecting terms yields

$$
a\,\mathcal S\psi=u\left(\frac{i\hbar}{2}C-a^2H+\frac{\hbar^2}{2m}a\Delta a\right).
$$

**Branch criterion.** If $H=C=0$, then $\mathcal S\psi/\psi=(\hbar^2/2m)\Delta a/a$. Thus $\psi$ is exact on the patch if and only if $a$ is harmonic there. This is the amplitude term of the Madelung equations. Vattay had already identified its omission in the published derivation. The criterion lets us test a specified source or boundary construction. [Madelung](https://doi.org/10.1007/BF01400394) · [Vattay’s comment](https://arxiv.org/abs/2605.02621) · [Omega derivation DER-11514](../../dag/derivations/10_quantum_intake/phase_kernels/der_11510_schrodinger_extensions.md)

**A normalized state.** On the line take $V=\phi=0$ and $\rho(x)=e^{-x^2/(2\sigma^2)}/(\sqrt{2\pi}\sigma)$, $\sigma>0$. The classical paths stay at their starting points. Pushing forward the initial density as in the article’s equation (2.6) returns exactly $\rho$, so both classical equations hold. For $a=\sqrt{\rho}$ the residual divided by the wave is $\hbar^2(x^2-2\sigma^2)/(8m\sigma^4)$. At the origin it equals $-\hbar^2/(4m\sigma^2)$. This is a counterexample to the normalized-density reading of Lemma 3.1. Its initial configuration is a Gaussian ensemble.

There is a stronger whole-space consequence. At any time when $a\in L^2(\mathbb R^d)$ and $\Delta a=0$ distributionally on all of $\mathbb R^d$, $d\ge1$, the Fourier transform obeys $|\xi|^2\widehat a=0$. It vanishes off the origin, and a singleton has zero Lebesgue measure. Plancherel gives $a=0$ in $L^2$. Consequently a single smooth classical branch subject to the criterion everywhere cannot carry a normalized state on the whole space. Boundaries, singular sources and sums change the terms of that assertion.

## A point source in a quartic potential

Can a point source alone enforce the harmonicity missing from the Gaussian example? Take $V(x)=\lambda x^4$ with $\lambda>0$ and launch rays at $x=0$ with initial momentum $p$. Write $X(t,p)$ for the classical position and $J=\partial_pX$. Work near the central ray $p=0$ at any fixed $t>0$. Here $J(t,0)=t/m>0$, so momentum labels the local branch uniquely. Let $\phi(t,x)$ be the action along this branch. The endpoint variation of $\int_0^t(m\dot X^2/2-\lambda X^4)\,ds$ gives $\phi_x=m\dot X$ and $H=0$. Transport of a momentum density $b(p)^2\,dp$ gives the positive amplitude

$$
a(t,X(t,p))=\frac{b(p)}{\sqrt{J(t,p)}} .
$$

Indeed $a^2\,dx=b^2\,dp$, hence $C=0$. Constant positive $b$ near zero gives the usual local point-source Jacobian amplitude. One may choose $b$ smooth and compactly supported with $\int b^2\,dp=1$. The resulting classical position density tends weakly to the point mass at zero as $t\downarrow0$. A delta initial condition for the *wave kernel* is a separate operator requirement. [Van Vleck’s classical action determinant](https://doi.org/10.1073/pnas.14.2.178)

**Proposition.** For $b$ constant and positive near zero, the residual along the central ray is

$$
\frac{\mathcal S\psi(t,0)}{\psi(t,0)}=\frac{3\lambda\hbar^2}{10m^2}\,t^2 .
$$

More generally, no time-independent $C^2$ weight with $b(0)>0$ makes this one branch exact along the central ray on an open time interval.

**Proof.** The solution of $m\ddot X=-4\lambda X^3$, with $X(0,p)=0$ and $\dot X(0,p)=p/m$, is odd and analytic in $p$ near zero. Its linear coefficient is $t/m$. The cubic coefficient has second time derivative $-4\lambda t^3/m^4$ and zero initial value and slope. Thus, at each fixed $t>0$,

$$
X(t,p)=\frac{t}{m}p-\frac{\lambda t^5}{5m^4}p^3+O(p^5).
$$

At $p=0$, $J_p=0$, $J_{pp}=-6\lambda t^5/(5m^4)$ and $\partial_x=J^{-1}\partial_p$. Applying this twice to $b/\sqrt J$ gives the exact central value

$$
\frac{a_{xx}(t,0)}{a(t,0)}
=\frac{m^2}{t^2}\frac{b''(0)}{b(0)}
  +\frac{3\lambda t^2}{5m}.
$$

Higher Taylor coefficients drop out at the central ray. For constant local weight the branch criterion gives the displayed residual. For general $b$, cancellation throughout an interval would require one fixed number $b''(0)/b(0)$ to equal $-3\lambda t^4/(5m^3)$ at every time in that interval. This proves both assertions.

An independent check uses the action $S(t,x,y)$ with both endpoints variable. Near $x=y=0$ the classical trajectory differs from the straight segment $\ell(s)=(1-s)y+sx$ by terms of degree three in the endpoints, with $0\le s\le1$. The cross term in the kinetic action integrates to zero because the endpoints are fixed. Through degree four the action is therefore $m(x-y)^2/(2t)-\lambda t\int_0^1\ell(s)^4\,ds$. The classical identity $p=-S_y$ gives $D=-S_{xy}=1/J$. At the origin $D=m/t$, $D_x=0$ by parity, and $D_{xx}=24\lambda t\int_0^1s^3(1-s)\,ds=6\lambda t/5$. Thus $(\sqrt D)_{xx}/\sqrt D=D_{xx}/(2D)$ gives the same coefficient. The [exact Rust check](../../code/rust/src/classical_action_wave/tests/quartic_point_source.rs) differentiates this endpoint polynomial.

The ray is regular at every evaluation point. Its failure therefore precedes any need to prescribe a rule at a caustic. The calculation concerns the direct branch in the original variables. Other rays can reach the same endpoint. To deduce failure of a proposed *total* quartic propagator one would have to specify their weights and prove that their residuals fail to cancel.

## From a branch to an evolution operator

For finitely many branches in the same potential, linearity gives $\mathcal S(\sum_j\psi_j)=\sum_j\mathcal S\psi_j$. Individual harmonicity is sufficient. The exact condition on the sum is cancellation. For instance, take $V=\phi_1=\phi_2=0$ and $a_1=2+\cos x$, $a_2=2-\cos x$. Both are positive and stationary. Their residuals are opposite multiples of $\cos x$, and their sum is the exact constant wave $4$. Integrating infinitely many branches requires its own justification for interchanging differentiation and integration. An evolution operator also needs a specified domain, a source measure, the identity at time zero and a composition law. [Omega finite-sum derivation DER-15101](../../dag/derivations/integration/tfqm/classical_action_wave.md)

## The box as a propagator

Example 3.7 uses four path phases between two hard walls at $0,L$. Set $X=n\pi x/L$, $Y=n\pi y/L$ where $y$ is the source and $n\ge1$. At the stated momenta the four equal weights produce $2\cos(X-Y)+2\cos(X+Y)=4\cos X\cos Y$. Subtracting the reflected pair gives $2\cos(X-Y)-2\cos(X+Y)=4\sin X\sin Y$. The minus sign enforces Dirichlet boundary values. With that sign in place, the printed coefficient $\sqrt{2/L}$ still needs a second test. Put $s_n(x)=\sin(n\pi x/L)$. Since $\int_0^L s_n(y)s_j(y)\,dy=(L/2)\delta_{nj}$, a sine-product kernel with coefficient $c$ sends $s_j$ to $(cL/2)s_j$ at time zero. For source measure $dy$ the identity requires $c=2/L$. Each of the two normalized modes contributes one factor $\sqrt{2/L}$. Using it once doubles every mode at $L=8$. [Published Example 3.7, pp. 10–11](https://doi.org/10.1098/rspa.2025.0413)

The corrected signs and coefficient give an actual propagator. Set $\alpha=\hbar/(2m)$, $z=\epsilon+i\alpha t$, $\epsilon>0$, and $g_z(u)=(4\pi z)^{-1/2}\exp[-u^2/(4z)]$, choosing the root positive at real $z>0$. On the line this has Fourier multiplier $e^{-z\xi^2}$. Plancherel and dominated convergence as $\epsilon\downarrow0$ give the unitary free group with multiplier $e^{-i\alpha t\xi^2}$. It is strongly continuous on $L^2(\mathbb R)$ and differentiates to the free Schrödinger equation on $H^2(\mathbb R)$.

On the interval extend initial data oddly and $2L$-periodically. Folding the convolution over the interval and taking the Fourier series of the periodized Gaussian gives, for $\epsilon>0$,

$$
\begin{aligned}
K_z(x,y)
&=\sum_{\ell\in\mathbb Z}\big[g_z(x-y+2\ell L)-g_z(x+y+2\ell L)\big]\\
&=\frac{2}{L}\sum_{n\ge1}e^{-z(n\pi/L)^2}s_n(x)s_n(y).
\end{aligned}
$$

The damped sums converge absolutely. In the second line each normalized sine coefficient tends to multiplication by $e^{-iE_nt/\hbar}$, $E_n=\hbar^2(n\pi/L)^2/(2m)$. Completeness and Parseval give convergence in $L^2$ for every input. The factors have unit modulus, multiply under addition of times and equal one at zero. For each initial state in $H^2(0,L)\cap H^1_0(0,L)$, differentiating its coefficients gives the unique strong Schrödinger solution with zero values at both walls. The initial kernel is $\delta(x-y)$ distributionally. This argument uses a strong operator limit at real time. [Flores-González, Morales-Técotl and Reyes on the image construction](https://arxiv.org/abs/1302.1906)

## A common energy at the potential step

In Example 3.8 take $V=0$ for $x<0$ and $V=V_\infty>0$ for $x>0$, with equal mass and $E=p_0^2/(2m)=p_T^2/(2m)+V_\infty$. Let $q=p_T/p_0$ with $0<q<1$. Page 12 prints the transmitted action $p_Tx-p_T^2t/(2m)$. Substitution gives $H=V_\infty$ and $\mathcal S\psi_T=-V_\infty\psi_T$ for constant transmitted amplitude. With $m=1,p_0=5,p_T=3$ the two printed temporal energies are $25/2$ and $9/2$. Waves with those frequencies cannot match for all times at a nonzero interface value. The required right-hand action is $p_Tx-Et$. [Published Example 3.8, pp. 11–12](https://doi.org/10.1098/rspa.2025.0413)

There is an independent problem with the densities. Dividing the three printed equations by the corresponding incident velocity factors gives

$$
\rho_0=\rho_T+q\rho_R,\qquad
\rho_0=\rho_T+\rho_R,\qquad
\rho_0+\rho_R=(1+q^2)\rho_T.
$$

The first two force $\rho_R=0$. The last then gives $q^2\rho_T=0$, so every density vanishes. For a finite step without a point interaction, integrating the stationary equation across zero gives continuity of the derivative, and the operator domain also gives continuity of the wave. With common time factor $e^{-iEt/\hbar}$ and unit incident amplitude these conditions read $1+r=\tau$ and $1-r=q\tau$. Hence

$$
r=\frac{1-q}{1+q},\qquad \tau=\frac{2}{1+q},\qquad |r|^2+q|\tau|^2=1 .
$$

The numerical example gives $r=1/4$, $\tau=5/4$. The transmitted current carries the velocity factor $q$. These conclusions cover the propagating, above-barrier regime.

## What restores exactness for a general positive density?

Define $Q=-\hbar^2\Delta a/(2ma)$. The branch identity gives exact Schrödinger evolution if $C=0$ and $H+Q=0$. One way to supply those equations is to take stationary variations of

$$
\int\left[\rho\left(\phi_t+\frac{|\nabla\phi|^2}{2m}+V\right)
+\frac{\hbar^2}{8m}\frac{|\nabla\rho|^2}{\rho}\right]\,dx\,dt .
$$

For smooth positive $\rho$ and compactly supported variations, varying $\phi$ gives $-C$. With $a=\sqrt\rho$ the last term becomes $\hbar^2|\nabla a|^2/(2m)$. Integration by parts and $\delta a=\delta\rho/(2a)$ give $Q$ as its density variation. Its coefficient is supplied. This is a conditional reconstruction of Madelung dynamics.

There is a finite identity alongside this calculation. On a periodic ring of at least three sites let $G=\sum_j(a_{j+1}-a_j)^2$ and $L_j=a_{j-1}-2a_j+a_{j+1}$. Moving $a_j$ by $e$ changes $G$ by $-2L_je+2e^2$ and $a_j^2$ by $2a_je+e^2$. At $a_j>0$ the ratio of the linear coefficients is $-L_j/a_j$. Passing from this algebra to continuum dynamics would require a scaling, convergence of variations and the physical coefficient. [Omega finite Fisher derivation DER-336](../../dag/derivations/09_information/der_336_discrete_fisher_exact_step_and_three_forms.md)

## Conclusion

A point source can have a regular classical ray whose transported amplitude already fails the local Schrödinger equation. The quartic calculation gives the size and sign of that failure. In the free interval the odd image construction succeeds because it also supplies the boundary rule and the identity on initial data. At the potential step a common temporal energy makes interface matching possible. The outstanding question for a more general reconstruction is whether a specified branch sum, or an explicitly defined change of operator with its measure and domain, gives the same evolution for every initial state. The local criterion and two solvable boundary problems provide concrete tests for that claim.

The accompanying [claim ledger](paper_claim_ledger.md) records the terms and evidence for each result. The [source map](source_map.yaml) locates the derivations, proofs, Rust implementation and replay.
