# When does classical action give an exact quantum wave?

**Author:** Jeremy H. Carroll
**Subtitle:** Point-source transport, a one-dimensional classification, and two boundary problems
**Version:** v0.3 0.3
**Date:** 2027-01-01

## Abstract

Consider a particle on a line with constant mass and a real, time-independent potential. Launch classical trajectories from a point, transport a locally uniform density in initial momentum, and multiply its square root by the exponential of the classical action. I prove that this direct branch solves the Schrödinger equation locally for every source at short times if and only if the potential is at most quadratic. Testing only the ray with zero initial momentum at each source suffices. The first amplitude-curvature coefficient detects the fourth derivative of the potential. When that derivative vanishes throughout the interval, a second coefficient detects the square of the third derivative. For a quartic potential the defect on the central ray is exact for every time on its regular branch and cannot be eliminated over a time interval by any fixed smooth positive central weight. The argument permits position-dependent branch amplitudes. Its conclusion concerns a single branch in the original physical coordinates. A Gaussian state, a Dirichlet interval and a finite potential step illustrate how preparation, boundary conditions and branch summation change the question.

## 1. Introduction

Launching a particle from a point with a specified momentum gives one classical trajectory. Launching a distribution of momenta from the same point gives an ensemble. Its trajectories determine how much of the ensemble reaches a small interval around a detector. If the classical action supplies the phase of a wave, does the square root of this transported density supply its amplitude? Free motion gives an encouraging answer. A quartic potential lets us compute exactly where the construction fails.

Lohmiller and Slotine propose to build quantum waves from the actions and transported densities of classical paths. Their printed Lemma 3.1 treats normalized initial density, and Theorem 3.2 combines branches into a wave or a kernel. Their later reply stresses a source specified by initial position or momentum. Their October follow-up explicitly requires harmonic branch amplitude in the earlier construction and changes the dynamics to handle other cases. These formulations pose distinct mathematical problems. A state has a norm. A two-point kernel acts on arbitrary states by integration. Its classical branch at a fixed source may itself have infinite norm. [Published article, pp. 5–6](https://doi.org/10.1098/rspa.2025.0413) · [Authors’ reply, v5](https://arxiv.org/abs/2605.20443v5) · [Nonlinear follow-up, v2](https://arxiv.org/abs/2609.14480v2)

The question here is deliberately local at first. Take a stationary potential $V$ on a connected open interval. From each $y$ follow the ray with initial momentum zero and resolve its neighbouring endpoints using the initial momentum $p$. The ordinary Jacobian of that map sets the amplitude. Theorem 3.1 proves that exactness on these selected rays for all sufficiently short times already forces $V'''=0$ throughout the interval. Conversely every regular direct branch of a quadratic potential passes the local equation. Section 4 exhibits the failure in a quartic field at a point where the Jacobian never vanishes. Sections 5–7 turn to the separate question of evolving full states.

### 1.1 Relation to earlier results

Madelung obtained the phase and density equations by writing the wave in polar form. Van Vleck related classical trajectory spreading to the mixed endpoint derivative of the action. Vattay already identified the omitted amplitude term in the published branch calculation. The size of that term still has to be determined for the proposed source. [Madelung](https://doi.org/10.1007/BF01400394) · [Van Vleck](https://doi.org/10.1073/pnas.14.2.178) · [Vattay’s comment](https://arxiv.org/abs/2605.02621)

Semiz and Düztaş begin with a propagator of the form $f(t-t_0)e^{iS_{\rm cl}/\hbar}$ and derive a potential at most quadratic in position, with coefficients that may depend on time. Their prefactor has zero spatial curvature by construction. In Theorem 3.1 the potential is stationary, but classical transport determines the prefactor $J^{-1/2}$, which may vary with the arrival position. Even a nonconstant affine amplitude is harmonic on a one-dimensional patch. The theorem derives the restriction on the potential from the following local test. At each source one checks the endpoint reached from rest for all sufficiently short times. The curvature at that endpoint uses neighbouring trajectories. [Semiz and Düztaş, eq. (4)](https://arxiv.org/pdf/quant-ph/0608211)

Short-time expansions themselves have a longer history. Makri and Miller give terms through order $t^3$ in the short-time action, and de Gosson and Hiley obtain an $O(t^2)$ estimate for the quantum potential of a point-source propagator. The contribution here is the converse for the specified transported branch. Its $t^2$ curvature coefficient first forces $V^{(4)}$ to vanish on the interval. Only then does the $t^4$ coefficient exclude a genuine cubic. Priority for this precise one-ray-per-source statement remains open. [Makri and Miller](https://doi.org/10.1016/0009-2614(88)80058-7) · [De Gosson and Hiley, eq. (26)](https://arxiv.org/pdf/1304.4771)

## 2. What one branch supplies

Let $m,\hbar>0$ be constant, $V$ a real scalar potential, $\phi$ a real action and $a=\sqrt{\rho}>0$. Write $\psi=a u$ with $u=e^{i\phi/\hbar}$. On an open patch where the required first time and second space derivatives are continuous define

$$
\mathcal S=i\hbar\partial_t+\frac{\hbar^2}{2m}\Delta-V,\qquad
H=\partial_t\phi+\frac{|\nabla\phi|^2}{2m}+V,\qquad
C=\partial_t(a^2)+\nabla\!\cdot\!\left(a^2\frac{\nabla\phi}{m}\right).
$$

$H=0$ is Hamilton–Jacobi evolution. $C=0$ transports an ensemble with velocity $\nabla\phi/m$. The letter $H$ here denotes the scalar *residual* of the phase equation. The Schrödinger Hamiltonian acting on a state will be written $\widehat H$.

**Proposition 2.1 (branch criterion).** If $H=C=0$, then
$\mathcal S\psi/\psi=(\hbar^2/2m)\Delta a/a$. In particular the branch solves the local Schrödinger equation precisely where $\Delta a=0$.

**Proof.** The product rule gives
$$
\begin{aligned}
u^{-1}\Delta(au)
 &= \Delta a+\frac{i}{\hbar}(2\nabla a\cdot\nabla\phi+a\Delta\phi)
                   -\frac{a}{\hbar^2}|\nabla\phi|^2,\\
i\hbar u^{-1}\partial_t(au)&=i\hbar\partial_ta-a\partial_t\phi .
\end{aligned}
$$
Collecting the real and imaginary parts yields
$$
a\,\mathcal S\psi
  =u\left(\frac{i\hbar}{2}C-a^2H+\frac{\hbar^2}{2m}a\Delta a\right).
\tag{1}
$$
Division by the nonzero wave proves the assertion. A time history on one trajectory supplies its material derivative. Determining the spatial second derivative in (1) requires information from neighbouring trajectories.

**Corollary 2.2 (whole-space states).** If at a time slice $a\in L^2(\mathbb R^d)$ and $\Delta a=0$ distributionally on all of $\mathbb R^d$, $d\ge1$, then $a=0$ almost everywhere. Indeed $|\xi|^2\widehat a=0$ distributionally, so the $L^2$ Fourier transform vanishes off the origin. A singleton has Lebesgue measure zero. Plancherel proves the claim. Thus a globally regular single branch satisfying Proposition 2.1 everywhere cannot represent a normalized state on the whole space.

For a concrete preparation, set $\phi=V=0$ and take the normalized initial density
$\rho(x)=e^{-x^2/(2\sigma^2)}/(\sqrt{2\pi}\sigma)$ on the line. Every classical trajectory stays at its initial position, so the pushforward in the article’s eq. (2.6) is exactly $\rho$. Both classical equations hold. Direct differentiation gives
$$
\frac{\mathcal S\psi}{\psi}
 =\frac{\hbar^2(x^2-2\sigma^2)}{8m\sigma^4}.
\tag{2}
$$
At the origin the ratio is $-\hbar^2/(4m\sigma^2)$. This refutes the broad normalized-density interpretation of the printed lemma. A position delta source is a different preparation, which we analyze next.

## 3. A classification for direct point-source branches

Let $I\subset\mathbb R$ be a connected open interval and $V\in C^4(I)$. Until a trajectory leaves $I$, let $X(t,y,p)$ solve
$$
m\ddot X=-V'(X),\qquad X(0,y,p)=y,\qquad \dot X(0,y,p)=p/m .
\tag{3}
$$
A *direct branch* is the local inverse $p=p(t,x,y)$ of $x=X(t,y,p)$ reached continuously from short positive time. Work where $J=\partial_pX>0$, so varying initial momentum changes the endpoint to first order. Fixed finite $p$ and sufficiently small $t>0$ give $J=t/m+O(t^3)>0$.

On this branch use the classical action $\phi=\int_0^t(m\dot X^2/2-V(X))\,ds$ with fixed source and final endpoint. Endpoint variation gives $\phi_x=m\dot X$ and $\phi_t=-[(m\dot X)^2/(2m)+V(x)]$, hence $H=0$. If the initial momentum density is $b_y(p)^2\,dp$, conservation of mass gives
$$
a(t,X(t,y,p),y)=b_y(p)J^{-1/2},\qquad a^2\,dx=b_y(p)^2\,dp.
\tag{4}
$$
The density thus satisfies $C=0$. A *flat weight* means that $b_y$ is positive and constant in $p$ on the patch. Its value may depend on $y$. A constant complex normalization of the branch has no effect on the residual ratio. The source measure and normalization required of a full kernel enter separately in §6.

**Theorem 3.1 (one-dimensional classification).** On the terms of (3)–(4), the following statements are equivalent.

1. For every $y\in I$ there is $\epsilon_y>0$ such that the flat-weight branch has $\mathcal S\psi=0$ at $x=X(t,y,0)$ for each $0<t<\epsilon_y$.
2. $V(x)=v_0+v_1x+v_2x^2/2$ on $I$ for real constants $v_0,v_1,v_2$.
3. Every flat-weight direct branch in $I$ solves the local Schrödinger equation wherever its trajectory remains in $I$ and $J>0$.

The first test uses one launch momentum per source. The spatial derivatives at its endpoint are taken within the branch. The interval of tested times may shrink as the source approaches the boundary.

### 3.1 Curvature from neighbouring trajectories

Write $W=X_{pp}$ and $Z=X_{ppp}$. Since $\partial_x=J^{-1}\partial_p$, differentiating (4) twice gives
$$
\frac{a_{xx}}a
 =\frac{b_y''}{b_yJ^2}-\frac{2b_y' W}{b_y J^3}
  -\frac{Z}{2J^3}+\frac{5W^2}{4J^4}.
\tag{5}
$$
For flat weight only the last two terms survive. They can cancel at a point even when the ray family has a nonconstant Jacobian. Equivalently, zero curvature on a momentum patch says $(J^{-3/2})_{pp}=0$, allowing an affine function of $p$.

Differentiating (3) in its initial momentum gives the variational equations, with $V$ and its derivatives evaluated at $X$,
$$
\begin{aligned}
m\ddot J &=-V''J,\\
m\ddot W &=-V''W-V'''J^2,\\
m\ddot Z &=-V''Z-3V'''JW-V^{(4)}J^3 .
\end{aligned}
\tag{6}
$$
All three initial values are zero. Their initial velocities are $1/m,0,0$, respectively. The $C^4$ condition makes the force $C^3$, which suffices for these three derivatives of the local flow.

### 3.2 Two short-time coefficients

At $p=0$ and a fixed $y$, integrating (6) twice gives
$$
J=\frac{t}{m}+O(t^3),\quad
W=-\frac{V'''(y)t^4}{12m^3}+o(t^4),\quad
Z=-\frac{V^{(4)}(y)t^5}{20m^4}+o(t^5).
\tag{7}
$$
For detail, the local coefficients in (6) are bounded and $X\to y$. With zero initial data the solution of $Y''=f$ is $\int_0^t(t-s)f(s)\,ds$. A bounded coefficient multiplying $Y$ on the right contributes at most $K t^2\sup_{0\le s\le t}|Y(s)|/2$ to this integral. For small $t$ that term can be absorbed into the left side of the supremum estimate. Applying this observation successively gives $W=O(t^4)$ and $Z=O(t^5)$. The term $JW$ is then $O(t^5)$ in the last equation, while $J^3=t^3/m^3+O(t^5)$. The identity $\int_0^t(t-s)s^k\,ds=t^{k+2}/[(k+1)(k+2)]$ yields the coefficients. Equation (5) now gives
$$
\frac{a_{xx}}{a}(t,X(t,y,0),y)
 =\frac{V^{(4)}(y)}{40m}t^2+o(t^2).
\tag{8}
$$

If item 1 holds, (1) and (8) force $V^{(4)}(y)=0$ for every $y$. Connectedness makes $V$ a polynomial of degree at most three on $I$. Put $B=V'''$, now constant. The cubic case needs another calculation, since (8) vanishes for every cubic. In (6) the first surviving forcing for $Z$ is $-3BJW/m$. Using the leading terms of $J,W$ gives
$$
Z=\frac{B^2t^7}{168m^5}+o(t^7).
$$
Indeed $\ddot Z=B^2t^5/(4m^5)+o(t^5)$ after the integral equation first bounds $Z=O(t^7)$. Substitution into (5) gives
$$
\frac{a_{xx}}a
 =\left(\frac{5}{576}-\frac{1}{336}\right)\frac{B^2}{m^2}t^4+o(t^4)
 =\frac{23B^2}{4032m^2}t^4+o(t^4).
\tag{9}
$$
Item 1 therefore forces $B=0$, proving item 2. If item 2 holds, (3) is an affine linear equation. Its solution is affine in $p$, so $W=Z=0$ wherever the flow is defined. Equations (5) and (1) prove item 3. Short-time existence and $J>0$ give item 1 from item 3. This completes the proof.

For the pure cubic $V(x)=Bx^3/6$ launched at $y=p=0$, $X=0$ is an equilibrium. In (6) $V''(0)=0$ on the entire ray. The three leading expressions for $J,W,Z$ used to obtain (9) are then exact. For example $V=x^3$ and $m=\hbar=1$ give $\mathcal S\psi/\psi=23t^4/224$ there. This case shows why checking only the first coefficient would give the wrong classification. Appendix A obtains (8) and (9) for polynomial tests from the endpoint action by a second route.

The quantifier over sources is also necessary. For $V(x)=\lambda x^6$ with $\lambda>0$, the derivatives of orders two through four vanish on the equilibrium ray released from $y=0$. There (6) gives $J=t/m$ and $W=Z=0$, so the local residual at its endpoint is zero for every $t>0$. At any source $y\ne0$, (8) instead gives $a_{xx}/a=9\lambda y^2t^2/m+o(t^2)$. A test confined to that one equilibrium would accept a nonquadratic potential.

### 3.3 The two coefficients in several dimensions

The classification above is one-dimensional, and its proof does not transfer unchanged. Let now $U\subset\mathbb R^d$ be a connected open set, $d\ge1$, $V\in C^5(U)$ stationary, and $X(t,y,p)$ the flow of $m\ddot X=-\nabla V(X)$ with $X(0,y,p)=y$, $\dot X(0,y,p)=p/m$. On a regular direct branch put $J=D_pX$ and $a=(\det J)^{-1/2}$, and define, with the Laplacian taken in the endpoint coordinates before evaluation on the central ray,

$$
\Omega_V(t,y)=\left.\frac{\Delta_x a}{a}\right|_{x=X(t,y,0)} .
$$

Two independent computations — the short-time Hamilton–Jacobi endpoint-action expansion through the Van Vleck determinant, and the variational equations of the flow, whose curvature identity in dimension $d$ splits the single term $5W^2/(4J^4)$ of (5) into three distinct tensor contractions — give the same first two coefficients. The evidence for this formula is scoped precisely in CAW-17: the exact checker evaluates the two routes' *supplied* contraction expressions and verifies their rational arithmetic and mutual agreement; it does not independently establish that either expression contains every term of the analytic expansion. Completeness of the tensor-contraction basis is an explicit derivation obligation and the remainder estimates are part of the written proof; the general formula is not Lean-proved. With $I_{15}=\nabla V\cdot\nabla(\Delta^2V)$, $I_{24b}=\langle D^2V,D^2(\Delta V)\rangle$, $I_{33a}=|D^3V|^2$ and $I_{33b}=|\nabla\Delta V|^2$,

$$
\Omega_V(t,y)=\mathcal O_2(y)\,t^2+\mathcal O_4(y)\,t^4+o(t^4),\qquad
\mathcal O_2(y)=\frac{\Delta^2V(y)}{40m},
$$

$$
\mathcal O_4(y)=\frac{1}{m^2}\Big(-\tfrac{1}{168} I_{15}+\tfrac{1}{168} I_{24b}+\tfrac{1}{672} I_{33a}+\tfrac{17}{4032} I_{33b}\Big),
$$

the contraction $(\Delta V)(\Delta^2V)$ having coefficient exactly $0$. (The $C^5$ hypothesis is what the unrestricted formula needs: $I_{15}$ differentiates $V$ five times. $C^4$ suffices for $\mathcal O_2$ alone, and for the reduced formula below once $\Delta^2V\equiv0$ is imposed.) At $d=1$ the last two coefficients sum to $1/672+17/4032=23/4032$, recovering (9). One term deserves a warning: evaluating $\Delta_xa/a$ at the fixed endpoint $x=y$ instead of the moving ray $x=X(t,y,0)$ changes the $I_{15}$ coefficient from $-1/168$ to $+1/420$; the central-ray shift $-1/120$ is load-bearing whenever $\Delta^2V$ does not vanish identically.

Imposing $\mathcal O_2\equiv0$ on $U$ forces $\Delta^2V\equiv0$, hence $V$ real-analytic by elliptic regularity. (Analyticity of the potential is the only conclusion drawn from regularity here; analyticity of the transported obstruction observable at the short-time origin, and exact vanishing from all-order coefficient vanishing, are separate steps with their own obligations — see the EIMC stage-1 fence in `experiments/multidim_obstruction_methods/`.) The second obstruction reduces to

$$
4032\,m^2\,\mathcal O_4=24\,I_{24b}+6\,I_{33a}+17\,I_{33b}.
$$

Unlike its one-dimensional shadow, this expression is **indefinite**: the $I_{24b}$ term is not killed by $\Delta^2V=0$ and can dominate the two nonnegative terms. For example $V=x^4-y^4-\frac{35}{4}(x^2-y^2)$ is biharmonic and has $\mathcal O_4=\frac{5}{m^2}(x^2+y^2-1)$, negative inside the unit disc, zero on its boundary circle and positive outside. That zero set is a circle, not an open set: membership in a kernel below always means the obstruction vanishes *identically as a function on the open domain*, $\mathcal O_{2j}[V]\equiv0$ on $U$ — never vanishing at a source point, on a symmetry ray, or on a lower-dimensional zero set such as this circle. The successive kernels are $K_n^{(d)}(U)=\{V:\mathcal O_{2j}[V]\equiv0\text{ on }U\text{ for all }j\le n\}$. Closure is measured by the candidate invariant $\nu(d,U,\mathcal V;\mathcal O)=\inf\{n\ge1:\mathcal V\cap K_n^{(d)}(U)=\mathcal V\cap\mathcal Q_d(U)\}$, taken relative to the dimension, the domain, the admissible class $\mathcal V$ (with its common regularity requirements) and the obstruction family $\mathcal O$; minimal closure depth is distinguished from a merely sufficient one. The kernels close on the quadratics $\mathcal Q_d$ at depths that depend on all four arguments:

| Class | Closure | Status |
| --- | --- | --- |
| $d=1$, local $C^4$ | $K_2=\mathcal Q_1$ (Theorem 3.1); minimal depth $\nu=2$ | Proved |
| $d=1$, harmonic $V$ | $V''=0$ already forces $V$ affine, so $\nu(1,U,\text{harmonic};\mathcal O)=1$ | Proved |
| $d\ge2$, harmonic $V$ | $K_2=\mathcal Q_d$, since $\mathcal O_4=|D^3V|^2/(672m^2)$; minimal depth $\nu=2$ | Proved |
| Any $d$, polynomial $V$ on $\mathbb R^d$ | $K_2=\mathcal Q_d$ | Proved |
| $d=2$, global $C^4(\mathbb R^2)$ | $K_2=\mathcal Q_2$ | Proved, via the local classification (CAW-22A) |
| $d=2$, local $C^4(U)$, $U\subsetneq\mathbb R^2$ | $K_2\supsetneq\mathcal Q_2$; $K_3=\mathcal Q_2$ reported | Refuted at depth 2; depth 3 reported |
| $d\ge3$, local $C^4(U)$ | Closure depth unknown | Open |

The polynomial case is proved by integration rather than pointwise sign: for a homogeneous biharmonic $P$ of degree $N\ge3$ with $Q=\Delta P$, the divergence identity $P_{ij}Q_{ij}=\partial_j(P_{ij}Q_i)-|\nabla Q|^2$ and Euler's homogeneity identity give $\int_{B_1}P_{ij}Q_{ij}=\frac{(N-3)(N-2)(2N+d-4)}{2}\int_{B_1}Q^2\ge0$, and integrating the reduced obstruction over the unit ball leaves $6\int_{B_1}|D^3P|^2+(N-2)(2N+d-4)(12N-19)\int_{B_1}Q^2$, both terms nonnegative and the second strictly positive unless $Q=0$; induction on the degree closes the argument. The hypotheses are load-bearing — homogeneity, biharmonicity, and the boundary identities on the ball: this is a restricted-class certificate (pointwise indefinite obstruction, positive integrated certificate on the class), not a generic assertion that integrating an indefinite obstruction produces positivity.

The polynomial case has a second, integration-free proof. On $\Delta^2V=0$ write $R=4032\,m^2\mathcal O_4=24T_2+6U_3+17W_1$ with the full tensor contractions $T_r=\langle D^rV,D^r\Delta V\rangle$, $U_r=|D^rV|^2$, $W_r=|D^r\Delta V|^2$. The product rule gives $\Delta T_r=W_r+2T_{r+1}$, $\Delta U_r=2T_r+2U_{r+1}$, $\Delta W_r=2W_{r+1}$, and induction on $k$ gives the closed form
$$
\frac{\Delta^kR}{2^k}=(24+6k)\,T_{k+2}+6\,U_{k+3}+\Big(17+12k+3\tbinom{k}{2}\Big)W_{k+1}\qquad(k\ge0).
$$
At $k=N-3$ the $T$-term vanishes identically ($D^{N-1}\Delta V=0$ when $\deg V=N$), leaving $6|D^NV|^2+c\,|D^{N-2}\Delta V|^2$ with $c=17+12(N-3)+3\binom{N-3}{2}>0$; since $R\equiv0$ the left side is zero, the sum of two nonnegative terms forces $D^NV=0$, and descent on $N$ closes the polynomial case. The same closed form yields more: if only $\Delta V$ is assumed polynomial, of degree $M$, then for $k+1>M$ the $T$- and $W$-terms vanish identically, so $U_{k+3}\equiv0$ at every degree $\ge M+3$; a potential with polynomial Laplacian, $\Delta^2V\equiv0$ and $\mathcal O_4\equiv0$ is then quadratic by the descent (CAW-23). The recurrence is verified symbolically in dimensions $1$--$4$ on random biharmonic polynomials of degree $\le6$ (checker group 10), and the whole argument is mechanized in Lean as described below.

The two-coefficient failure in the local two-dimensional case is explicit. On $\mathbb R^2\setminus\{0\}$,

$$
V_{G1}(x,y)=\frac{(6-\sqrt6)\,x^4-36x^2y^2+(6+\sqrt6)\,y^4}{(x^2+y^2)^3}
$$

is smooth, biharmonic and not quadratic, yet $\mathcal O_2\equiv\mathcal O_4\equiv0$ identically: the three contractions cancel pointwise. Cylindrically extended, it refutes two-coefficient local rigidity in every $d\ge2$. It eliminates only the first two obstructions: eliminating them neither proves nor excludes exactness — whether $V_{G1}$ is an exact classical-action-wave solution has **not been established**, and no higher-order vanishing is claimed for it. A two-dimensional classification — via the Goursat representation $V=\operatorname{Re}(\bar z f(z)+g(z))$, in which $504\,m^2\mathcal O_4=\mathbf u^\dagger M_5\mathbf u$ for an explicit jet vector $\mathbf u$ and a Hermitian form $M_5$ of signature $(3,2)$, so holomorphic polarization — valid here because the jet vector is holomorphic, and *not* for arbitrary algebraic or real-analytic maps (methods antibody A6) — bounds the span of $\mathbf u$ by a totally isotropic subspace of dimension at most $2$ — leaves exactly two non-quadratic families at depth $2$: Family A, $V=\operatorname{Re}(C\bar w w^{s})+P_2$ with $3|s|^2+12\operatorname{Re}(s)+7=0$, and Family B, $V=\operatorname{Re}(A\bar w w^{-3}+Bw^{-2})+P_2$ with $|B|^2=|A|^2/6$. The classification now has two independent derivations: the supplied one (Research Walk 001) and a second reconstruction (PR #2022 review) which re-derives the isotropy reduction from the $M_5$ form and arrives at the same two families, with all parameter identifications between the two derivations verified algebraically (checker group 11). The counterexample $V_{G1}$ is a member of Family B: in $(z,\bar z)$ coordinates its numerator is exactly $3z^4+3\bar z^4-\frac{\sqrt6}{2}(z^3\bar z+z\bar z^3)$, i.e. $A=6$, $B=-\sqrt6$, and $|B|^2=6=|A|^2/6$. The $M_5$ congruence and the Goursat identity have been checked by exact computation (the latter at one fixed rational evaluation point, $(3/2,-5/3)$, for a random rational biharmonic polynomial — an exact check at that point, not a proof of the identity). A sixth-order computation is reported to eliminate both families, giving $K_3=\mathcal Q_2$ locally; the sixth-order elimination has **not** been verified by either derivation and is registered as reported, not proved, in the claim ledger (CAW-22B). General local rigidity for $d\ge3$ is open (CAW-22C).

The global $C^4(\mathbb R^2)$ row of the table follows from the local classification. Near any point of $\mathbb R^2$, an entire biharmonic $V$ with $\mathcal O_4\equiv0$ has one of the local forms above (in the coordinate $w$ centred at that point) or is quadratic there. In Family A, $3|s|^2+12\operatorname{Re}(s)+7=0$ gives $(\operatorname{Re}(s)+2)^2+(\operatorname{Im}(s))^2=5/3$, so $\operatorname{Re}(s)\in[-2-\sqrt{5/3},\,-2+\sqrt{5/3}]\subset(-3.3,-0.7)$: $s$ is not a nonnegative integer, and $\bar w w^{s}$ is singular or branched at $w=0$ unless $C=0$. In Family B the powers $w^{-3}$ and $w^{-2}$ are singular at $w=0$ unless $A=B=0$. An entire $V$ is smooth at the centre, so at every point the non-quadratic alternative is excluded; hence $D^3V\equiv0$ on $\mathbb R^2$ and $V$ is a quadratic polynomial. This argument is only as strong as the classification it rests on (CAW-22A).

The finite polynomial core of this subsection is mechanized. `lean4/MultidimObstruction.lean` (Lean 4.35.0, core only, axioms within $\{propext, Classical.choice, Quot.sound\}$) represents a bivariate polynomial as a monomial list, differentiates it formally, and proves over $\mathbb Q$ at every source: biharmonicity of the test potentials A–F and of the family G2; the values $\mathcal O_4=23/(56m^2)$ (B), $5/(144m^2)$ (C), $3/(14m^2)$ (D), $24(x^2+y^2)/(7m^2)$ (E), $5(x^2+y^2)/m^2$ (F); the harmonic reduction $\mathcal O_4$ numerator $=6|D^3V|^2$ on D and E; the G2 formula $(35(x^2+y^2)-4a)/(7m^2)$ with its negative, zero and positive witnesses at $a=35/4$; and the coefficient identities $1/672+17/4032=23/4032$ and $1/420-1/120=-1/168$. The script `code/verify_multidim_obstruction.py` reproduces the coefficient derivations, the G1 and G2 identities, the harmonic reduction, the $M_5$ checks, the ball-integration identity, the Laplacian recurrence of the second proof (dimensions $1$--$4$), and the two-family cross-validation with $V_{G1}\in$ Family B, in exact rational arithmetic (eleven check groups; validation cannot be disabled by optimized Python). A second Lean file, `lean4/MultidimRigidity.lean` (same toolchain and axiom envelope), mechanizes the second proof: bivariate polynomials are generalized to derivative words over the two formal derivatives, the coefficient-level product rule $\Phi(\mathrm{Conv}(A,B))=\mathrm{Conv}(\Phi A,B)+\mathrm{Conv}(A,\Phi B)+2\,\mathrm{Conv}(\partial_xA,\partial_xB)+2\,\mathrm{Conv}(\partial_yA,\partial_yB)$ is proved, and with it the recurrence step and the three rigidity statements — polynomial, harmonic, and polynomial-Laplacian — as theorems about monomial lists whose hypotheses are the coefficientwise vanishing of the formal $\Delta^2$ and of the formal obstruction combination $24T_2+6U_3+17W_1$. The step from the analytic hypotheses used above (a polynomial potential whose two obstructions vanish on a nonempty open set) to those formal coefficient hypotheses is the polynomial identity theorem; it is a standard written step and is **not** mechanized. Neither artifact formalizes the analytic derivation of the coefficients from the flow, the classification, or the sixth-order obstruction. This material originates in Research Walk 001 (Gemini, 2027-01-01), audited and partially mechanized here; the reusable methods and failure modes are collected in `experiments/multidim_obstruction_methods/`.


## 4. A point source in a quartic potential

**Proposition 4.1 (an exact central-ray defect).** Take $V(x)=\lambda x^4$, $\lambda>0$, and launch at $y=0$. On the regular central ray $p=0$, for flat weight,
$$
\frac{\mathcal S\psi(t,0,0)}{\psi(t,0,0)}
   =\frac{3\lambda\hbar^2}{10m^2}t^2 .
\tag{10}
$$
For a time-independent $C^2$ weight with $b_0(0)>0$, no choice of $b_0$ removes the residual on any open interval of positive times.

**Proof.** The central ray stays at $X=0$, where $V''=V'''=0$ and $V^{(4)}=24\lambda$. Equations (6) integrate exactly to $J=t/m$, $W=0$ and $Z=-6\lambda t^5/(5m^4)$. In particular the Jacobian is positive for every $t>0$ on this ray. The local inverse around it exists at each fixed finite time. For arbitrary weight, (5) becomes
$$
\frac{a_{xx}}a(t,0,0)=\frac{m^2}{t^2}\frac{b_0''(0)}{b_0(0)}
                      +\frac{3\lambda t^2}{5m}.
\tag{11}
$$
The flat case gives (10). To have equality to zero on an interval would require one fixed number $b_0''(0)/b_0(0)$ to equal $-3\lambda t^4/(5m^3)$ at each time. Cancellation at one chosen time is possible. With $m=\lambda=1$ take $b_0(p)=1-3p^2/10$ near zero. The curvature is zero at $t=1$ and $9/4$ at $t=2$.

A smooth weight constant near zero can be cut off away from the central ray and normalized in $L^2(dp)$. Its transported *position density* tends weakly to $\delta_0$ as $t\downarrow0$, since $X(t,0,p)\to0$ on its compact momentum support. This is a genuine classical point-source preparation. The delta initial value of a *wave kernel* is an operator identity with a prescribed source measure. Proposition 4.1 makes no choice about other rays reaching the endpoint, or their relative phases.

## 5. From a branch to an evolution operator

For finitely many branches in the same potential, $\mathcal S(\sum_j\psi_j)=\sum_j\mathcal S\psi_j$. Exactness of every summand is sufficient. The necessary and sufficient condition is that the residuals sum to zero. For example, on the line take zero phases and potential and let $a_1=2+\cos x$, $a_2=2-\cos x$. The densities are positive and stationary. The individual residuals are nonzero functions with opposite signs, and their sum is zero. The resulting constant wave is a local solution. This example and Theorem 3.1 can both hold because they quantify over different objects. [Finite-sum derivation DER-15101](../../../../dag/derivations/integration/tfqm/classical_action_wave.md)

For an integral over branches, a construction must specify its weights and a convergence argument that places the integral in the domain of the differential operator, or gives a distributional equation. A propagator must also act on stated initial data, recover those data at zero time and compose. A useful quantitative consequence becomes available once these operator terms have been supplied.

**Proposition 5.1 (residual bound for a prepared state).** Let $\widehat H$ be self-adjoint on a Hilbert space and $U(t)=e^{-it\widehat H/\hbar}$. For $t\ge0$ let $w$ be continuously differentiable in the Hilbert norm, take values in $D(\widehat H)$, and have continuous $\widehat H w$. Put $r=i\hbar w'-\widehat H w$. For any initial state $f$,
$$
\|w(t)-U(t)f\|\le\|w(0)-f\|
                 +\frac1{\hbar}\int_0^t\|r(s)\|\,ds .
\tag{12}
$$
**Proof.** Differentiating $U(-s)w(s)$ gives $U(-s)r(s)/(i\hbar)$. Integrate from zero to $t$, multiply by $U(t)$, and use its norm preservation and the triangle inequality. This standard variation-of-constants estimate gives an upper bound for a specified state. A pointwise branch residual alone gives no lower bound for the error of a sum in this norm.

### 5.1 A Gaussian benchmark with a sharp initial rate

Apply (12) to the stationary classical prediction $w(t)=f=\sqrt{\rho}$ from §2 and the free Hamiltonian on $L^2(\mathbb R)$ with domain $H^2(\mathbb R)$. The Gaussian lies in that domain. Its second and fourth position moments are $\sigma^2$ and $3\sigma^4$. Equation (2) gives
$$
\|f''\|_2^2=\frac{3}{16\sigma^4},\qquad
\|U(t)f-f\|_2\le\frac{\sqrt3\,\hbar |t|}{8m\sigma^2}.
\tag{13}
$$
The derivative of $U(t)f$ at zero is $-i\widehat H f/\hbar$, so the ratio of the distance to $|t|$ tends to the coefficient on the right. The bound is sharp to first order for this preparation.

The full time dependence can also be calculated. Put $\theta=\hbar t/(4m\sigma^2)$. In the Fourier representation $|\widehat f(k)|^2$ is proportional to $e^{-2\sigma^2k^2}$, so a normalized Gaussian integral gives
$$
\langle f,U(t)f\rangle=(1+i\theta)^{-1/2},\qquad
\|U(t)f-f\|_2^2=2-2\operatorname{Re}(1+i\theta)^{-1/2}.
\tag{14}
$$
The root is continuous from $1$ at zero. Fourier inversion gives a position Gaussian of variance $\sigma^2(1+4\theta^2)$. Variance is accessible from position counts, while (14) retains the phase of the wave. Both evolutions begin with the same prescribed amplitude and zero initial phase. The classical ensemble assigns zero momentum at every position. The Fourier transform of that amplitude has a nonzero momentum spread.

If the comparison identifies states that differ by a constant phase, minimize over that phase. For two normalized states the squared distance is minimized when the overlap becomes real and nonnegative. Equation (14) therefore gives
$$
d_{\rm ray}^2(t)=\min_{\alpha\in\mathbb R}\|U(t)f-e^{i\alpha}f\|_2^2
=2-2|\langle f,U(t)f\rangle|=2-2(1+\theta^2)^{-1/4}.
\tag{14a}
$$
At small positive $\theta$, the phase-minimized distance has slope $1/\sqrt2$, while the fixed-phase distance in (14) has slope $\sqrt3/2$. Multiplying a wave by a constant phase leaves its position density unchanged.

**A. Classical transport, $p = 0$** — Dimensionless position density $\sigma|\psi|^2$ on $x/\sigma \in [-6, 6]$:

| Position $x/\sigma$ | Classical density ($\frac{1}{\sqrt{2\pi}}e^{-x^2/(2\sigma^2)}$) | Free Schrödinger, $\theta = 1$ ($\frac{1}{\sqrt{10\pi}}e^{-x^2/(10\sigma^2)}$) |
| ---: | ---: | ---: |
| $-6$ | $0.0000$ | $0.0049$ |
| $-4$ | $0.0001$ | $0.0360$ |
| $-2$ | $0.0540$ | $0.1196$ |
| $-1$ | $0.2420$ | $0.1614$ |
| $0$ | $0.3989$ | $0.1784$ |
| $+1$ | $0.2420$ | $0.1614$ |
| $+2$ | $0.0540$ | $0.1196$ |
| $+4$ | $0.0001$ | $0.0360$ |
| $+6$ | $0.0000$ | $0.0049$ |

**B. Fixed-phase wave error** — $L^2$ distance on $\theta = \hbar t / (4m\sigma^2) \in [0, 2]$:

| Time $\theta$ | Residual bound ($\frac{\sqrt{3}}{2}\theta$) | Fixed-phase distance ($\sqrt{2 - 2\operatorname{Re}(1 + i\theta)^{-1/2}}$) |
| ---: | ---: | ---: |
| $0.00$ | $0.0000$ | $0.0000$ |
| $0.20$ | $0.1732$ | $0.1707$ |
| $0.40$ | $0.3464$ | $0.3281$ |
| $0.60$ | $0.5196$ | $0.4639$ |
| $0.80$ | $0.6928$ | $0.5764$ |
| $1.00$ | $0.8660$ | $0.6680$ |
| $1.20$ | $1.0392$ | $0.7422$ |
| $1.40$ | $1.2124$ | $0.8026$ |
| $1.60$ | $1.3856$ | $0.8524$ |
| $1.80$ | $1.5588$ | $0.8937$ |
| $2.00$ | $1.7321$ | $0.9286$ |

*Figure 1.* Panel A starts both predictions with the same Gaussian density and assigns $p=0$ to every classical trajectory. At $\theta=1$ the classical and quantum widths are $\sigma$ and $\sqrt5\,\sigma$. Panel B fixes the phase by the common initial wave and the stated Hamiltonian. It plots (14) and its upper bound (13), which have the same initial slope. Equation (14a) gives the distance when a relative global phase is free. [Figure source](code/plot_gaussian.py)

## 6. The box as a propagator

The free particle between Dirichlet walls supplies a positive example in which a branch prescription, its boundary rule and its source normalization can all be tested. Example 3.7 of the source article uses four path phases. Set $X=n\pi x/L$, $Y=n\pi y/L$ for source $y$, arrival $x$ and positive integer $n$. With equal weights the four terms give
$$
2\cos(X-Y)+2\cos(X+Y)=4\cos X\cos Y .
$$
For generic $y$ this is nonzero at $x=0$. Subtracting the reflected pair gives $2\cos(X-Y)-2\cos(X+Y)=4\sin X\sin Y$, which vanishes at both walls. [Published Example 3.7, pp. 10–11](https://doi.org/10.1098/rspa.2025.0413)

The coefficient has a separate test. Put $s_n(x)=\sin(n\pi x/L)$. At time zero a kernel $c\sum_n s_n(x)s_n(y)$ applied to $s_j(y)\,dy$ gives $(cL/2)s_j(x)$ by orthogonality. The identity on $L^2((0,L),dy)$ requires $c=2/L$. The printed $\sqrt{2/L}$ normalizes one sine. The projector contains one normalized sine at each endpoint. At $L=8$, inserting the printed coefficient once doubles every initial sine mode.

**Proposition 6.1 (Dirichlet propagation).** With Lebesgue source measure, odd reflected images and coefficient $2/L$ in the sine representation, the regularized box kernel converges strongly to the unitary evolution generated by $-(\hbar^2/2m)\partial_x^2$ on $H^2(0,L)\cap H^1_0(0,L)$.

**Proof.** Write $\alpha=\hbar/(2m)$, $z=\epsilon+i\alpha t$ with $\epsilon>0$, and $g_z(u)=(4\pi z)^{-1/2}\exp[-u^2/(4z)]$, taking the root positive at real $z>0$. On the line its Fourier multiplier is $e^{-z\xi^2}$. Plancherel and dominated convergence as $\epsilon\downarrow0$ give the free unitary group with multiplier $e^{-i\alpha t\xi^2}$, strongly continuous on $L^2(\mathbb R)$ with Schrödinger generator on $H^2(\mathbb R)$.

On the interval extend data oddly across zero and periodically with period $2L$. Folding the convolution back into $(0,L)$ and expanding the periodized Gaussian gives
$$
\begin{aligned}
K_z(x,y)
 &=\sum_{\ell\in\mathbb Z}\!\left[g_z(x-y+2\ell L)-g_z(x+y+2\ell L)\right]\\
 &=\frac2L\sum_{n\ge1}e^{-z(n\pi/L)^2}s_n(x)s_n(y).
\end{aligned}
\tag{15}
$$
For $\epsilon>0$ the Gaussian tails and the damped sine coefficients give absolute convergence. In the sine basis the limit multiplies each coefficient by $e^{-iE_nt/\hbar}$, $E_n=\hbar^2(n\pi/L)^2/(2m)$. Completeness, Parseval and dominated convergence on the squared coefficients give the strong limit for every input. The factors have unit modulus, equal one at zero and multiply under addition of times. Differentiating the expansion on the stated domain gives the strong solution. Conversely each coefficient of a strong solution solves the same scalar initial-value problem, giving uniqueness. The initial kernel is $\delta(x-y)$ as a distribution. Real-time pointwise convergence of the undamped image series is unnecessary for this argument. [Image construction and its propagator checks](https://arxiv.org/abs/1302.1906)

## 7. A common energy at the potential step

Let $V=0$ for $x<0$ and $V=V_\infty>0$ for $x>0$, with equal mass across the interface. In the above-barrier regime set
$$
E=\frac{p_0^2}{2m}=\frac{p_T^2}{2m}+V_\infty,\qquad
q=p_T/p_0\in(0,1).
$$
Example 3.8 prints the right-hand action $p_Tx-p_T^2t/(2m)$. For a constant transmitted amplitude, substitution on the right gives $H=V_\infty$ and $\mathcal S\psi_T=-V_\infty\psi_T$. Thus the bulk equation itself detects the missing $-V_\infty t$. For $m=1,p_0=5,p_T=3$, the two printed temporal energies are $25/2$ and $9/2$. Waves with these frequencies cannot have a common nonzero interface value for all times. The transmitted action $p_Tx-Et$ supplies the correct total energy. [Published Example 3.8, pp. 11–12](https://doi.org/10.1098/rspa.2025.0413)

There is an independent obstruction in the printed density equations. Dividing by the corresponding incident velocity factors gives
$$
\rho_0=\rho_T+q\rho_R,\qquad
\rho_0=\rho_T+\rho_R,\qquad
\rho_0+\rho_R=(1+q^2)\rho_T .
\tag{16}
$$
The first two equations force $\rho_R=0$. The third then gives $q^2\rho_T=0$, so all three densities vanish.

For a bounded step without a point interaction the full-line operator has domain $H^2(\mathbb R)$. Its stationary scattering modes obey continuity of the wave and its derivative at the interface. Equivalently, jumps in these traces would produce delta derivatives or delta terms in the differential equation. Factor out $e^{-iEt/\hbar}$. Unit left incidence gives the spatial modes $e^{ip_0x/\hbar}+r e^{-ip_0x/\hbar}$ and $\tau e^{ip_Tx/\hbar}$. Matching gives
$$
1+r=\tau,\qquad 1-r=q\tau,\qquad
r=\frac{1-q}{1+q},\qquad \tau=\frac{2}{1+q}.
\tag{17}
$$
Substitution of (17) into the current $j=(\hbar/m)\operatorname{Im}(\overline\psi\,\partial_x\psi)$ gives the independent check $|r|^2+q|\tau|^2=1$. For the momenta above, $r=1/4$ and $\tau=5/4$. The factor $q$ explains how a transmitted amplitude greater than one can conserve current. These statements use $0<q<1$ and an outgoing propagating wave on the right.

## 8. What restores exactness for a general positive density?

Equation (1) gives a conditional positive reconstruction. Define $Q=-\hbar^2\Delta a/(2ma)$. If $C=0$ and $H+Q=0$, then $\mathcal S\psi=0$. Conversely a smooth nonzero exact wave with a local real phase satisfies these two real equations. Patches containing nodes or nontrivial phase circulation require additional global terms.

A variational formulation specifies exactly what is added to the classical equations. For smooth positive $\rho$ and compactly supported variations, take
$$
\mathcal A[\rho,\phi]=\int\!\left[
 \rho\!\left(\phi_t+\frac{|\nabla\phi|^2}{2m}+V\right)
 +\frac{\hbar^2}{8m}\frac{|\nabla\rho|^2}{\rho}\right]dx\,dt .
\tag{18}
$$
Varying $\phi$ gives $-C$ after integration by parts. With $a=\sqrt\rho$, the last term is $\hbar^2|\nabla a|^2/(2m)$. Another integration by parts, followed by $\delta a=\delta\rho/(2a)$, gives $Q$ as its density variation. The coefficient $\hbar^2/(8m)$ is supplied in (18). If $\nabla Q\ne0$ the velocity field acquires a force from that term.

The finite comparison is informative on its own terms. On a periodic ring of at least three sites, set $G=\sum_j(a_{j+1}-a_j)^2$ and $L_j=a_{j-1}-2a_j+a_{j+1}$. Changing one entry by $e$ gives $\Delta G=-2L_je+2e^2$ and $\Delta(a_j^2)=2a_je+e^2$. At $a_j>0$ the linear coefficient ratio is $-L_j/a_j$. A continuum dynamics would additionally require a lattice scaling, convergence of variations and the physical coefficient. [Finite Fisher variation, DER-336](../../../../dag/derivations/09_information/der_336_discrete_fisher_exact_step_and_three_forms.md)

## 9. Discussion and conclusion

For a stationary scalar potential on a line the classical flow gives a decisive local test. Launch from every source with locally uniform momentum weight and evaluate the transported branch near the ray released from rest. Vanishing of the second-order curvature coefficient forces a cubic or lower potential. Vanishing of the fourth-order coefficient within that class forces a quadratic or lower potential. For a quadratic potential the force is at most linear in position. Its affine endpoint map explains the converse directly.

The Gaussian puts a Hilbert-space size on a failed state prediction. The box and step illustrate two ways a construction can succeed after its boundary terms are fixed. The open implication for the broader reconstruction is whether a specified sum of all relevant branches, or a specified fixed-energy transformation with its measure and operator domain, yields the same evolutions for all initial states. Theorem 3.1 settles the direct, flat-weight, original-coordinate question in one dimension. The hypotheses of that theorem do not cover time-dependent potentials, general weights, caustics, other spatial dimensions or a change of independent variable. The relativistic and measurement claims in the source article lie outside this analysis.

## Appendix A. An independent calculation from the endpoint action

The direct action $S(t,x,y)$ has $-S_y=p$ and hence $D=-S_{xy}=1/J$ on a regular branch at fixed $t,y$. For polynomial checks we can compute its short-time coefficients without differentiating Newton’s flow. Put $d=x-y$ and use a formal expansion at fixed endpoints,
$$
S=\frac{md^2}{2t}+t S_1(d,y)+t^3 S_3(d,y)+\cdots .
$$
Hamilton–Jacobi evolution, on collecting powers of $t$, gives
$$
(1+d\partial_d)S_1=-V(y+d),\qquad
(3+d\partial_d)S_3=-\frac{(\partial_d S_1)^2}{2m}.
\tag{19}
$$
For a polynomial in $d$ the inverse of $r+d\partial_d$ divides each monomial of degree $k$ by $r+k$. In particular $S_1=-\int_0^1V(y+s d)\,ds$. Differentiation in $y$ at *fixed $x$* is $\partial_y-\partial_d$ in these variables. Thus $D=m/t+tD_1+t^3D_3+\cdots$, with $D_j=(\partial_d^2-\partial_y\partial_d)S_j$. On the diagonal $(D_1)_{xx}=V^{(4)}(y)\int_0^1s^3(1-s)\,ds=V^{(4)}(y)/20$. This gives (8) on multiplying by $1/(2m)$. The zero-momentum endpoint tends to $y$.

For a cubic potential with third derivative $B$, (19) gives $(D_1)_{xx}=0$, $(D_1)_x=B/12$ and $(D_3)_{xx}=5B^2/(336m)$. In the curvature of $\sqrt D$ the square of the determinant slope also contributes. The $t^4$ coefficient is
$$
\frac{(D_3)_{xx}}{2m}
-\frac{D_1(D_1)_{xx}}{2m^2}
-\frac{(D_1)_x^2}{4m^2}
=\frac{23B^2}{4032m^2}.
$$
The result is independent of $d$ and $y$ for this class, so evaluating on the moving central endpoint gives the same coefficient. This route checks finite coefficients of polynomial identities. The $C^4$ remainder estimates and the interval-wide quantifier in Theorem 3.1 come from (6)–(9). [Exact symbolic replay](code/replay_paper.py) · [Recorded quantities](docs/proof_artifacts/analytic_checks.json)

## Data and code availability

The reproduction ZIP binds this edition to an Omega Git revision and supplies per-file SHA-256 values in its root `REPRODUCTION.json`. It contains the 27-check Newton-flow review of version 0.2, the exact inputs needed to reproduce that review, the Rust crate with its lockfiles and fixtures, and the Lean sources and receipts cited below. The Rust suite evaluates the supplied presentations. The accompanying guide records the separate implementation review’s open findings on new presentations and fixture updates. [Reproduction guide](TEST_READY.md) · [Independent review replay](tools/replay_review.py)

The [reader’s guide](README.md) and [reproduction instructions](TEST_READY.md) give the paper’s entry points. The 15 new exact symbolic checks use endpoint polynomials and Gaussian moments. The earlier Rust release replay contains 103 passing tests, including independent quartic and boundary calculations. Existing Lean receipts cover the algebraic branch residual, finite sums and finite Fisher variation. The classification, the Gaussian norm bound and the continuum propagator here are written proofs. The [claim ledger](paper_claim_ledger.md) and [machine-readable ledger](paper_claim_ledger.yaml) identify the evidence for individual statements. The [source map](source_map.yaml) records the code, the source PDF and the earlier derivations.

## References

1. E. Madelung, “Quantentheorie in hydrodynamischer Form,” *Zeitschrift für Physik* **40**, 322–326 (1927). [Article](https://doi.org/10.1007/BF01400394)
2. J. H. Van Vleck, “The correspondence principle in the statistical interpretation of quantum mechanics,” *Proceedings of the National Academy of Sciences* **14**, 178–188 (1928). [Article](https://doi.org/10.1073/pnas.14.2.178)
3. İ. Semiz and K. Düztaş, “On the exactness of the semi-classical approximation for non-relativistic one dimensional propagators,” *Journal of Physics A* **39**, 14681 (2006). [Article](https://doi.org/10.1088/0305-4470/39/47/011)
4. M. de Gosson and B. Hiley, “Short Time Quantum Propagator and Bohmian Trajectories” (2013). [Preprint](https://arxiv.org/abs/1304.4771)
5. E. Flores-González, H. A. Morales-Técotl and J. D. Reyes, “Propagators in polymer quantum mechanics,” *Annals of Physics* **336**, 394–412 (2013). [Article](https://doi.org/10.1016/j.aop.2013.05.005)
6. W. Lohmiller and J.-J. Slotine, “On computing quantum waves exactly from classical action,” *Proceedings of the Royal Society A* **482**, 20250413 (2026). [Article](https://doi.org/10.1098/rspa.2025.0413) · [Publisher PDF](rspa.2025.0413.pdf)
7. G. Vattay, “Comment on ‘On computing quantum waves exactly from classical action’” (2026). [Comment](https://arxiv.org/abs/2605.02621) · [Subsequent reply](https://arxiv.org/abs/2606.05197)
8. W. Lohmiller and J.-J. Slotine, “Interpreting Bohm-like quantum potentials in ‘Computing quantum waves exactly from classical action’” (2026). [Version 5](https://arxiv.org/abs/2605.20443v5)
9. W. Lohmiller and J.-J. Slotine, “Exact computation of quantum wave functions for nonlinear potentials” (2026). [Version 2](https://arxiv.org/abs/2609.14480v2)
10. N. Makri and W. H. Miller, “Correct short time propagator for Feynman path integration by power series expansion in Δt,” *Chemical Physics Letters* **151**, 1–8 (1988). [Article](https://doi.org/10.1016/0009-2614(88)80058-7)
