**Participant B (Codex Astra max), round 2: critique of participant A (Astra xhigh)**

**Decision: advance A1 and A3.** The core finite mathematical claims of A1–A4 survive the attacks below. That is a statement about their specified reconstruction problems, not their general physical significance. I found one literal missing qualification in an auxiliary claim: A2's diffusion decay estimate needs forward time, $t\geq0$. Its finite spectral theorem is unaffected. A1 also contains an extra closing parenthesis in its proposed Lean target; that is a source-level syntax defect, not a mathematical counterexample.

The source identifiers are preserved throughout: A1 is A's dynamical-sufficiency proposal, A2 its elliptic-residual proposal, A3 its cycle-defect proposal, and A4 its conditional-product negative control. References to B1–B4 below mean the original proposals in the supplied **B (Codex Astra max)** record, without renumbering.

I read the complete supplied prompt: 1,816 lines, SHA-256 289191bcab772ea77fe89ac1d0922c43cafe0eb8f9d6e8f50e79b77f46908304. The mathematical assessment uses that record and the calculations below. I did not inspect the cited paper, repository implementations, review artifacts, or archived sources; their reported provenance and theorem descriptions remain supplied evidence. I made no network calls or repository edits.

I performed finite integer-numerator checks in PowerShell, reported below. These are supplementary bounded calculations, not the proposed Rust tests, Lean proofs, a repository build, or a fresh audit of the supplied review. All formal and analytic obligations not discharged by the displayed arguments remain pending.

**A1 — “Dynamical sufficiency of a report”**

**Exact claims and hypotheses.** For nonempty sets $X,Y$, a report $p:X\to Y$, a supplied section $s:Y\to X$ satisfying $ps=\mathrm{id}$, $R=sp$, and a specified endomap $F:X\to X$, A1 claims the equivalence of:

1. $pF=Gp$ for some $G:Y\to Y$;
2. $p(x)=p(x')$ implies $p(Fx)=p(Fx')$;
3. $pF=pFR$.

It also claims uniqueness of $G=pFs$. Its separate matrix theorem takes **all** complex $n\times n$ density matrices, $n\geq1$, diagonal reporting, the diagonal section, and a unitary $U$. Population reporting closes under $\rho\mapsto U\rho U^\dagger$ exactly when $U$ is monomial.

Neither theorem asserts recovery of the input, preservation of the chosen representative subspace, Bell non-gluing, or a derivation of the quantum state model.

**Attempt to defeat the section criterion: unsuccessful.** One might try changing representatives to make a bad report close. This cannot work. Since $p(Rx)=p(x)$, fiber constancy implies $p(Fx)=p(FRx)$ for every section. Conversely, if this equality holds for even one section, then

$$
p(Fx)=p(F(s(p(x))))=(pFs)(p(x)),
$$

which proves the factorization. Evaluating any factorization at $s(y)$ forces $G(y)=p(F(s(y)))$. Thus section dependence cannot rescue nonclosure. Individual defect values can depend on the section, but whether the defect vanishes everywhere does not.

For A's example,

$$
p=(0,0,1),\qquad s=(0,2),\qquad
F=(0,2,1),\qquad R=(0,0,2).
$$

The two relevant rows are

$$
\begin{array}{c|ccccc}
x&p(x)&F(x)&p(Fx)&R(x)&p(FRx)\\ \hline
0&0&0&0&0&0\\
1&0&2&1&0&0
\end{array}
$$

so the same initial report produces different next reports. Choosing $s(0)=1$ merely transfers the mismatch to $x=0$. The identity update is a positive control: $pI=pIR$ for either section. A's $F$ is indeed bijective, so invertibility of the fine dynamics does not repair the failure.

The minimum of three states is correct in the stated class. If a surjection from at most two states is noninjective, its nonempty target is a singleton. If it is injective, its section is its inverse. Neither case permits failure of report closure.

The exhaustive calculation considered six surjections $3\to2$, two sections of each, and 27 endomaps. For all **324** cases, independent enumeration of the four possible $G$ maps agreed with both fiber constancy and the section criterion. Exactly **180** cases closed and **144** did not; no closed case had more than one $G$. Independently, each report has fiber sizes two and one, so its merged input pair has $2^2+1^2=5$ allowed image pairs, and the remaining input has three choices: $15$ closed updates per report and section. This reproduces $12\cdot15=180$.

**Attempt to defeat the monomial theorem: unsuccessful, but complex perturbations are essential.** Let

$$
z=U_{ij}\overline{U_{ik}},\qquad j\ne k.
$$

For $n\geq2$, take $\epsilon=1/(2n)$ and perturb $I/n$ separately by

$$
\epsilon(E_{jk}+E_{kj})
\quad\text{and}\quad
\epsilon i(E_{jk}-E_{kj}).
$$

Each perturbation is Hermitian, traceless, has zero diagonal, and leaves the matrix positive: the affected block has eigenvalues $1/n\pm\epsilon$, and all other eigenvalues remain $1/n$. These are admissible density matrices, not arbitrary off-domain matrix directions.

Relative to $I/n$, their $i$th output populations change by

$$
2\epsilon\operatorname{Re}z
\quad\text{and}\quad
-2\epsilon\operatorname{Im}z.
$$

Closure therefore forces $z=0$. Every row has at most one nonzero entry; unitarity supplies exactly one unit-modulus entry per row and distinct occupied columns. The converse is immediate because a monomial unitary permutes diagonal populations. The $n=1$ case is trivial.

A tempting incomplete attack uses

$$
U=\frac1{\sqrt2}
\begin{pmatrix}1&i\\ i&1\end{pmatrix}.
$$

For every real symmetric trace-one input, its output diagonal is $(1/2,1/2)$, which can make this nonmonomial $U$ appear closed if only real coherences are tested. But the allowed complex inputs

$$
\rho_\pm=\frac12
\begin{pmatrix}1&\pm i\\ \mp i&1\end{pmatrix}
$$

have trace one, determinant zero, and the same diagonal, while their output diagonals are $(1,0)$ and $(0,1)$. The attempted counterexample fails because it omitted admissible imaginary coherences. Restricting the preparation family changes the hypothesis; it is also necessary to check invariance if that family is to serve as the endomap's entire state space.

A's real Hadamard example is independently exact:

$$
\rho=(a,b,c)\equiv
\begin{pmatrix}a&c\\c&b\end{pmatrix}
\quad\Longrightarrow\quad
p(H\rho H)=
\left(\frac{a+b+2c}{2},\frac{a+b-2c}{2}\right).
$$

At $(a,b,c)=(1/2,1/2,\pm1/2)$, this gives the advertised two outputs; erasing $c$ gives $(1/2,1/2)$.

**Limits and repair assumptions.** Closure concerns the declared update. Since $H^2=I$, populations fail to close for $H$ but close for $H^2$. Closure at a selected sampling time is not closure at every physical time. A theorem about an entire dynamics family must quantify over that family.

Likewise, the monomial characterization uses **unitarity**. A channel that first dephases and then applies $H$ closes populations, with constant output $(1/2,1/2)$; it is outside the unitary classification. No repair of A1 is needed, but any extension must retain its update class.

The classical application is also sound. With $m=1$, $t=1$, the two states $(q,\pi)=(0,0)$ and $(0,1)$ initially report zero but report zero and one after free evolution. The action supplies the mechanical model only after the Lagrangian and Legendre/Hamiltonian construction are supplied. The phase application additionally requires complex amplitudes, the unitary recombiner, Born probabilities, and the dimensionless phase difference $(S_2-S_1)/\hbar$ through the supplied exponential. None is selected by quotient closure.

**Pending checks and disposition.** A1's proposed Lean line has four opening parentheses and five closing parentheses. Its intended final predicate is:

    ∀ x, p (F x) = p (F (s (p x)))

Elaboration, the general function theorem, matrix positivity arguments, and the full unitary classification remain formally unchecked. The finite enumeration does not prove the classification for arbitrary $n$. **Advance A1:** it has a sharp necessary-and-sufficient theorem, a genuinely minimal finite falsifier, and independently testable real and imaginary phase controls.

**A2 — “Elliptic residual as distance from a harmonic reconstruction”**

**Exact claims and hypotheses.** The finite operator claim assumes a finite-dimensional real inner-product space, a symmetric positive-semidefinite $A$, orthogonal projection $P$ onto $\ker A$, and $c>0$. Its phase specialization additionally assumes a time-independent real amplitude $a$, real spatially constant phase $W(t)$, spatially constant potential $V_0(t)$, $\hbar>0$, and $W'=-V_0$. For

$$
\psi=e^{iW/\hbar}a,\qquad
\mathcal E=i\hbar\dot\psi-(cA+V_0I)\psi,
$$

the claims are

$$
\mathcal E=-ce^{iW/\hbar}A(a-Pa),\qquad
\mathcal E=0\iff a\in\ker A,
$$

and, if $A\ne0$,

$$
\|\mathcal E\|\geq c\lambda_+\|a-Pa\|.
$$

The graph rigidity claim additionally uses nonnegative symmetric weights and connectivity through positive-weight edges. The continuum application separately supplies smooth positive amplitude, real phase, classical Hamilton–Jacobi and continuity, constant positive mass, no vector potential, and a specified Laplacian setting.

**Hypothesis-preserving attack on the finite theorem: unsuccessful.** Differentiating the assumed scalar phase gives $i\hbar\dot\psi=V_0\psi$, so $\mathcal E=-ce^{iW/\hbar}Aa$. Since $AP=0$, the residual identity follows. In an orthonormal eigenbasis, the nonkernel part has only eigenvalues $\lambda\geq\lambda_+>0$, so

$$
\|\mathcal E\|^2
=c^2\sum_{\lambda>0}\lambda^2a_\lambda^2
\geq c^2\lambda_+^2\sum_{\lambda>0}a_\lambda^2.
$$

There is no cancellation between orthogonal eigencomponents. The zero-operator case needs no gap and satisfies the kernel criterion trivially.

For $\ell=c=1$ and $a=(3/5,4/5)$, direct rational calculation gives

$$
Pa=(7/10,7/10),\quad
a-Pa=(-1/10,1/10),\quad
Aa=(-1/5,1/5),\quad
\mathcal E=(1/5,-1/5)
$$

at phase zero. Consequently,

$$
\|a\|^2=1,\quad
\|Pa\|^2=\frac{49}{50},\quad
\|a-Pa\|^2=\frac1{50},\quad
\|\mathcal E\|^2=\frac2{25},\quad
a^TAa=\frac1{25}.
$$

Since $\lambda_+=2$, the squared bound is the equality $4/50=2/25$. These quantities were checked using denominator-ten vectors and denominator-100 products.

The graph energy identity is also correct. Nonnegative terms force equality across every positive edge; connectivity then forces a constant vector. Removing an edge or introducing negative weights changes these hypotheses. For example, a three-vertex graph with $w_{01}=w_{12}=1$ and $w_{02}=-1/2$ has

$$
A=\frac12
\begin{pmatrix}1\\-2\\1\end{pmatrix}
\begin{pmatrix}1&-2&1\end{pmatrix},
$$

which is itself positive semidefinite, yet $A(3,2,1)^T=0$. Its positive-weight edges connect all vertices. This refutes replacing nonnegative weights by operator positive semidefiniteness plus positive-edge connectivity; it does not refute A2's stated nonnegative-weight graph theorem.

**A literal missing time qualification.** The diffusion application states

$$
\|u(t)-Pu(0)\|\leq e^{-D\lambda_+t}\|u(0)-Pu(0)\|
$$

without an explicit $t\geq0$. It is valid for forward diffusion. It is not valid for arbitrary real times, even on a connected finite graph with positive initial and final profiles.

Take $D=1$ and

$$
A=
\begin{pmatrix}
1&-1&0\\-1&2&-1\\0&-1&1
\end{pmatrix}.
$$

The vectors $(1,0,-1)$ and $(1,-2,1)$ have eigenvalues one and three, respectively, so $\lambda_+=1$. Let

$$
u(0)=\mathbf1+\frac1{32}(1,-2,1)
=\frac1{32}(33,30,33).
$$

At $t=-\log2$,

$$
u(t)=\mathbf1+\frac8{32}(1,-2,1)
=(5/4,1/2,5/4).
$$

The proposed inequality would require

$$
\frac{384}{1024}\leq\frac{24}{1024},
$$

after squaring, which is false. The matrix products and these integer numerators were checked directly. If “diffusion” implicitly means an initial-value evolution only for $t\geq0$, this is clarification of the intended time domain, not a refutation of that intended statement. **Repair: explicitly add $t\geq0$**, and treat $A=0$ separately when writing a formula involving $\lambda_+$.

**The strongest application attack: the finite wave theorem does not instantiate the general continuum branch without new work.** Its fixed amplitude and spatially constant phase are absent from the general Hamilton–Jacobi application. A's continuum product differentiation gives a valid separate argument; it is not a direct specialization of that finite phase theorem.

The failure from dropping spatial constancy is already visible on two sites. Take $a=(1,1)$, $V_0=0$, time-independent phases $(0,\pi\hbar)$, and the weight-one two-site Laplacian. Then $Aa=0$, but

$$
\psi=(1,-1),\qquad A\psi=(2,-2),\qquad
\mathcal E=-c(2,-2)\ne0.
$$

Thus the tempting discrete identity $\mathcal E=-c\,\operatorname{diag}(e^{iW_j/\hbar})Aa$ fails. This is a mutation that drops the spatially constant phase hypothesis, not a counterexample retaining it. A already warns about the discrete chain rule; the explicit calculation shows what that warning must exclude.

A legitimate continuum repair is a **separate** theorem: declare an operator domain, a closed kernel with its orthogonal projection, a gap/coercivity estimate on the orthogonal complement, amplitude membership in that domain, and norm-preserving multiplication by the supplied unit-modulus phase. Derive

$$
\mathcal E(t)=-cM_tAa(t),\qquad M_tf=e^{iW(\cdot,t)/\hbar}f,
$$

from the continuum equations. Then the operator bound transfers through $\|M_tf\|=\|f\|$. It does not require falsely commuting $A$ past $M_t$. These are the additional analytic obligations, comparable to those made explicit in original B3.

A fixed positive gap cannot be silently imported onto the line. For a smooth normalized positive amplitude $a\in H^2(\mathbb R)$, such as a Gaussian, set $a_L(x)=L^{-1/2}a(x/L)$. Then

$$
\|a_L\|_2=1,\qquad \|a_L''\|_2=L^{-2}\|a''\|_2.
$$

For the usual $H^2(\mathbb R)$ domain of the line Laplacian, its $L^2(\mathbb R)$ harmonic kernel is zero, so a uniform positive lower bound on $\|a_L''\|_2$ in terms of distance one from that kernel fails as $L$ grows. This does not contradict the finite-dimensional or torus theorem. It prevents the line Gaussian example from licensing the torus gap estimate.

The original Gaussian attack on automatic exactness also remains valid: with $W=V=0$,

$$
a''(0)=-a(0)/\sigma^2\ne0,
$$

despite classical Hamilton–Jacobi and continuity. Conversely, the positive harmonic amplitude $1+x$ on an interval blocks the extension “harmonic always means constant” when the stated periodic/boundary conditions are removed.

**Normalization and the torus phase require separate treatment.** The supplied example already has $\|Pa\|^2=49/50$. Renormalizing it produces $(1/\sqrt2,1/\sqrt2)$, whose old report is not $(7/10,7/10)$. Thus renormalization is not a repair preserving both the original report and its harmonic section. To demand normalized reconstructed amplitudes, one must change the report, the target, or the allowed reconstruction; each changes the theorem.

There is a further restriction if the torus application is intended to use a globally single-valued smooth real periodic $W$. Exactness throughout a time interval forces $a(x,t)=A(t)$. Continuity then gives

$$
2AA'+\frac{A^2}{m}\Delta W=0.
$$

Integrating over the torus gives $A'=0$; hence $\Delta W=0$, so $W$ is spatially constant and Hamilton–Jacobi forces $V=-W_t$ to be spatially constant too. This strengthened conclusion explicitly adds global real single-valuedness and periodicity of $W$; it does not apply to a merely local or angle-valued phase. Winding phases require a different domain statement. Either way, a necessary harmonic-amplitude condition is not a construction of nontrivial classical branches or a propagator.

The units are consistent when $A$ has units length$^{-2}$: $c=\hbar^2/(2m)$ has units energy times length squared, $D$ has units length squared per time, and $c\lambda_+$ has units energy. The finite spatially constant phase ansatz itself contains no relative spatial phase or interference calculation. Its exponential and wave equation are supplied, not consequences of the spectral estimate.

**Disposition.** A2 survives as a finite operator theorem and an independently derived conditional PDE residual identity. Its harmonic report is deliberately introduced; the original $(\rho,W)$ data has not forgotten $a=\sqrt\rho$. Reject A2 **from round 3**, not as false, because its most relevant physical application still needs a different analytic theorem, a domain, a gap, and a precise phase convention. The finite graph check alone cannot discharge that debt.

**A3 — “Cycle defects as a common algebra for phase potentials and parity contexts”**

**Exact claims and hypotheses.** For an abelian group $G$, a finite connected simple oriented graph, incidence map $(dx)_{u\to v}=x_v-x_u$, a root and a supplied spanning tree $T$, define tree restriction $p_T$, rooted tree integration $I_T$, $s_T=dI_T$, $R_T=s_Tp_T$, and $D_Tb=b-R_Tb$. A3 claims equivalence of exactness $b\in\operatorname{im}d$, vanishing cycle sums, vanishing fundamental cycle sums, and $D_Tb=0$. Solutions differ by a constant.

The tree reconstruction also satisfies $p_Ts_T=\mathrm{id}$ and $R_T^2=R_T$. The incidence report $d$, which loses a global constant, and tree restriction $p_T$, which forgets chords, are distinct reports; a section of the latter is not a section of $d$ on arbitrary edge data.

Its probability theorem is restricted to $G=\mathbb Z_2$ and edge tables uniform on deterministic parity supports. It claims that these tables have a normalized nonnegative global joint exactly when the parity equations have a common assignment.

**Hypothesis-preserving attacks on both theorems: unsuccessful.** Tree integration reproduces every tree edge, giving $p_Ts_T=\mathrm{id}$ and hence $R_T^2=s_Tp_Ts_Tp_T=R_T$. For a chord $u\to v$, the difference $b_{uv}-(x_v-x_u)$ is its fundamental-cycle sum. Zero fundamental defects therefore reproduce every edge without dividing in $G$. Exact reports telescope around all cycles. Connectivity makes any difference of solutions constant. This proof also covers torsion groups; no vector-space assumption is hidden in it.

For the probability implication, a global nonnegative distribution whose forbidden edge pairs have zero marginal mass assigns probability zero to every violation. Since there are finitely many edges, all edge equations hold simultaneously with probability one. The finite assignment space must contain a satisfying assignment. Conversely, the equal mixture of a solution $x$ and its complement gives exactly the two required outcomes of each edge. An attempted signed-distribution rescue fails at the hypothesis “nonnegative.”

For A's triangle $b=(0,0,1)$, the first two constraints force $x_0=x_1=x_2$ and the third demands inequality. With the first two edges as tree, $R_Tb=(0,0,0)$ and $D_Tb=(0,0,1)$.

The exhaustive triangle test considered all eight edge labelings and all eight assignments. The four even-cycle labelings each have exactly two lifts; the four odd-cycle labelings have none. The source PR constraints have zero lifts among 16 assignments. Flipping $b_{11}$ to zero restores exactly two lifts. The deterministic CHSH values are $+2$ on eight assignments and $-2$ on eight assignments.

**A genuine qualification about the residual.** $D_Tb$ depends on the spanning tree. For the same triangle, changing from $T=\{01,12\}$ to $T'=\{01,02\}$ gives rooted integration $x=(0,0,1)$ and

$$
R_{T'}b=(0,1,1),\qquad D_{T'}b=(0,1,0)
$$

over $\mathbb Z_2$. Thus the defect coordinate moves to a different chord. Its vanishing and the quotient obstruction are invariant; the residual itself is not a canonical geometric normal, nor does A3 define a minimum repair cost. Turning it into such an object would require a specified metric/cost and a new optimization or projection theorem.

**Strongest attack on breadth: noisy tables defeat the support criterion.** This is an explicitly false extension, not a refutation of A3's deterministic-parity theorem. Using original B4's control, mix the PR table with uniform independent outcomes at visibility $v=3/4$. Each favored pair outcome has probability $7/16$; each other outcome has probability $1/16$. Every single marginal is $8/16=1/2$. All context supports are full, so every global bit assignment survives the support test.

Nevertheless,

$$
E_{00}=E_{01}=E_{10}=3/4,\qquad E_{11}=-3/4,\qquad S=3>2.
$$

The nonnegative joint is impossible. A signed joint exists:

$$
q(z)=\frac{1+(3/4)S_{\mathrm{det}}(z)}{16}.
$$

Its eight positive weights are $5/32$ and its eight negative weights are $-1/32$. Their sum is $(40-8)/32=1$, and their negative mass is $8/32=1/4$. Direct marginal summation produced, with common denominator 32,

$$
(14,2,2,14)
$$

in each of the first three contexts and $(2,14,14,2)$ in the fourth, with correlations $(24,24,24,-24)/32$. These are exactly the stated noisy tables.

This calculation blocks two mistaken proofs: support compatibility cannot replace probability compatibility, and a signed solution cannot replace a positive one. At $v=1/2$, the same signed formula has weights $1/8$ or zero and is a genuine global distribution. At $v=3/4$, it is not. The parity-support theorem does not supply this quantitative boundary.

**The phase correspondence is exact, with a narrower conclusion than generic wave reconstruction.** The map

$$
\phi:\mathbb Z_2\longrightarrow\mathbb R/(2\pi\hbar\mathbb Z),
\qquad \phi(1)=\pi\hbar
$$

is an injective group homomorphism for $\hbar>0$ and commutes with incidence and cycle sums. Therefore it both preserves and reflects vanishing of the binary cycle obstruction. Equivalently, a hypothetical endpoint-phase lift can be gauged to root phase one, after which connectivity forces every vertex phase into $\{+1,-1\}$; it would yield a binary lift.

For A's triangle, gains $(1,1,-1)$ have cycle product $-1$. The two-edge route has gain $+1$ and the direct route gain $-1$, so they cannot both equal a single endpoint ratio. They can perfectly well be retained as path-dependent transport data. The attempted inference “nonzero holonomy prevents a global wavefunction or a coherent path model” consequently fails. The demanded endpoint-only representation is essential.

Even cancellation requires the supplied equal coherent output contributions and their addition; the graph has not specified magnitudes, an apparatus, a measure, or the Born rule. Action units enter through $S/\hbar$, and the exponential remains supplied.

The orientation warning is also substantive. For $L=m\dot q^2/2$, reversing the velocity of a path while retaining a positive time interval preserves its positive kinetic action; it does not negate it. The sign attached to traversing a graph edge backward is the inverse in the coefficient group, not a theorem about physical reversal of Lagrangian trajectories. Mapping actual action data into this graph requires that transport/concatenation interpretation separately.

For Bell, A's table has the correctly specified four contexts, uniform overlap marginals, and CHSH value four. It is PR data, not quantum-realizability evidence. The local-response and setting-independence assumptions required for the hidden-variable interpretation are additional to the graph theorem.

**Pending checks and disposition.** Formal graph/tree integration, the general abelian-group equivalence, the real nonnegative-probability implication, and the continuous quotient/exponential correspondence remain uncompiled. Enumerating deterministic assignments proves their finite score values; the bound for all real probability distributions still needs the finite-sum argument using positivity and normalization. **Advance A3:** it supplies the strongest exact bridge among gauge ambiguity, a repair residual, and a specifically bounded no-global-joint problem. Round 3 must retain the noisy full-support control and the endpoint-only reconstruction demand.

**A4 — “Serious negative control: conditional-product reconstruction on trees”**

**Exact claims and hypotheses.** A4 takes finite nonempty outcome sets $A,S,B$, normalized nonnegative tables $\mu(a,s),\nu(s,b)$ with identical overlap marginal $\sigma(s)$, the unrestricted joint probability simplex $X$, and its marginal report $p:X\to Y$. The proposed section is

$$
J(a,s,b)=
\begin{cases}
\mu(a,s)\nu(s,b)/\sigma(s),&\sigma(s)>0,\\
0,&\sigma(s)=0.
\end{cases}
$$

It claims the prescribed marginals, normalization, $ps_{\mathrm{ci}}=\mathrm{id}$, idempotence of $R=s_{\mathrm{ci}}p$, zero reported marginals of $\lambda-R\lambda$, and fixed points exactly at conditional independence on positive overlap values. Its extension assumes a finite tree of bags satisfying running intersection, with neighboring overlap agreement.

**Attempts using zero overlap or hidden correlation: unsuccessful.** If $\sigma(s)=0$, nonnegative summands force every $\mu(a,s)$ and $\nu(s,b)$ to vanish. The zero branch therefore preserves every demanded marginal. If $\sigma(s)>0$,

$$
\sum_bJ(a,s,b)=
\frac{\mu(a,s)}{\sigma(s)}\sum_b\nu(s,b)=\mu(a,s),
$$

and similarly for $\nu$. Summing the marginal establishes total mass one. The fixed-point condition is precisely the conditional-product formula.

This also proves the tree extension: for a leaf bag, running intersection identifies its intersection with all remaining variables with its overlap with its neighbor. The same gluing step attaches the leaf, including zero overlap probabilities. Merely drawing a tree between bags does not establish running intersection.

For singleton $S$, A's example is correct:

$$
\lambda=
\begin{pmatrix}1/2&0\\0&1/2\end{pmatrix},\quad
R\lambda=
\begin{pmatrix}1/4&1/4\\1/4&1/4\end{pmatrix},\quad
K=
\begin{pmatrix}1/4&-1/4\\-1/4&1/4\end{pmatrix}.
$$

All row and column sums of $K$ vanish, $\|K\|_1=1$, and total variation is $1/2$. Every $\lambda_t$ in A's stated interval $0\leq t\leq1/2$ is nonnegative and has the same reports. This is substantial identification failure with no existence failure.

The finite enumeration checked all **35** tables with denominator four: marginal preservation, a second reconstruction computed at its resulting denominator, and zero row/column residuals all passed. For binary $AS$ and $SB$ tables with denominator two, there were **34** overlap-compatible pairs, including **18** with a zero overlap value; all constructed joints had the requested marginals and total mass one. Omitting division by $\sigma$ failed normalization on all **16** pairs with both overlap values of mass $1/2$.

**False tree extension, explicitly witnessed.** Arrange the bags $\{0,1\},\{1,2\},\{0,2\}$ on a path. Give them A3's two equality tables and one inequality table. Neighboring overlap marginals agree, and indeed every pairwise singleton overlap agrees. No joint exists. The missing hypothesis is running intersection: variable zero appears in the two endpoint bags but not the intervening bag. This does not refute A4 with running intersection intact.

**A stronger geometric control.** A4 correctly refuses to call $K$ a geometric normal residual. This is testable without continuum machinery. Take

$$
\lambda=
\begin{pmatrix}3/4&0\\0&1/4\end{pmatrix},\qquad
R\lambda=
\begin{pmatrix}9/16&3/16\\3/16&1/16\end{pmatrix},\qquad
K=\frac3{16}\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

Parameterize product tables by their first row and column probabilities $\alpha,\beta$. At $\alpha=\beta=3/4$, a tangent obtained by varying $\alpha$ is

$$
T=
\begin{pmatrix}3/4&1/4\\-3/4&-1/4\end{pmatrix}.
$$

Their Euclidean matrix inner product is

$$
\langle K,T\rangle=\frac{12}{64}=\frac3{16}\ne0.
$$

Thus the conditional-product reconstruction is not an orthogonal projection onto the product-table manifold in this metric. Zero reported marginals do not establish geometric normality. The integer numerator dot product was checked directly.

It is also not affine: it fixes the two deterministic diagonal atoms, but maps their equal mixture to the uniform product rather than to their diagonal mixture. These are counterexamples to extensions that A4 explicitly declines, not to its stated section theorem.

**The physical-state attack succeeds against a strengthened domain claim only.** In A's clock example, with metric $ds^2=c^2dt^2-dx^2$, $T=5$ seconds, and $v=3c/5$,

$$
\sqrt{1-v^2/c^2}=\sqrt{16/25}=4/5,
$$

so the supplied ideal worldlines have proper times five and four seconds. The piecewise integral ignores the single turnaround instant; a smooth accelerated replacement needs its own integral.

The physical support relation is

$$
\mathcal C=\{(H,C)=(0,5),(1,4)\}.
$$

The equal physical ensemble lies in $\mathcal C$. Its two reports have an unrestricted product reconstruction with four atoms of mass $1/4$, of which two are outside $\mathcal C$. Thus exactly half of the reconstructed mass violates the supplied proper-time relation. There remains a physical completion—the original correlated one—so this is failure of this section to preserve the physical model, not failure of physical existence for those particular reports.

By contrast, the reports $H=0$ with certainty and $C=4$ with certainty have the unrestricted completion concentrated at $(0,4)$ and no completion in $\mathcal C$. Their overlap report agrees. This changes the ambient admissible set from the unrestricted simplex used in the theorem.

There is a precise support-preservation repair. For an allowed relation $\mathcal C_s\subseteq A\times B$, the conditional-product section respects it exactly when, for every $\sigma(s)>0$,

$$
\operatorname{supp}\mu(\cdot,s)\times
\operatorname{supp}\nu(s,\cdot)\subseteq\mathcal C_s.
$$

This follows because $J(a,s,b)>0$ exactly when both factors are positive. **This rectangle condition is a new assumption**, not a consequence of overlap agreement. The clock ensemble violates it. A different coupling can obey a support relation without conditional independence, so the repair must not be presented as a necessary condition for every possible physical completion.

A4's two quantum singleton reports similarly glue as ordinary classical marginal data. This does not construct a simultaneous sharp $X,Z$ measurement or reproduce sequential statistics. Original B4's reports $x=z=1$ sharpen the distinction: their classical joint is trivial, but the candidate real qubit matrix

$$
\begin{pmatrix}1&1/2\\1/2&0\end{pmatrix}
$$

has determinant $-1/4$ and gives quadratic form $-1$ on $(1,-2)$. An imaginary off-diagonal part leaves this real-vector quadratic form unchanged, so allowing complex Hermitian matrices does not restore positivity. No common positive quantum state exists. This changes the reconstruction category, rather than refuting ordinary two-context gluing.

**Pending checks and disposition.** The general real-probability gluing proof, formal zero branch, and running-intersection induction remain uncompiled; the bounded rational enumeration does not establish arbitrary finite cardinalities. Metric integration and the ideal-clock postulate are separate from the probability theorem. Reject A4 **as a separate round-3 candidate**, while retaining it as a mandatory control for A1 and A3: its core gluing result already has a short complete derivation, and advancing it toward constraint-preserving reconstruction would require specifying a new admissible set and new hypotheses.

**Verification ledger and round-3 conditions**

| Item | Result obtained here | What remains pending |
|---|---|---|
| A1 finite quotient test | 324 cases; 180 closed, 144 nonclosed; all three criteria agreed; uniqueness checked | Lean theorem and iteration lemma; generic matrix classification formalization |
| A1 complex unitary attack | Explicit admissible imaginary-coherence pair defeats the apparent nonmonomial counterexample | Executable exact complex-matrix test and general positivity proof |
| A2 two-site residual | Exact vectors, normalization loss, energy, and saturated squared gap verified | Continuum operator domain, phase multiplication, spectral gap, and formal PDE identity |
| A2 diffusion time domain | Three-site eigenvectors and backward-time rational contradiction checked | Add $t\geq0$ to the intended decay statement; handle zero operator explicitly |
| A3 triangle and PR | Four feasible triangle tables with two lifts each; four infeasible; no PR lift; mutation has two | General graph/group proof and real-probability theorem |
| A3 CHSH and noise | Eight deterministic scores of each sign; exact $v=3/4$ signed extension and all marginals checked | Any extension classifying general noisy tables; quantum realization is not claimed for PR |
| A4 marginal reconstruction | 35 denominator-four tables and 34 overlap-compatible denominator-two pairs passed | General finite-set theorem and junction-tree induction |
| A4 geometric and physical controls | Nonzero tangent pairing $3/16$; clock reconstruction puts mass $1/2$ outside physical support | Any claimed normal geometry or preservation of a specified physical state space |

The initial closure-check execution used PowerShell's default table formatter, which suppressed fields of a later differently shaped result object. I reran the calculation with explicit JSON output before using its counts. No mathematical result is inferred from the suppressed output. None of the advertised Rust check names was executed, and no Lean target was compiled. The supplied Boolean projection theorem names and abstract TFQ-0607 interface remain descriptions from the prompt, with their exact declarations and axiom dependencies uninspected.

**Selection and rejection reasons.**

- **Advance A1 — participant A (Astra xhigh), original Proposal 1.** It identifies exactly when a report is sufficient for a declared prediction task. Round 3 should produce the function-level proof and distinguish all-state complex population closure from tests of a real preparation slice. Preserve the three-state counterexample, both coherence directions, and the $H$ versus $H^2$ control.
- **Advance A3 — participant A (Astra xhigh), original Proposal 3.** It has an assumption-preserving algebraic map between parity obstruction and endpoint-phase obstruction, together with a separately proved positive-joint criterion for its restricted tables. Round 3 should explicitly preserve the distinction between support and probability, between tree-dependent residual coordinates and the invariant obstruction, and between endpoint ratios and path-dependent phases.
- **Do not advance A2 — original Proposal 2.** The finite theorem is sound, but the useful continuum application needs a separately stated analytic result; amplitude normalization, global phase conventions, and forward-time decay require careful domain choices. The graph calculation cannot settle them.
- **Do not advance A4 — original Proposal 4.** Its unrestricted gluing theorem survives and its controls are important. They should accompany the selected work. A further positive theorem preserving physical constraints is a different research target and must first specify the admissible state class.

No hypothesis-preserving refutation of the four core finite theorems was found. The actual defeats above target identifiable omitted conditions or explicitly stronger extensions. They do not derive quantum mechanics, a propagator, a metric, or a clock law from report loss.

ADVANCE: A1, A3
