# Participant B — final reciprocal review

**Nominations, in order: B2, B4.** Both survive the strongest attacks in the supplied record. I accept those attacks as mandatory controls and refine the claims below. A1 remains sound. A3 has essentially the same graph theorem as B2; I would not use both slots for two presentations of one theorem.

## Evidence and scope

I read all 1,699 lines of the authoritative round-three prompt. Its SHA-256 is:

    1c97be09957681cb8f10aafe0f1be82e615a9ebced50d5d4e17a2ae879ac18f3

The input contains proposals and previous critiques, not participant A's concurrent final response. “Revised hypotheses” here means qualifications justified by the supplied exchange. I do not attribute an unseen concession or final theorem to A.

This review uses that record, displayed mathematical arguments, and fresh finite integer calculations. I made no network calls, repository edits, or subagent calls. I did not inspect the cited paper, archived sources, existing Lean declarations, or their axiom dependencies. Their identities and descriptions remain supplied evidence. Neither the MIT review's continuum residual nor its kernel-superposition question is newly adjudicated.

The successful supplementary replay is [action-debate-r3-b.exact-checks.ps1](C:/Users/a343o/.codex/visualizations/2026/11/13/01a1d2e6-b563-7702-a46c-de8f0374a41c/action-debate-r3-b.exact-checks.ps1). It uses small integer numerators in PowerShell. It is **not** the eventual Rust replay or Lean formalization.

## B2 — defense and exact refinement

### Exact algebraic and probability propositions

Let $\Gamma=(V,E)$ be a finite connected simple graph with nonempty vertex set, chosen edge orientations, a root $r$, and a supplied spanning tree $T$. Let $A$ be an abelian group and

$$
d:A^V\to A^E,\qquad (df)_{u\to v}=f(v)-f(u).
$$

Separate the maps by type:

$$
p_T:A^E\to A^T,\qquad I_T:A^T\to A^V,\qquad
s_T=dI_T:A^T\to A^E.
$$

Here $I_T$ integrates along tree paths with root value zero. Put

$$
R_T=s_Tp_T,\qquad D_T(c)=c-R_Tc.
$$

The section identity is $p_Ts_T=\mathrm{id}_{A^T}$. The vertex reconstruction $I_Tp_T$ is not a section of $d$ on arbitrary edge data.

**Refined B2 proposition.** For every $c\in A^E$, the following are equivalent:

1. $c=df$ for some $f$.
2. Every signed cycle sum vanishes.
3. Every fundamental-cycle sum for $T$ vanishes.
4. $D_T(c)=0$.

Moreover, $R_T^2=R_T$, $\operatorname{im}R_T=\operatorname{im}d$, and every nonempty solution fiber consists exactly of $f+t$ for constant $t\in A$.

The chord map

$$
H_T(c)=D_T(c)|_{E\setminus T}
$$

is a surjective group homomorphism with kernel $\operatorname{im}d$, so

$$
A^E/\operatorname{im}d\cong A^{E\setminus T}.
$$

This is a tree-dependent coordinate description of an invariant obstruction.

**Proof.** Tree integration reproduces every tree edge. For a chord $u\to v$,

$$
c_{u\to v}-\bigl(I_T(p_Tc)(v)-I_T(p_Tc)(u)\bigr)
$$

is its fundamental-cycle sum. Zero fundamental sums reproduce all remaining edges. Exact differences telescope around cycles. Also $I_Tp_Tdf=f-f(r)$, so $R_T$ fixes precisely the exact reports and is idempotent. Equal derivatives make the difference of two solutions constant across every edge and hence globally.

Finally, $D_Tc$ vanishes on the tree. Prescribed chord values extended by zero on tree edges have zero tree integral and are their own defect. This proves surjectivity and the kernel assertion for $H_T$. No division or exclusion of torsion is used.

For finite $A$, prescribe exactly

$$
\mu_{u\to v}(a,b)=|A|^{-1}\mathbf1_{\{b-a=c_{u\to v}\}}.
$$

**Refined B2 probability proposition.** These tables have a normalized **nonnegative real** joint distribution on $A^V$ iff $D_Tc=0$.

A positive joint has a positive-mass atom. Zero forbidden marginals and nonnegativity force that atom to satisfy every edge equation. Conversely, uniformly translating a solution by $t\in A$ produces the prescribed tables. This proves the real-probability statement; rational enumeration alone would not.

Each nonempty assignment fiber has $|A|$ elements. There are $|A|^{|V|-1}$ exact edge reports among $|A|^{|E|}$ reports. These are assignment/report counts, not counts of arbitrary probability extensions.

### Response to A's strongest attack: noisy triangles

I accept A's smaller counterexample. It defeats extension to noisy tables, not the deterministic-difference theorem.

Prescribe zero singleton means on three sign variables and every pair correlation $-v$, with $0\le v\le1$. Each pair table is

$$
P_{ij}(a,b)=\frac{1-vab}{4}.
$$

For a deterministic assignment,

$$
C(z)=z_0z_1+z_1z_2+z_0z_2
$$

equals $3$ on the two constant assignments and $-1$ on the other six. Every positive joint has $\mathbb EC\ge-1$, while the target value is $-3v$.

At $v=1/2$, unequal outcomes have probability $3/8$ each and equal outcomes $1/8$ each. All supports are full, yet $\mathbb EC=-3/2<-1$. Every assignment passes the support test, but no positive joint exists.

The threshold is sharp: the uniform distribution on six nonconstant assignments realizes $v=1/3$. Mixing it with the uniform distribution on all eight realizes every smaller $v$.

An exact refinement connects this attack to B4:

$$
q_v(z)=\frac{1-vC(z)}8.
$$

Its two constant-assignment weights are $(1-3v)/8$; its other six are $(1+v)/8$. Direct marginal sums reproduce every prescribed report. For any normalized real signed extension define

$$
N(q)=\sum_z\max(0,-q(z)).
$$

Since $C+1\in\{0,4\}$,

$$
1-3v=\sum_zq(z)(C(z)+1)\ge-4N(q).
$$

The displayed extension attains this bound, or zero below the threshold. Thus

$$
\min_{\substack{\sum q=1\\
\mathbb E_qz_i=0\\
\mathbb E_qz_iz_j=-v}}N(q)
=\max\left(0,\frac{3v-1}{4}\right).
$$

The task is reproducing these six moments; the comparison class is all normalized real signed weights on eight assignments; the cost is total negative mass. It is not an experimental resource minimum.

At $v=1/2$ the weights are $-1/16$ on two assignments and $3/16$ on six, with minimum negative mass $1/8$. At $v=1$, weights $-1/4$ on the two constant assignments and $1/4$ on the others reproduce the deterministic all-anticorrelated tables. This explicitly shows why positivity is essential to B2.

Fresh replay checked $v=0,1/3,1/2,1$, including normalization, single means, every pair marginal, and negative mass. The proof for all real extensions is the inequality and attainer, not enumeration of weights.

### Assumptions and the stated minimum

- **Deterministic difference support** is essential to this probability classification. Noise defeats its deletion.
- **Nonnegative normalized weights** are essential. The signed all-anticorrelated triangle defeats removing nonnegativity.
- **The specified uniform tables** make overlap compatibility automatic. Uniformity could be weakened with replacement consistency assumptions. It cannot just be omitted: on the path $0-1-2$, zero differences with $P_{01}=\delta_{00}$ and $P_{12}=\delta_{11}$ are exact as edge data but disagree at the middle marginal.
- **Connectedness** gives one additive ambiguity. A disconnected version needs one constant per component and a spanning forest.
- **Simplicity and finiteness** specify this statement and its minimum comparison. Loops or parallel edges admit smaller witnesses. The algebra is not inherently confined to simple graphs, but an extension needs its conventions stated.
- **Finite $A$** supplies uniform atom weights. The infinite phase group is used only in the algebraic theorem.
- **Abelian coefficients** justify additive cycle sums and the stated quotient. Nonabelian transport needs ordered products and a separately typed theorem.

Within finite connected simple graphs with a nontrivial finite coefficient group, the binary triangle is smallest: three vertices, three edges, two coefficient values. All-ones data have tree reconstruction $(1,1,0)$ and residual $(0,0,1)$. Flipping the chord to zero gives lifts $(0,1,0)$ and $(1,0,1)$. Fresh exhaustive replay found two lifts for every even table and none for every odd table.

### External correspondence and its ceiling

For $\hbar>0$, the injection

$$
\phi:\mathbb Z_2\hookrightarrow\mathbb R/(2\pi\hbar\mathbb Z),
\qquad \phi(1)=\pi\hbar
$$

commutes with incidence, tree integration, and cycle sums. The exponential $[S]\mapsto e^{iS/\hbar}$ identifies this subgroup with $\{1,-1\}$. Thus binary and mapped phase obstructions vanish together.

Conversely, if binary gains admit arbitrary $U(1)$ endpoint phases, fixing the root phase to one forces every vertex phase into $\{1,-1\}$ along tree paths. It recovers a binary lift. This map both preserves and reflects the restricted obstruction.

The demand is exactly

$$
g_{u\to v}=z_vz_u^{-1}.
$$

The all-ones triangle has two-edge gain $+1$ and direct gain $-1$, which cannot share one endpoint ratio. Retaining the edge transports is consistent and changes the task. No obstruction to a general wavefunction with a supplied connection follows.

Given coherent contributions $e^{iS_P/\hbar}/2$ and $e^{iS_Q/\hbar}/2$ to one output, supplied amplitude addition and the Born rule give

$$
P_{\mathrm{out}}=\frac{1+\cos((S_P-S_Q)/\hbar)}2.
$$

The graph supplies neither the exponential, $\hbar$, magnitudes, complementary output, apparatus normalization, path measure, nor Hamilton–Jacobi dynamics. Action and $\hbar$ have matching units.

The phase quotient also loses information: real triangle increments $(0,0,2\pi\hbar)$ have nonzero real cycle sum and no real endpoint-action potential, but all phase gains are one. Phase exactness does not imply real-action exactness.

For Bell, the second application is exactly four contexts $(A_x,B_y)$, parity data $c_{00}=c_{01}=c_{10}=0,c_{11}=1$, and uniform allowed pairs. Matching uniform single marginals coexist with correlations $(1,1,1,-1)$ and CHSH $4$. Every deterministic joint has score $\pm2$, so every positive joint has score at most $2$. This is PR data, not quantum-realizability evidence. The joint-outcome/local-response and measurement-setting-independence assumptions remain supplied.

Graph orientation reversal negates an increment by convention. Reversing mechanical velocity over a positive time interval need not negate action; the kinetic Lagrangian shows this. Actual path actions need their own concatenation/transport justification.

## B4 — defense and exact refinement

### The affine impossibility theorem

Let $V,W$ be finite-dimensional real affine spaces, $p:V\to W$ affine, $s:W\to V$ an affine right inverse, and $C\subseteq V$ declared admissible. Let $B=p(C)$. Then $R_V=sp$ is idempotent and every report has an unrestricted lift. Admissible feasibility is

$$
p^{-1}(y)\cap C\ne\varnothing.
$$

**Refined B4 negative proposition.** If $B$ is proper and $\operatorname{aff}(B)=W$, no affine vector-valued map on $W$ has zero set exactly $B$. Consequently no affine endomap $Q:W\to W$ has fixed-point set exactly $B$.

An affine map vanishing on $B$ vanishes on its affine hull, hence everywhere. Apply this to $y-Q(y)$. Idempotence of $Q$ is unnecessary. This proposed map on report space differs from $R_V$ on reconstruction space.

Convexity is not required. The actual assumptions matter: if $B=W$, the zero map works; if $B=\{0\}\subset\mathbb R$, $y\mapsto y$ works; and the nonlinear function $\max(0,|y|-1)$ has zero set $[-1,1]$. The theorem excludes affine equality defects, not inequalities or nonlinear tests.

### Response to A's strongest attack: selected negativity is not infeasibility

I accept A's counterexample and require it as a positive control.

Take zero Bell singleton means and all four correlations one. The positive joint

$$
q(+,+,+,+)=q(-,-,-,-)=1/2
$$

realizes the reports. The chosen affine section nevertheless gives

$$
s(y)(z)=\frac{1+(a_0+a_1)(b_0+b_1)}{16},
$$

with two weights $5/16$, two weights $-3/16$, and twelve weights $1/16$. Its negative mass is $3/8$, while the true minimum is zero. Fresh replay checked normalization and all eight moments of both extensions. Hence

$$
s(y)\notin C\quad\not\Rightarrow\quad p^{-1}(y)\cap C=\varnothing.
$$

There is no affine positive section on the entire Bell local set for this moment map. Every deterministic report has a unique positive lift: its four singleton means force the point mass. An affine image of an eight-dimensional space cannot contain sixteen point masses of affine hull dimension fifteen.

This uses the particular report map, not merely properness and full affine hull. For example, $p=s=\mathrm{id}$ on $\mathbb R$ with $C=[-1,1]$ is an affine section preserving admissibility on feasible reports.

A smaller control uses two binary variables and their singleton means. The four square corners force four point masses. Affinity would send

$$
(1,1)+(-1,-1)=(1,-1)+(-1,1)
$$

to the false equality

$$
\delta_{++}+\delta_{--}=\delta_{+-}+\delta_{-+}.
$$

This four-atom example isolates the selection failure without Bell inequalities. No minimum over all affine feasibility problems is claimed.

### Sound repair: minimize over the full fiber

For finite $\Omega$, put

$$
V=\{q\in\mathbb R^\Omega:\sum_\omega q_\omega=1\},
\qquad C=\{q\in V:q_\omega\ge0\}.
$$

Let affine $p:V\to W$ have a supplied right inverse. Define

$$
N_*(y)=
\min_{\substack{q\in V\\p(q)=y}}
\sum_\omega\max(0,-q_\omega).
$$

**Refined B4 feasibility proposition.** This minimum exists for every report, is convex in $y$, and satisfies

$$
N_*(y)=0\iff y\in p(C).
$$

The chosen section gives only $N_*(y)\le N(s(y))$.

The fiber is nonempty. On normalized signed weights, $\|q\|_1=1+2N(q)$. A sublevel through a supplied lift, intersected with the closed affine fiber, is closed and bounded in finite dimension and thus compact. Continuity gives attainment. An attaining zero is a nonnegative lift; a positive lift conversely attains zero. Mixing minimizing lifts and applying convexity of negative parts proves convexity.

Attainment matters: an unexplained infimum would leave a gap at zero. This is a nonlinear convex feasibility theorem, not an affine residual or a claim that the selected section minimizes anything.

For the noisy-PR ray,

$$
S(z)=a_0b_0+a_0b_1+a_1b_0-a_1b_1\in\{-2,2\},
\qquad q_v(z)=\frac{1+vS(z)}{16}.
$$

Every extension of the eight moments has expected score $4v$, so

$$
4v=\left|\sum_zq(z)S(z)\right|
\le2\sum_z|q(z)|=2+4N(q).
$$

The eight weights $(1+2v)/16$ and eight weights $(1-2v)/16$ attain the bound, or zero below $v=1/2$. Therefore, among all normalized real weights on sixteen assignments reproducing these eight moments,

$$
N_*(v)=\max(0,v-1/2),\qquad 0\le v\le1.
$$

This proves section optimality on this ray only.

| $v$ | Weight at $S=2$ | Weight at $S=-2$ | CHSH | Minimum negative mass |
|---:|---:|---:|---:|---:|
| $0$ | $1/16$ | $1/16$ | $0$ | $0$ |
| $1/2$ | $1/8$ | $0$ | $2$ | $0$ |
| $3/4$ | $5/32$ | $-1/32$ | $3$ | $1/4$ |
| $1$ | $3/16$ | $-1/16$ | $4$ | $1/2$ |

All four cases, every context marginal, singleton means, normalization, and negative mass were freshly replayed. At $v=3/4$, pair probabilities $7/16$ and $1/16$ give full support but no positive joint.

The Bell feasible set has affine hull $\mathbb R^8$: the constant and eight reported sign characters are independent. Fresh replay found their Gram matrix $16I_9$. PR establishes properness. Thus the no-affine-zero-set theorem applies.

### PSD application and explicit correspondence

For real symmetric trace-one qubit matrices, report $p(\rho)=(x,z)=(\operatorname{tr}(\rho X),\operatorname{tr}(\rho Z))$. The affine inverse is

$$
s(x,z)=\frac12\begin{pmatrix}1+z&x\\x&1-z\end{pmatrix}.
$$

Individual binary reports are valid on $[-1,1]^2$. A common PSD state exists exactly for $x^2+z^2\le1$. The determinant is $(1-x^2-z^2)/4$; together with trace one it gives the positivity criterion. This disk is proper and affinely spans the plane.

At $x=z=1$,

$$
s(1,1)=\begin{pmatrix}1&1/2\\1/2&0\end{pmatrix},
\qquad
\det s(1,1)=-1/4,\qquad
(1,-2)s(1,1)(1,-2)^\mathsf T=-1.
$$

Both rational witnesses were freshly checked. An imaginary off-diagonal part $it$ changes the determinant to $-1/4-t^2$ and leaves the same real-vector quadratic form unchanged. Complex freedom cannot repair the target.

The classical joint at $(X,Z)=(+1,+1)$ exists. This is failure of common-state realization in the stipulated quantum model, not Bell or Kochen–Specker gluing.

An explicit map connects positivity in the common abstraction. For Bell weights and reported sign characters $\chi_k$, define

$$
J(q)=\operatorname{diag}(q),\qquad M_k=\operatorname{diag}(\chi_k).
$$

Then

$$
\operatorname{tr}J(q)=\sum_zq(z),\qquad
J(q)\succeq0\iff q(z)\ge0\ \forall z,
$$

and

$$
\operatorname{tr}(J(q)M_k)=\sum_zq(z)\chi_k(z).
$$

Signed Bell reconstruction and diagonal trace-one matrix reconstruction are affinely isomorphic, preserving reports and admissible cones. Off-diagonal freedom in this sixteen-dimensional model does not enlarge its commuting-observable report set: PSD implies nonnegative diagonal; a nonnegative diagonal conversely supplies a PSD realization.

The qubit disk is a different, noncommuting-observable instance of the same schema. No isomorphism between the Bell local polytope and the disk is asserted.

The optional quantum CHSH example stays conditional. With $|\Phi^+\rangle$, $A_0=Z,A_1=X$, $B_0=(Z+X)/\sqrt2$, $B_1=(Z-X)/\sqrt2$, the CHSH operator is $\sqrt2(Z\otimes Z+X\otimes X)$ and has expectation $2\sqrt2$. The exact complex-matrix/Born calculation was not executed here. It requires a separate check and does not make PR quantum realizable.

B4 derives neither positivity, the Born rule, an action-phase rule, nor spacetime. It excludes replacing declared admissibility by affine reconstruction.

## A1 — renewed critique and repairs

### Closure survives; commutation need not

For $ps=\mathrm{id}$, $R=sp$, and $F:X\to X$, the following remain equivalent:

$$
\exists G:Y\to Y,\ pF=Gp;
$$

$$
p(x)=p(x')\Rightarrow p(Fx)=p(Fx');
$$

$$
pF=pFR.
$$

The unique factor is $G=pFs$. No hypothesis-preserving counterexample was found. Changing representatives cannot fix nonclosure, because fiber constancy is section independent.

The supplied section gives a constructive representative. Nonemptiness is unnecessary to the function proof. Surjectivity is required for uniqueness on all of $Y$: with $X=\{0\}$, $Y=\{0,1\}$, $p(0)=0$, and $F=\mathrm{id}$, either value of $G(1)$ works. Without surjectivity, restrict uniqueness to the image.

The section identity cannot just be omitted: for $X=Y=\{0,1\}$, $p=F=\mathrm{id}$ and constant $s=0$, closure holds but $pF=pFR$ fails at one.

The intended Lean predicate has the corrected ending:

    ∀ x, p (F x) = p (F (s (p x)))

The extra closing parenthesis in the submitted target is a syntax defect, not a mathematical refutation.

A stronger claim fails already on three states:

$$
p=(0,0,1),\quad s=(0,2),\quad R=(0,0,2),\quad F=(1,0,2).
$$

Here $pF=p$, but $RF(0)=0$ and $FR(0)=1$. Closure does not imply $RF=FR$ or $Fs=sG$. It implies only $RF=RFR$. Fine dynamics may move a representative inside its fiber while all reported predictions remain closed.

Fresh replay of six surjections $3\to2$, two sections each, and 27 updates gave 324 cases: 180 closed and 144 nonclosed, with a unique factor in every closed case. Only 72 cases commuted with reconstruction; 108 were closed but noncommuting. All three closure criteria agreed.

If $F$ closes with factor $G$, induction gives $pF^k=G^kp$ for every natural $k$. Closure of a sampled iterate does not imply closure of $F$: Hadamard fails population closure while its square is the identity. A dynamics-family claim must quantify over every update. For a semigroup of closed updates, surjectivity makes the factors obey the same composition law.

### The monomial theorem survives its domain attacks

For all complex density matrices and unitary $U$, population closure iff $U$ is monomial is valid. The perturbations of $I/n$ by

$$
\epsilon(E_{jk}+E_{kj}),\qquad
\epsilon i(E_{jk}-E_{kj}),\qquad
\epsilon=1/(2n)
$$

are admissible and keep the diagonal fixed. They force real and imaginary parts of $U_{ij}\overline{U_{ik}}$ to vanish. Unitarity supplies one unit-modulus entry per row in distinct columns.

The apparent counterexample

$$
U=\frac1{\sqrt2}\begin{pmatrix}1&i\\i&1\end{pmatrix}
$$

gives output diagonal $(1/2,1/2)$ for every real symmetric trace-one input. But the admissible complex states

$$
\rho_\pm=\frac12\begin{pmatrix}1&\pm i\\\mp i&1\end{pmatrix}
$$

have identical input diagonals and outputs $(1,0)$ and $(0,1)$. The attempted refutation omitted imaginary coherence.

Restricted preparations must also be invariant to instantiate $F:X\to X$. A valid restricted example is $U=H$ and

$$
X_H=\{(I+tH)/2:-1\le t\le1\}.
$$

These states commute with $H$, so conjugation is the identity and reporting closes despite nonmonomial $H$. This changes the all-state hypothesis. Dephase-then-Hadamard is closed too, but changes the unitary-update hypothesis.

An all-time refinement is precise: a continuous finite-dimensional one-parameter unitary group $U(t)$ with $U(0)=I$ that closes populations for every $t$ must have every $U(t)$ monomial. Its discrete permutation cannot change continuously, so it remains the identity and each $U(t)$ is diagonal. For a supplied time-independent Hermitian $K$ with $U(t)=e^{-itK/\hbar}$, all-time closure is equivalent to diagonal $K$ in the report basis. This is a separate continuous-family consequence, not a conclusion from one Hadamard check.

### Correspondence and disposition

The free-particle example $p(q,\pi)=q$, $F_t(q,\pi)=(q+t\pi/m,\pi)$ fails closure correctly at $t\ne0$. The phase example correctly yields Hadamard probabilities $(\cos^2(\theta/2),\sin^2(\theta/2))$ from $(1,e^{i\theta})/\sqrt2$. The identification $\theta=(S_2-S_1)/\hbar$, exponential, apparatus, and Born rule remain supplied.

Both instantiate one function schema. They do not identify momentum with coherence. This predictive-sufficiency theorem proves neither no-global-joint behavior nor impossibility of richer classical states.

A1 is mathematically eligible. I prefer B4 for the second slot because admissibility blocks a false promotion from algebraic reconstruction to physical realization and supplies a different small verification target.

## A3 — renewed critique and repairs

### The shared core is valid

A3's maps are correctly typed. Its graph theorem is B2's theorem; its binary probability statement is B2's finite-group result at $A=\mathbb Z_2$. Torsion, another tree, and signed lifts do not give hypothesis-preserving counterexamples.

B2's finite-group probability scope is a modest extension, not a different mechanism. Two independently written versions of the argument are not independent formal verification or evidence of a physical principle.

A3 must retain the smaller noisy triangle as well as noisy PR. When all pair probabilities are positive, the support cocycle no longer classifies the marginal problem. The sharp threshold $v=1/3$ makes that boundary quantitative.

### A tree defect is not canonical or automatically minimal

For A3's triangle $b=(0,0,1)$, $T=\{01,12\}$ gives defect $(0,0,1)$. Tree $T'=\{01,02\}$ gives reconstruction $(0,1,1)$ and defect $(0,1,0)$. Vanishing is invariant; the residual vector is not.

A concrete unweighted control strengthens the point. On vertices $0,1,2,3$, use edge order $(01,02,03,12,13)$, star tree $(01,02,03)$, and

$$
b=(1,0,0,0,0).
$$

Tree integration gives $(0,1,0,0)$, so

$$
R_Tb=(1,0,0,1,1).
$$

This changes two edges. The all-zero exact report changes only edge $01$. The original data are not exact, so zero changes cannot suffice. Fresh enumeration over all sixteen assignments confirmed minimum one.

The task is replacement by an exact binary edge report on this graph; the comparison class is all exact reports; the cost is unweighted Hamming changes. Tree repair costs two against optimum one. This refutes least-change interpretations, not A3's stated theorem, and applies equally to B2.

### Obstruction transport needs the right map

A coefficient homomorphism preserves exactness and commutes with cycle sums. It need not reflect obstruction. In $\mathbb Z_4$, triangle labels $(0,0,2)$ have cycle sum $2\ne0$ and no lift. Reduction to $\mathbb Z_2$ yields $(0,0,0)$ and a lift. Injectivity on relevant cycle values is the missing condition.

A3's actual embedding into $\mathbb R/(2\pi\hbar\mathbb Z)$ is injective for $\hbar>0$ and survives. The real-action-to-phase quotient is not injective; the $(0,0,2\pi\hbar)$ control prevents reflection back to real-action potentials.

A3 correctly restricts its claim to endpoint ratios. Nonzero holonomy is compatible with path-dependent transport and a connection. Its triangle is not Bell; its PR four-cycle is not a quantum prediction. Cancellation additionally requires amplitudes and coherent addition.

A3 remains valid. I do not nominate it with B2 because that duplicates the principal theorem. Choosing A3 instead of B2 would be defensible for a binary-only first slice and would not alter the mathematical conclusion.

## Independent proof, replay, and mutations

These are proposed targets, not completed repository declarations.

| Slice | Exact proof obligation | Replay and discriminating control |
|---|---|---|
| B2 binary seed | Triangle Boolean lift iff edge XOR is false | Eight edge tables and eight assignments; ignore-the-chord mutation must fail |
| B2 probability | Specified finite-group tables have a nonnegative normalized real joint iff an assignment exists | Translation joints and independently summed marginals; signed anticorrelation is not a probability joint |
| B2 graph | Tree reconstruction, kernel/image, and fundamental-cycle equivalence over an abelian group | General proof separate from Boolean enumeration; two trees need not have identical defects |
| B4 Bell seed | Deterministic CHSH is $\pm2$; real nonnegative mixtures have score at most $2$ | Sixteen assignments and every noisy-PR marginal; dropping positivity must be detected |
| B4 minimum | $N_*(v)=\max(0,v-1/2)$ for the specified ray over all real extensions | Lower bound and separately checked attainer; all-correlated control defeats general section-optimality claims |
| B4 PSD seed | Rational matrix gives negative quadratic form on $(1,-2)$ | Integer matrix arithmetic; omitting PSD must be caught |
| A1 function | Closure equivalences, uniqueness, and iteration under a section | 324 cases; closed-but-noncommuting control |
| A1 matrix | All-complex-state unitary closure iff monomial | Real and imaginary coherence tests; a real-only checker must fail |

The proposed B2 TriLift and tri_lift_iff_cycle statements are suitable finite starting points. A1 needs the corrected parentheses. B4 requires separate finite sign and real nonnegative finite-sum lemmas. Rational replay cannot replace a real-probability theorem.

The general graph proof, unitary classification, convex attainment argument, quotient/exponential correspondence, and optional exact $\sqrt2$ realization remain separate formal obligations. No Lean target was compiled and no Rust target was executed.

The supplied names ProjectionObstruction.Factorization.retract_idempotent and leftover_with_still_picture refer to the brief's Boolean model. They do not discharge these obligations. I did not inspect those declarations or TFQ-0607. Actual axiom dependencies remain uninspected. The orchestrator should print and report axioms for each accepted theorem and distinguish supplied interfaces from proved constructions. I claim neither an axiom-free nor a sorry-free compiled result.

### Fresh execution ledger and preserved failures

| Check | Observed result |
|---|---|
| A1 closure | 324 cases; 180 closed, 144 nonclosed; unique factor for every closed case |
| Closure versus commutation | 72 commuting; 108 closed but noncommuting |
| Binary triangles | Four tables with two lifts each; four with none |
| Noisy triangle | Normalization, single means, all pair marginals, negative mass at $v=0,1/3,1/2,1$ |
| Bell extensions | Deterministic scores, normalization, moments, all context marginals, negative mass at $v=0,1/2,3/4,1$ |
| Negative section, feasible target | Section negative mass $3/8$; positive alternative with identical moments |
| Bell characters | Gram matrix $16I_9$ |
| Qubit | Determinant $-1/4$; quadratic form $-1$ |
| Tree repair | Tree cost two; exhaustive minimum one |

The first fresh check stopped at line 7 before any mathematical result. PowerShell parsed unparenthesized bitwise array elements as an operation on System.Object[], which lacked the op_BitwiseAnd method. Those script bytes are preserved as [action-debate-r3-b.exact-checks.attempt1.ps1](C:/Users/a343o/.codex/visualizations/2026/11/13/01a1d2e6-b563-7702-a46c-de8f0374a41c/action-debate-r3-b.exact-checks.attempt1.ps1). I parenthesized the elements and reran. The corrected script exited zero. No result is attributed to the failed attempt.

Two artifact-write attempts also failed before creating an answer: first a JavaScript parser error from unescaped Markdown backticks, then Windows process creation error 206 because a single write command exceeded the command-length limit. The answer was subsequently written in bounded chunks. These are transport failures, not mathematical evidence. A subsequent metadata-inspection command failed to parse because a foreach statement was piped directly; it changed no file bytes. Collecting that output before piping repaired the inspection. The earlier round-two formatter failure remains in the prompt; no result here depends on its suppressed output.

The script checks exact finite instances and attainers. It does not verify the general affine theorem, arbitrary real-weight inequalities, compactness, continuous-family results, or complete matrix/phase correspondences. Those have displayed arguments and remain pending formal verification.

## Failed attacks, unresolved questions, and ranking

The dispositions are explicit:

- Torsion and another tree do not defeat the graph theorem.
- Signed lifts do not defeat positive-joint obstruction; they expose its positivity hypothesis.
- Noisy triangle and PR tables defeat support-only classification of arbitrary probability tables.
- Retaining path transport changes the task rather than contradicting endpoint-ratio obstruction.
- Negative selected sections do not prove infeasibility; a positive alternative can exist.
- Nonlinear feasibility functions do not contradict the affine impossibility theorem.
- Complex freedom does not repair qubit reports $(1,1)$.
- Real-only preparations do not refute the all-complex-state monomial theorem.
- Closure does not imply representative commutation or follow from closure of one sampled iterate.
- Tree reconstruction is not automatically minimum repair.
- None of these results selects exponentiation, $\hbar$, the Born rule, a path measure, quantum realizability of PR, a spacetime metric, or a clock law.

No hypothesis-preserving counterexample to the four selected core finite propositions was found. Remaining disagreement concerns research priority and the amount of external interpretation required.

First, B2 supplies an exact coefficient map for a restricted obstruction, not a theorem placing generic mechanics and quantum contextuality in one class. B4 supplies admissibility and a cone-preserving diagonal correspondence while distinguishing the qubit common-state problem. The broader physical program remains open.

Second, A1 is the cleanest dynamic-closure theorem. I allocate the second slot to B4 because admissibility directly blocks promotion from a canonical algebraic lift to a physical realization. That is a ranking judgment, not a rejection of A1.

Third, binary seeds are small and independently replayable. Arbitrary finite groups, real convex minimization, the matrix classification, and continuous phase maps require further proofs. Binary compilation must not be reported as completing those extensions.

**Rank 1 — B2.** Exact solvability, a specific map preserving and reflecting the binary obstruction into endpoint phases, and a separately stated positive-joint equivalence provide the most precise correspondence. A3 is equivalent on the binary core. I retain B2's finite-group formulation and accepted noisy-triangle control rather than nominate one theorem twice.

**Rank 2 — B4.** Its affine impossibility theorem survives. The strongest attack yields a sound whole-fiber feasibility repair. Bell and qubit examples separate algebraic, probabilistic, and PSD feasibility with exact witnesses. The noisy-PR optimum is confined to its stated comparison class. This is a necessary negative control, not an action-to-physics derivation.

NOMINATE: B2, B4
