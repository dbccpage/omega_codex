# Finite dynamics and action: path sums, unitary steps and classical action waves

Draft for the author's review.

Each claim carries one tag.

- **Derived**: proved. Either checked by a proof checker, or a hand proof, and the text says which.
- **Witnessed**: checked by exact rational or symbolic computation on the cases named. It is not a proof of the general statement.
- **Supplied**: an assumption, a hypothesis or a source's own claim. It is used, not established.
- **Refuted**: a printed claim shown false by an explicit counterexample, which is itself Derived or Witnessed.
- **Open**: not proved, not computed, or not yet written.

The companion page lists, for every claim, the record that governs its status, the proof or computation behind it, and how to rerun it. This page names no file.

## Abstract

On a finite set of states, dynamics can be written down without any continuum. A path sum over a time-sliced graph with weights in a commutative semiring is a finite computation. A rational Cayley step with a skew generator $J$ preserves the squared norm exactly, while the first-order Euler step adds $t^2\|Jx\|^2$ to the squared norm of $x$, a factor $1 + t^2$ only for the normalised planar generator; the condition $J^2 = -I$ alone is not enough. A rational rotation can have infinite order, and the $(3/5, 4/5)$ rotation has no rational half step, so no rational one-parameter group passes through it. Over the reals continuous flows through it exist, but one for each choice of angle, so the finite step neither forces nor selects one. Continuous time, the exponential of a generator and the Stone theorem are therefore supplied, not obtained. Action enters the same way: every path sum here takes declared weights as input; where the weights come from an action, both the discrete Lagrangian and the map from action to amplitude are declared, and no step of this account produces either from something more basic. Two published programmes that start from classical action are then checked against one exact identity. For Lohmiller and Slotine (2026), a wave built from a classical action and its transported density fails the Schrödinger equation by exactly $-Q\psi$, where $Q$ is the quantum potential, so a branch is exact if and only if its amplitude is harmonic; their printed Lemma 3.1 is refuted by two counterexamples. For Barbour and Smolin (1992) and Smolin (2015), the variation of the Fisher term is exactly $Q$, so the large-$N$ variety supplies the term the classical construction drops; the passage from the finite variety to that term rests on ten named admissions, none paid. The account covers 70 records. Eleven are checked by a proof checker, one has a hand proof, eighteen are exact computations, sixteen are open, and the rest are supplied structure, conditional results, refuted source claims and source records. The open ones are listed at the end.

## 1. Scope and counting

The account covers two groups of records: finite dynamics (24 records) and the interface to the continuum (46 records). The second group holds the classical-action and variety work, together with an inventory of the continuum structure that no finite record supplies.

| Tag | Count | What the records hold |
| --- | ---: | --- |
| Derived, proof checker | 11 | Exact identities and counterexamples over rings and finite tables |
| Derived, hand proof | 1 | The trace obstruction to a finite canonical commutator |
| Witnessed | 18 | Exact computations on named cases |
| Supplied, as imports | 7 | Continuous time, the continuum lifts, the decoherence functional, collapse and the Born rule as two sources use them, the action principle of the variety programme |
| Supplied, as conditional results | 4 | Results that hold under hypotheses no record discharges |
| Supplied, as source records | 8 | What a source states, recorded without a status of its own |
| Refuted | 5 | Printed claims of one source |
| Open | 16 | Listed in section 10 |

For this draft the proof checker was rerun on the eight self-contained modules behind sections 3, 4, 6, 7 and 8 that need no external library. All eight check with no errors, no gaps and no added axioms beyond the three standard ones. The remaining Derived results rest on modules that need a larger library and were not rerun here. The companion says which is which.

## 2. Definitions used throughout

A **finite system** is a finite set of states with a declared table of amplitudes or weights. A **step** is a square matrix acting on that table. A **time-sliced graph** has its vertices sorted into layers $0, 1, \dots, n$, with edges only from layer $k$ to layer $k+1$. A **history** is a path from layer $0$ to layer $n$. Its **weight** is the product of its edge weights, taken in a commutative semiring.

The **classical-action wave** of section 7 is $\psi = a\,E$ with $a = \sqrt{\rho}$ and $E = e^{i\varphi/\hbar}$. Its residuals are

- $H = \partial_t\varphi + \tfrac{1}{2m}|\nabla\varphi|^2 + V$ (Hamilton–Jacobi),
- $C = \partial_t\rho + \nabla\cdot(\rho\nabla\varphi/m)$ (continuity),
- $S[\psi] = i\hbar\,\partial_t\psi + \tfrac{\hbar^2}{2m}\Delta\psi - V\psi$ (Schrödinger),

and the **quantum potential** is $Q = -\tfrac{\hbar^2}{2m}\,\Delta a / a$.

The proof checker works with a commutative ring with derivations, supplied inverses and a supplied derivative law for the phase factor. It does not construct real functions or solve differential equations. Reading its statements as statements about functions uses ordinary calculus. This reading is **Supplied** throughout.

## 3. Path sums on finite graphs

**3.1 Graded path sum.** On a time-sliced graph with weights in a commutative semiring, the product of the layer-to-layer transfer matrices equals the sum, over histories, of the history weights. Each history crosses each intermediate layer exactly once, so the expansion counts it once. No inner product, metric or generator is used. **Witnessed** by exact enumeration on two-state systems at the retained lengths, length zero included. The general identity is ordinary distributivity, but no record states its proof for every finite graph. That bridge, and any transport to a selected physical dynamics, stay **Open** under this record. The time slicing, the semiring and the finiteness of the fibres are **Supplied**.

**3.2 Why the grading is needed.** Take three vertices $0, 1, 2$ with a direct edge $0 \to 2$ of weight $d$ and a two-step route $0 \to 1 \to 2$ of weights $a$ and $b$. Let $A$ be the weighted adjacency matrix and $Z = I + A + A^2$ the sum over all paths. Then $Z_{20} = d + ab$, but $(Z^2)_{20} = 2d + 3ab$: squaring the ungraded sum splits a history at every vertex it passes, so it counts the direct edge twice and the two-step route three times. **Witnessed** on the actual arrays, with pure and mixed-length controls. The record keeps a limit on itself: grading is one sufficient way to count each history once, not the only one.

**3.3 Interference and its absence.** Two routes from one vertex to another with weights $a \cdot 1$ and $(-a) \cdot 1$ give total amplitude $0$; with $a \cdot 1$ twice, the squared total is $4a^2$, not the $2a^2$ of the two separate routes. **Derived**, proof checker, for all rational $a$. The $2 \times 2$ integer matrix with rows $(1, 1)$ and $(1, -1)$ squares to a matrix with off-diagonal entry $0$, while the all-ones matrix squares to off-diagonal entry $2$: signed weights cancel, nonnegative weights cannot. **Derived**, proof checker. For two paths with amplitudes $p$ and $q$, the squared total minus the sum of squares is the cross term $2pq$. **Witnessed**, with cancellation and rational controls.

**3.4 The Feynman form, finitely.** Given a finite partition of time, a finite state set, fixed end points and declared edge weights, the weighted sum over histories is a finite computation. **Witnessed**. A discrete Lagrangian does not by itself give the weights. Two further steps are needed and both are **Supplied**: an action $S[\gamma] = \sum_k L_k(\gamma)$ summed along each history, and an action-to-amplitude map such as $w(\gamma) = e^{iS[\gamma]/\hbar}$, which brings in a coefficient field with phases and a scale $\hbar$. A general commutative semiring supplies neither. So the combinatorial path sum of section 3.1 is Witnessed, while the physically selected Feynman amplitude rests on the supplied Lagrangian, the supplied phase map and the supplied time slicing.

**3.5 No limit from bookkeeping.** Restriction maps between successive refinements compose, and the declared states are compatible under them. The retained separations show that this bookkeeping gives no convergence bound. If compatible refinements and a convergence certificate are supplied, a limit object is defined; none is supplied. **Witnessed**. The record adds that this example does not refute a correctly hypothesized convergence theorem.

**3.6 Finite instruments and channels.** On the directed path $0 \to 1 \to 2$ with weights $a$ and $b$, the length-one sum from $0$ to $2$ is $0$ and the length-two sum is $ab$. The sector mask $(w_0, w_1) \mapsto (0, w_1)$ is idempotent and keeps the second coordinate. A two-outcome projective instrument preserves trace and is idempotent. An exact two-branch bit-flip channel preserves trace. **Derived**, proof checker, for these cases. A general instrument, a general path sum and a general exact channel are not proved; a numerical trace check at a fixed tolerance is a diagnostic only and is refused as an exact channel.

## 4. Unitary steps

**4.1 Cayley against Euler.** For every rational $t$,
$$(1 - t^2)^2 + (2t)^2 = (1 + t^2)^2,$$
so for the planar generator $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ the Cayley step $U = (I + tJ)(I - tJ)^{-1} = \tfrac{1}{1 + t^2}\begin{pmatrix} 1 - t^2 & -2t \\ 2t & 1 - t^2 \end{pmatrix}$ is orthogonal with determinant $1$ and preserves the squared norm of every rational vector, while the first-order Euler step $I + tJ$ multiplies every squared norm by $1 + t^2$, an inflation of $t^2 > 0$ for $t \neq 0$ (of $4$ at $t = 2$). **Derived**, proof checker, for this $J$. For a general skew $J$ the Euler increment is $\|(I + tJ)x\|^2 - \|x\|^2 = t^2\|Jx\|^2$, which is $t^2\|x\|^2$ only when $\|Jx\| = \|x\|$. The scaled generator $2J$ is still skew, its Cayley step is still orthogonal, and its Euler step multiplies every squared norm by $1 + 4t^2$ (at $t = 1$ it sends $e_1$ to $(1, 2)$, squared norm $5$). **Witnessed** by exact computation.

The condition $J^2 = -I$ alone is not enough. For $J = \begin{pmatrix} 1 & -2 \\ 1 & -1 \end{pmatrix}$ one has $J^2 = -I$ and $(I - J)^{-1} = (I + J)/2$, so the Cayley step at $t = 1$ is $(I + J)^2/2 = J$, and it sends $e_1$ (squared norm $1$) to $(1, 1)$ (squared norm $2$); the Euler step $I + J$ sends $e_1$ to squared norm $5$, not $2$. **Witnessed** by exact computation. What norm preservation needs is a skew generator, $J^\dagger = -J$ (for real matrices $J^T = -J$): then $(I - tJ)^\dagger = I + tJ$, the two factors commute, and $U^\dagger U = I$. That general statement is the standard Cayley argument; no record here checks it beyond the planar case, so it is **Supplied**. A skew generator conserves the squared Euclidean norm at every instant, while the same table under a stochastic rule loses mass. **Derived**, proof checker, on integer coordinates; **Witnessed** for a full Gaussian example together with the exact Euler drift.

**4.2 Finite or infinite order.** For a declared finite unitary step, whether some power returns to the identity is decided by its cyclotomic characteristic factors. **Witnessed** by replay on declared steps. The rotation with cosine $3/5$ and sine $4/5$ has infinite order: no power of it is the identity. **Derived**, proof checker.

**4.3 No half step, hence no rational flow.** The rotation $R$ with cosine $3/5$ and sine $4/5$ has no square root among rational $2 \times 2$ matrices. A half step would need the half-angle cosine $\sqrt{4/5}$, and $5a^2 = 4b^2$ has no solution in nonzero integers. A rational one-parameter group would supply roots of every order, so no group of invertible rational $2 \times 2$ matrices indexed by the rationals has $R$ as its unit step. Where a half step exists, it is not unique: if $V^2 = U$ with $V \neq 0$, then $(-V)^2 = U$ too. The two-state toggle has no square root as a map on two states. **Derived**, proof checker. Over the Gaussian rationals or larger number fields the question is **Open**. This obstruction is narrower than it may look. Over the reals a continuous flow through $R$ exists: with $\cos\theta = 3/5$ and $\sin\theta = 4/5$, the rotations $U(t)$ by angle $t\theta$ form a one-parameter group with $U(1) = R$. But $\theta + 2\pi k$ works for every integer $k$, so the finite step does not select the flow, and no flow of this kind stays rational. What fails is that the finite rational data force or uniquely determine a continuous interpolation, not that one exists.

**4.4 Continuous time is supplied.** The one-parameter family $T(t) = e^{tH}$, the generator $H = \log T$, strong continuity and the Stone theorem need real or complex time, convergence and a choice of logarithm branch. Complex interpolants of a finite step are not unique, because the matrix logarithm has branches. None of this is constructed from the finite steps. **Supplied**. The non-uniqueness is **Witnessed** on two explicit matrices. A causal order between events is also **Supplied**: a finite number field carries no relation between events.

**4.5 No finite canonical commutator.** In nonzero finite dimension $n$ over a field where $n \neq 0$, trace cyclicity gives $\operatorname{tr}[A, B] = 0$ while $\operatorname{tr}(\lambda I) = n\lambda$. So $[A, B] = \lambda I$ forces $\lambda = 0$, and $[X, P] = i\hbar I$ has no finite-dimensional representation. **Derived**, by hand. The proof checker covers the $2 \times 2$ case over the integers and rationals; a $3 \times 3$ case over $\mathbb{Q}(\zeta_{24})$ is **Witnessed**.

**4.6 Every symmetry-respecting derivation is a commutator.** Every linear derivation of the full matrix algebra $M_d(\mathbb{Q}(i))$, $d \geq 1$, that respects the adjoint has the form $\delta(A) = -i[H, A]$ for a Hermitian $H$, unique up to adding a rational multiple of the identity. The argument: set $S = \sum_j \delta(E_{j1})E_{1j}$; the Leibniz rule gives $[S, E_{ab}] = \delta(E_{ab})$; adjoint preservation makes $S + S^\dagger$ central, so replace $S$ by its anti-Hermitian part and take $H = iS$. **Supplied** as a conditional result: the hypotheses are supplied, and the hand argument awaits independent review. The Leibniz identity, the scalar shift and $\operatorname{tr}[H, A] = 0$ are **Derived** by the proof checker for $2 \times 2$ rational matrices. The result gives a generator, not a time parameter or a flow.

**4.7 The classical counterpart.** On a simply connected domain of coordinates $(q, p)$ with $\omega = dq \wedge dp$, a continuously differentiable area-preserving vector field $(u, v)$ has a Hamiltonian $H$ with $\dot q = H_p$, $\dot p = -H_q$: area preservation makes $u\,dp - v\,dq$ closed, and simple connectivity makes it exact. For $H = p^2/2$ the translation charge $p$ is conserved. **Supplied** as a conditional result: coordinates, regularity and the topology of the domain are supplied, and the hand argument awaits review. The free shear $(q, p) \mapsto (q + tp, p)$ has determinant $1$, preserves the symplectic form and conserves $p$ and $p^2/2$. **Derived**, proof checker, over the rationals.

**4.8 Finite pictures and relations.** On a declared two-state system, the expectation computed by moving the state and the one computed by moving the observable agree. **Witnessed**. Gaussian-integer matrices $L_1, L_2, L_3$ satisfy $[L_i, L_j] = 2ir\,L_k$ cyclically at the retained scales, and the declared coordinate projectors are idempotent. **Witnessed**. No dynamics is selected by these relations; the unitary family, the generator and the complex entries are **Supplied**.

## 5. Records, histories and branches

**5.1 Decoherence functional.** The matrix $D_{jk} = \operatorname{Tr}(C_j \rho C_k^\dagger)$ over histories is **Supplied**, with no bridge from the finite path sums. Two different normalisations must be kept apart. Positivity of $D$ follows when $\rho \geq 0$. The diagonal weight $\operatorname{Tr} D = \sum_j \operatorname{Tr}(C_j \rho C_j^\dagger)$ equals $\operatorname{Tr}\rho = 1$ when $\sum_j C_j^\dagger C_j = I$. The total history weight $\sum_{j,k} D_{jk} = \operatorname{Tr}\big((\sum_j C_j)\rho(\sum_k C_k)^\dagger\big)$ equals $1$ when $\sum_j C_j = I$. Neither condition gives the other: with $C_1 = C_2 = \tfrac12 I$ and $\operatorname{Tr}\rho = 1$, $\sum_j C_j = I$ and the total weight is $1$, but every entry of $D$ is $\tfrac14$ and $\operatorname{Tr} D = \tfrac12$. **Witnessed** by exact computation. Which completeness condition holds is part of what is supplied; the records do not choose one. For a symmetric $D = (d_{11}, d_{12}, d_{22})$ with integer entries, the total weight minus the diagonal weight is $2d_{12}$, which is exactly the gap between the two normalisations above. **Derived**, proof checker. The descent of the phase class to a cohomology class for a declared $U(1)$ cocycle is **Open**.

**5.2 Branch counting needs rational weights.** Equal-weight counting in a forking tree reproduces a list of weights $w_j$ by a finite fine-graining $m_j / N$ if and only if every $w_j$ is rational. For the weights $(5 \pm \sqrt{5})/10$, roots of $5x^2 - 5x + 1$, no such $N$ exists. **Witnessed**. The proof checker covers the two-outcome rational case and the rational-root test for this polynomial; the many-outcome equivalence is not formalised. The forking tree and the counting rule are **Supplied**.

**5.3 Signs depend on the embedding.** In a quadratic number field, whether a Gram or conjugate coefficient is positive depends on which real embedding is chosen; a mixed-signature control shows a sign flip under conjugation, and a false root is rejected. **Witnessed**. A declared numerical evaluation is not an embedding.

**5.4 Empty slots.** Selection of one definite outcome and selection of a pointer basis are each reserved slots with no declared mechanism. Both are **Open** (section 10). Reserved slots for a unitary finite shadow, a Hamiltonian generator, a Dirac equation, a spinor structure, a Copenhagen reading and five further numbered slots hold no claim. Their only content is a rational Cayley shadow and a two-dimensional Clifford relation, checked by the proof checker; everything else in them is **Supplied** as conditional on a unitary group, a generator and spinors. The continuous Schrödinger equation on an $L^2$ completion, a continuous gauge group, Minkowski causal order and the Kraus form are **Supplied** as external lifts.

## 6. Where action enters

**6.1 Action is supplied.** Every finite path sum in section 3 takes declared edge weights as input, and where those weights come from an action, both the discrete Lagrangian and the action-to-amplitude map are declared too (section 3.4). The finite cost used elsewhere in this account is the minimum of a convex function, not a stationary point. The one finite cost these records use is the minimum of a convex function, not a stationary point. No record obtains the action from a more basic datum. **Supplied**.

**6.2 Action as variety.** Barbour and Smolin (1992) take $N$ elements with no coordinates, each with a view of the others, define the variety as a sum over pairs of the differences between views, and posit that the action is the variety and that the state maximises it at fixed $N$. On a finite set of states a maximum always exists, so the principle needs no derivative and no limit. What it needs is the choice of variety, and the paper gives several inequivalent ones (its eqs. 1, 5, 6, 7) with no rule selecting one. **Supplied**.

**6.3 The graph model.** For a connected graph on $N$ points, let $K_{ij}$ be the least radius at which the marked neighbourhoods of $i$ and $j$ stop being isomorphic, $R_i = \max_{j \neq i} K_{ij}$ and $V' = \sum_i 1/R_i$. A graph is Leibnizian if every $K_{ij}$ is defined.

- For every $N$, a connected graph is Leibnizian if and only if its only automorphism is the identity. **Derived**, proof checker.
- No connected graph on 2, 3 or 4 points is Leibnizian. **Derived**, proof checker, by a kernel-evaluated search with a soundness theorem; a six-point Leibnizian graph is exhibited so the definitions are not empty.
- No connected Leibnizian graph exists for $2 \le N \le 5$. At $N = 6$ there are 8 up to isomorphism, with $V'$ equal to $4$ once, $5$ six times and $6$ once; the bound $V' = N$ is reached by one graph, so maximal variety selects a unique graph there. **Witnessed**, exhaustively.
- At $N = 7$: 2,097,152 labelled graphs, 1,866,256 connected, 725,760 connected and Leibnizian (144 up to isomorphism), each with trivial automorphism group; the largest $V'$ is $7$, reached by 25 of the 144. **Witnessed**, exhaustively, in exact arithmetic.

**6.4 What the variety programme leaves open.** Real positions and angles in its model of points with real coordinates in two dimensions, a time continuum and a kinetic energy for its continuum actions, the thermodynamic limit, and the use of these systems as non-local hidden-variable models of quantum mechanics are all conjectures in the source, which calls its results preliminary. **Open** (section 10).

## 7. Classical action waves

**7.1 One identity.** With the notation of section 2,
$$a\,S[aE] = E\left(\tfrac{i\hbar}{2}C - a^2 H + \tfrac{\hbar^2}{2m}\,a\,\Delta a\right).$$
Nothing is dropped, and neither $H = 0$ nor $C = 0$ is assumed. **Derived**, proof checker, in one and three dimensions with constant scalar mass.

**7.2 Exact if and only if harmonic.** If $H = 0$, $C = 0$, and $a$, $E$, $\hbar$ and $m$ are invertible, then $aE$ solves the Schrödinger equation if and only if $\Delta a = 0$. Equivalently, the residual of a classical branch is exactly $-Q\psi$. **Derived**, proof checker.

**7.3 Sums of branches.** The residual is additive over finite sums, so a finite sum of branches is exact if and only if the branch residuals sum to zero. Exact branches give an exact sum, but not conversely: with $V = 0$ and $\varphi = 0$, the amplitudes $2 + \cos x$ and $2 - \cos x$ each satisfy both classical equations, their residuals are $\mp\tfrac{\hbar^2}{2m}\cos x$, and their sum is the exact constant wave $4$. **Derived**, proof checker.

**7.4 The source.** Lohmiller and Slotine (Proc. R. Soc. A 482: 20250413, 2026) state that summing $\sqrt{\rho_j}\,e^{i\varphi_j/\hbar}$ over the branches of a multi-valued classical action solves the Schrödinger equation exactly (Lemma 3.1, Theorem 3.2), that collapse is a classical density update (Lemma 3.3), that the construction extends to the Klein–Gordon, Pauli, Dirac and Maxwell equations, and that a classical spinor detector pair gives the correlation $-\mathbf{n}_1 \cdot \mathbf{n}_2$. **Supplied** (source record).

**7.5 Lemma 3.1 as printed is refuted.** Two counterexamples, both satisfying the classical equations the lemma assumes:

1. $V = 0$, momentum $0$, and the normalised Gaussian ensemble $\rho_0 = e^{-x^2/2\sigma^2}/(\sigma\sqrt{2\pi})$. With $\varphi = 0$ and $\rho = \rho_0$ both classical residuals vanish, but the Schrödinger residual of $\sqrt{\rho}$ is $\tfrac{\hbar^2}{8m\sigma^4}(x^2 - 2\sigma^2)(2\pi\sigma^2)^{-1/4}e^{-x^2/4\sigma^2} \neq 0$. The exact free solution spreads, with $|\psi(0, t)|^2 = (2\pi\sigma^2)^{-1/2}(1 + \hbar^2 t^2/4m^2\sigma^4)^{-1/2}$, while the construction keeps $(2\pi\sigma^2)^{-1/2}$.
2. From constant amplitude and zero phase: with $c = 3\lambda/2m$, $a = 1/(1 + cxt^2)$, $\varphi = \lambda t x^3$ and $V = -\lambda x^3 - 9\lambda^2 t^2 x^4/2m$, both classical equations hold where $1 + cxt^2 > 0$, $a(x, 0) = 1$, $\varphi(x, 0) = 0$, and the residual is $\hbar^2 c^2 t^4 / (m(1 + cxt^2)^3)$ times the phase ($18/125$ at $x = t = m = \hbar = \lambda = 1$).

**Refuted**. Both are **Derived** by the proof checker as ring statements, and **Witnessed** by exact symbolic computation. This does not decide Theorem 3.2: the source's branch construction integrates point-source kernels against initial data, and these data are not shown to be admitted branches of it.

**7.6 The source's worked examples.** The branches $a = t^{-1/2}$, $\varphi = mx^2/2t$ (free, one dimension); $a = 1/r$, $\varphi = pr - p^2t/2m$ (stationary outgoing, three dimensions); constant-amplitude free phases; $a = (\sin\omega t)^{-1/2}$, $\varphi = \tfrac{m\omega}{2}x^2\cot\omega t$ (oscillator); and $a = 1/t$, $\varphi = mr^2/2t$ (free kernel, two dimensions) all have harmonic amplitude and zero residual. The stationary outgoing two-dimensional branch $a = r^{-1/2}$ satisfies both classical equations but is not exact. **Witnessed**, symbolically, and again by an independent exact engine over Laurent polynomials with rational coefficients, which reports a resource limit or overflow as no verdict.

**7.7 Further printed claims.**

- The step-potential matching conditions of Example 3.8 have no solution with $\rho_0 > 0$; the textbook transmitted and reflected densities violate them; the final wave is quoted, not derived. **Refuted**, Witnessed.
- In the infinite-well example (Example 3.7), equal constant amplitudes on the four reflection branches give $4\cos(\pi k x/L)\cos(\pi k x_0/L)$, which does not vanish at the walls; the printed $\sin \cdot \sin$ needs a factor $-1$ per reflection, a boundary condition the source does not state. **Refuted**, Witnessed.
- The exponential chain rule claimed for quaternion actions fails for $A(s) = \tfrac{\pi}{2}(\cos s\,\mathbf{i} + \sin s\,\mathbf{j})$: the derivative of $e^{A(s)}$ is $-\sin s\,\mathbf{i} + \cos s\,\mathbf{j}$, while $A'(s)e^{A(s)} = -\tfrac{\pi}{2}\mathbf{k}$. It holds when the action commutes with its derivative, as in the fixed-direction case the source uses later. **Refuted**, Witnessed.
- Any model whose two local readouts are numbers in $[-1, 1]$, fixed by the local setting and a shared variable with a nonnegative distribution, has $|\mathrm{CHSH}| \le 2$, while $-\mathbf{n}_1 \cdot \mathbf{n}_2$ reaches $2\sqrt{2}$. The source's detector returns a spinor, and its correlation is an inner product of readouts, not an average of products of local outcomes, so it is not a local model of the $\pm 1$ records experiments report. **Refuted**; the bound is **Derived** by the proof checker.
- Collapse as a density update replaces the density by a point mass at the recorded value; this is assumed, not obtained from the classical equations. The Born rule is kept as a postulate. Both **Supplied**.

**7.8 The published exchange.** A comment (Vattay, 2026) says the derivation omits the quantum potential; the authors reply that the vanishing term is claimed for the density propagated by a point-source kernel and that harmonicity is assumed, possibly after a time rescaling; a further reply and a follow-up paper (Lohmiller and Slotine, arXiv:2609.14480 v2) restate the harmonic requirement and replace the Hamilton–Jacobi equation by one with an added second-derivative term. Neither side's assertions are adopted. **Supplied** (source record). What follows from section 7.2 is narrower: a branch that satisfies the classical equations in the original variables is exact if and only if its amplitude is harmonic, and the exact oscillator ground state, with $H + Q = 0$ and $H, Q \neq 0$, shows that a general mapped eigenwave need not be such a branch (a direct calculation, recorded with open item 10).

## 8. The Fisher term and the quantum potential

**8.1 The source.** Smolin (2015) takes $N$ copies of a system with configurations in $\mathbb{R}^d$, defines a variety from the views of each copy by the others, posits the potential $U_V = -\tfrac{\hbar^2}{8m}V$, and states that as $N \to \infty$ the variety becomes $\tfrac{\hbar^2}{8m}\int \rho\,|\nabla\rho/\rho|^2$ plus $O(N^{-2/d})$, whose variation is the quantum potential, so that the Hamilton–Jacobi and continuity equations become the real and imaginary parts of the Schrödinger equation. **Supplied** (source record).

**8.2 The variation of the Fisher term is $Q$.** In a commutative ring with derivations, with $\rho = a^2$, $a$ invertible and $k$ constant, the Euler–Lagrange expression of $k\,(D\rho)^2/\rho$, summed over one, two or three derivations, equals $-4k\,\Delta a / a$. **Derived**, proof checker. With $k = \hbar^2/8m$ this reads $-\tfrac{\hbar^2}{2m}\Delta\sqrt\rho/\sqrt\rho = Q$; that last reading needs $1/2$, which the ring does not assume, and is ordinary arithmetic over the reals. The same coefficient check in one, two and three dimensions is **Witnessed** symbolically.

**8.3 Put $Q$ back and the wave is exact.** In the same setting, with $8k = \hbar^2/m$: if the Hamilton–Jacobi residual with $Q$ added vanishes and the continuity residual vanishes, the Schrödinger residual of $aE$ is zero; if instead the classical equations hold, the doubled residual is $-2$ times that Euler–Lagrange expression times $aE$, which is $S[\psi] = -Q\psi$. **Derived**, proof checker, in one and three dimensions. The two-dimensional statement is not written.

So the two programmes meet at one term. The classical-action construction sets $Q$ to zero by assuming $\Delta\sqrt\rho = 0$. The variety programme produces $Q$ as the limit of a finite sum. In the first, nothing pays for the term; in the second, the limit that would pay for it is not taken.

**8.4 The finite variety computed exactly.** For $N$ points on a line with rational coordinates, the variety of Smolin's eq. 9 was computed in exact arithmetic under the three readings the source leaves open for the inner sum and three cutoff settings (six distinct cases).

- For $N = 1$ the variety is $0$. For $N = 2$ it is $0$ under the reading of the source's eq. 12, so the sentence that a single pair has no quantum potential holds there; under the other two readings it is $1/(2D^2)$ at distance $D$ below the cutoff, so it does not.
- For $N = 3$ the variety varies with the positions in every case.
- With no cutoff, it equals $4(N - 2)/N^3$ (or $4(N - 1)/N^3$ under the other readings) times $\sum_{i < j} 1/D_{ij}^2$, by a three-point cancellation. These are hand identities, checked exactly on random rational configurations for $N = 2, \dots, 14$ and on the uniform family for $N \le 24$ and $N = 32, 64, 100, 200$.
- For a uniform family and for the quantiles of $\rho = 1/(2\sqrt{x})$ on $[1, 4]$ (Fisher integral $7/96$), at $N = 8, 16, \dots, 512$ and three cutoff scalings, the variety increases strictly at every step in all 30 series, and its distance from the leading terms of the source's eq. 30 is larger at $N = 512$ than at $N = 8$. With the normalising constant independent of $N$, no tabulated series approaches that bracket.

**Witnessed**.

**8.5 What the limit admits.** The passage from the finite variety to the Fisher term uses ten admissions: configurations in $\mathbb{R}^d$; sums over copies becoming integrals against a density; a density smooth enough for a second-order Taylor expansion; a short-distance cutoff from nearest-neighbour spacing; $N \to \infty$ with a scaled cutoff held fixed; dropped total derivatives and $O(N^{-2/d})$ terms; four adjustable normalisations; the constant fixed so that the prefactor is $\hbar^2/8m$; a phase bridge (a continuous phase through the $N$ phases, a branch of the logarithm on each region, integer winding around every loop, and exclusion of the zeros of $\rho$ where the momentum is undefined); and convergence of one copy's density to the ensemble density, which the source says has not been shown. No error bound is given for any step. **Open** (section 10). The identification of the ensemble density with a probability density, and $|\Psi|^2 = \rho$ by definition, are **Supplied**: the Born rule is not derived there either.

## 9. What a continuum would still need

A group of records inventories continuum structure that no finite record supplies. Each says what is finite and what is not.

- Finite cochain complexes may be named. Topology, limits, completeness, smoothness, transport, coefficient choice and physical reading stay open. **Open**, with one **Supplied** source record restating it.
- A Pontryagin dual of a free integer group, a Haar coordinate and $\pi$ as a normalisation are parked as named structure, not derived. **Supplied** (source record).
- Five refusals: $\pi$ is not obtained from an exact rational remainder; a circle group is not obtained from $\ell^1$ mass; the dual of a finite cyclic group is that cyclic group, not a circle; free integers are not forced by a remainder at $N = 3$; Haar uniqueness does not select the factor $2\pi$. **Open**: a derived circle gauge group.
- Cyclic inclusion and separating character sums are finite and checked within a declared budget. Polynomial density, metric completion, semantic normal forms, general chain maps and a specific interacting theory are not. **Open**.
- A normalised Haar measure is imported and an injective cyclic inclusion is stated; the dyadic direct limit is not claimed to equal the completed circle. **Open**.
- An exact rational extrapolation from declared finite lengths returns a proxy for an infinite-volume number with a spread; without a supplied remainder certificate it is uncertified. A rational enclosure of one parameter at a declared size is not a physical constant. **Supplied** (source records).
- Loss ledgers valued in the natural numbers add associatively; a floating-point version tests one exactly representable triple; the two are different objects and neither checks the other. **Open**: transport into a smooth frame.

None of these records supplies a continuum limit.

## 10. What is open

Sixteen records are open.

1. Selection of one definite outcome: no declared mechanism.
2. Selection of a pointer basis: no declared mechanism.
3. A continuum limit for finite cochain complexes: topology, limits, completeness, smoothness, transport, coefficients and physical reading.
4. A derived circle gauge group, against the five refusals of section 9.
5. Polynomial density, metric completion, normal forms, general chain maps and an interacting theory.
6. Metric completion of the cyclic inclusion to the circle, and its classification.
7. Transport of loss ledgers into a smooth frame.
8. The relativistic constructions of the classical-action source (Klein–Gordon, Pauli, Dirac, Maxwell): a residual identity, hypotheses and an exactness test for each equation.
9. Whether periodic-branch quantization alone gives the oscillator spectrum $\hbar\omega(k + N/2)$ and the hydrogen spectrum; a planning review found factor discrepancies in the source's hydrogen steps that are not yet rechecked.
10. The class of potentials with exact classical kernels, and the fixed-energy operator equivalence the source uses, with its measure and domain hypotheses.
11. When a kernel built from classical action and density is the Schrödinger propagator: the equation for $t > 0$, the delta initial condition with its normalisation, the composition law with the intermediate integral, and unitarity with boundary conditions. First target the free propagator, then a non-quadratic potential with no time rescaling assumed.
12. The continuum and quantum conjectures of the variety programme: real positions, a time continuum and kinetic energy, the thermodynamic limit, and the hidden-variable reading.
13. The ten large-$N$ admissions of section 8.5, with error bounds.
14. The finite-$N$ departures the variety source predicts: no quantum potential at $N = 2$, nonlinear corrections of order $N^{-2/d}$ and an energy shift with a free parameter.
15. The price list of the variety work. Paid by exact computation: the seven-point census and the readings of the finite variety. Paid by hand only: the Fisher integral $7/96$. Open: the hand-written Euler–Lagrange expression as the functional derivative of the integral, the ring model with no zeros of $\rho$, the cutoff scaling, the declared families and boundary, the comparison with eq. 30, the asymptotic slope, any bound for any $N$ on the gap between the renormalised variety and the Fisher integral, and the claim that the finite three-point variety is the quantum potential.
16. The price list of the classical-action work: that a differential ring realises the Gaussian and the constant-start data with their derivative laws, that each exact-engine case is realised by its intended function, and the fifteen symbolic checks not yet ported to the exact engine. No row is paid.

Besides these, four results stand as conditional on supplied hypotheses (sections 4.4, 4.6, 4.7 and 5.4), and the general graded path-sum bridge of section 3.1 is unmet.

## 11. In plain words

Finite steps, finite path sums and finite branch counts can be written and checked exactly. They do not force or single out a smooth flow in time: a simple rational rotation already has no rational half step, and the real flows through it exist but depend on a choice the finite data do not make. Action is put in by hand. Where two published programmes start from classical action, one identity shows what each leaves out: the classical construction drops the quantum potential, and the variety programme obtains it only from a limit that is not taken.
