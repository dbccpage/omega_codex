# prose bundle for atlas/archive/quantum_like_files

Part 1. Unique sources: 5.

## `atlas/archive/quantum_like_files/finite_carriers_to_born.md`

- original: `atlas/archive/quantum_like_files/finite_carriers_to_born.md`
- sha256: `10afeaea3fd1471ff809bb5b8f9c46a3c93a50a0620ec4848e393a979c274d97`
- words: 4932

```markdown
# Finite carriers to Born readout

Draft for the author's review.

Every claim below carries one tag.

- **Derived**: proved. A proof-checker result is said so, with the exact scope the checker covers. A prose proof is said so.
- **Witnessed**: checked by an exact finite computation (integers, rationals, Gaussian rationals or a finite algebraic extension), with the cases stated. A witness is not a proof of the general statement.
- **Supplied**: a definition, an admitted input, or structure brought in from outside the finite theory and named as such.

A claim that holds only under supplied hypotheses is marked **Derived, conditional on** those hypotheses. The companion references page links every claim to its record, its proof-checker statement and its code. This paper names no file. Proof-checker results are those the records cite; this paper did not rerun them.

## Abstract

We follow one route from finite weighted data to the quadratic probability rule of quantum mechanics and record, at each step, what is proved, what is computed and what is brought in. Under five declared locality and symmetry conditions, finite aggregation of edge differences is a weighted ℓ¹ sum (stated in the sources, checked by proof checker in small cases), and requiring extensivity over independent replicas separates ℓ¹ from ℓ² without excluding ℓ². Normalized ℓ¹ weights are unique up to a positive scale, and any amplitude lift with $|c_i|^2=w_i$ reproduces them, so the lift is redundant for probability. The lift is not redundant for interference: no function of phase-blind weights predicts the readout after a Hadamard-type mix. The lift itself requires seven named imports (square roots or, over the Gaussian rationals, norms from $\mathbb Q(i)$; a complex field; unit phases, an inner product, orthogonal additivity, independent uniform phases and linear isometric dynamics). Two of them are narrowed here to sharper supplied laws: the inner product is unique up to scale given sector additivity and transitive sector symmetry, and maps preserving transition probabilities over the Gaussian rationals are linear or antilinear similarities, which is strictly weaker than unitarity. On the Born side, a normalized, nonnegative, effect-additive valuation on Gaussian-rational Hermitian effects is a unique trace pairing. The projection-only route fails without regularity: on rational and Gaussian-rational triples there are nonnegative frame functions that are not quadratic, and no frame function takes only the values 0 and 1. Uniform continuity on rays restores the quadratic form; whether pointwise continuity suffices is open. Contextuality and Bell-type bounds appear as finite parity and convexity obstructions. Ordinary complex matrix algebra is not recovered; Gaussian-integer matrix algebra is.

## 1. Scope and what is supplied at the start

The route covers 105 records of the derivation graph: the ℓ¹ emergence stage (9), the ℓ¹ to ℓ² stage (48), the finite quantum core (40) and the finite Hilbert stage (8). Their status counts are: 23 proved in the proof checker, 1 proved in prose, 16 computationally checked, 11 conditional, 17 imported assumptions, 2 admitted primitives, 5 definitions, 12 source records, 17 open and 1 refuted. Section 10 lists the open records.

The starting data are **Supplied**:

- A finite cochain window $(C^0,C^1,C^2,d_0,d_1)$ with $d_1d_0=0$. Flatness is admitted, not derived.
- A weighted ℓ¹ norm on $C^1$. The quotient seminorm $\Phi_1([x])=\min_h \|x-d_0h\|_{1,w}$ is defined on $Q^1=C^1/\operatorname{im}d_0$, and $\Gamma_2=\|d_1x^\ast\|_1$ for a minimizer $x^\ast$. Missing or ill-typed window data are refused.
- Five observer conditions on a finite edge-indexed projection: H1 edge locality, H2 coordinate permutation symmetry, H3 disjoint-coordinate additivity, H4 graph-isomorphism invariance with an ℓ¹-isometric fibre action, H5 seminorm homogeneity.
- A nonnegative mass on witnesses. With positive total, normalized cell values are nonnegative and sum to one. A witness mass is not chance, frequency or the Born rule.

Nothing in this paper derives these inputs from a more primitive notion of difference. The record that asks whether primitive difference selects the quantum model is conditional and open in substance (section 9).

## 2. Where ℓ¹ comes from

**Edgewise ℓ¹.** Under H1 to H5 the aggregate seminorm is an edgewise weighted ℓ¹ sum; weights are constant on graph-symmetry orbits; under edge transitivity they collapse to unweighted ℓ¹. Five countermodels show each condition is used. **Derived** in the proof checker for fixed small cases only: a two-edge weighted sum, a three-coordinate seminorm that is additive and homogeneous by hypothesis, and the ℓ^∞ countermodel on two coordinates. The general edge-set theorems and the five countermodels are source claims (**Supplied**) until formalized.

**Replica extensivity.** Require aggregation over independent replicas to be extensive (additive over disjoint replicas) and homogeneous of degree one. Then ℓ¹ passes; squared ℓ² is additive but fails degree-one homogeneity; unsquared ℓ² is homogeneous but fails disjoint additivity. **Derived** in the proof checker over the rationals for finite lists. The argument selects ℓ¹ under these two laws; it does not exclude ℓ² as a geometry, and continuum characterizations are outside its scope.

**Certificate of optimality.** For integer lists of equal length: if a dual vector $z$ is annihilated by every coboundary, obeys $|z_i|\le w_i$, and closes the gap $\sum_i w_i|r_i|=z\cdot\omega$, then $\|r\|_{1,w}\le\|\omega+\delta p'\|_{1,w}$ for every $p'$. **Derived** in the proof checker over integer lists. This is a lower bound. It makes $r$ a least-norm residual only when $r$ is itself feasible, $r=\omega+\delta p$ for some $p$, which the checked statement does not assume. Without feasibility it fails as an optimality claim: with $\omega=[1]$, zero coboundary, $w=[1]$ and $z=[0]$, the vector $r=[0]$ meets every condition while the only feasible residual is $[1]$ (**Witnessed**; $r=[1]$, $z=[1]$ is a valid certificate for the same data). The real-vector version is weak linear-programming duality and is not formalized.

**A trace-norm reading.** For an integer list $v$ the diagonal trace norm equals $\sum_i|v_i|$ (**Derived**, proof checker). Scaling and reconstruction clauses are **Witnessed**. The embedding into real operators is **Supplied** and carries no quantum content.

**Open at this stage.** A second route to ℓ¹, from a faithful, edge-additive, maximal bounded-linear symmetry of the gauge presentation, is open; only a two-coordinate integer slice is checked (signed permutations preserve $|x|+|y|$; $w_1|x|+w_2|y|$ is swap invariant iff $w_1=w_2$; $(3,4)$ and $(5,0)$ have equal squared length and ℓ¹ values 7 and 5). The identity $\Phi_1([x])=$ the Banach quotient norm of the cofibre is open in the proof checker; its record says the cited formal statement is definitional.

## 3. Weights, normalization and the diagonal reading

**Sector weights are declared.** Residual sectors carry finite nonnegative masses $\mu(s)$ with total $M>0$; the weight vector $w$ is an input. The proof checker shows that $\Phi_1$ and the sum of squares do not determine sector weights, and that on length-4 cycles a holonomy selector is needed (**Derived**, for these fixed cases). No record derives $w$ from $\Phi_1$ or $\Gamma_2$.

**Normalization.** For a rational list $w$ with nonzero total $W$, $P=w/W$ sums to one and normalizing again returns $P$. For two lists with positive totals, $P(w)=P(w')$ iff $w'=cw$ with $c>0$. **Derived** in the proof checker over rational lists. Positivity of the totals is needed: $w$ and $-w$ have the same normalization when $W<0$.

**The ℓ¹ additivity defect.** $D_1(x,y)=|x|+|y|-|x+y|=0$ iff $xy\ge 0$. **Derived** in the proof checker for integers. Strict subadditivity of ℓ^p for $p>1$ on nonzero vectors with disjoint supports is standard Minkowski analysis (**Supplied**); only a square expansion, a cubic and one disjoint pair are checked over the naturals.

**Diagonal density.** Normalized weights placed on a diagonal give a trace-one matrix with nonnegative diagonal and purity $\sum_i w_i^2$ (source record). Off-diagonal coherences are not fixed by the weights and are **Supplied** whenever used. An exact density over the Gaussian rationals is accepted only when it is Hermitian, positive semidefinite by an exact test and of trace one; its diagonal shadow is kept separate, and a pure projector and a classical mixture with equal shadows differ in coherence (**Witnessed** by the implementation records). Diagonal Markov-composable channels factor through the diagonal; the Hadamard matrix separates matrix composition from diagonal multiplication (**Witnessed**, 2×2 in the proof checker).

## 4. The conditional lift from ℓ¹ to ℓ²

**Redundancy for probability.** Given any supplied lift $c$ with $|c_i|^2=w_i$,

$$\frac{|c_i|^2}{\sum_j|c_j|^2}=\frac{w_i}{\sum_j w_j}.$$

**Derived** in prose: substitute $|c_i|^2=w_i$ in numerator and denominator. The Born form of the lift equals ℓ¹ normalization, so the lift adds nothing to probabilities read in the sector basis. Its existence needs complex scalars and, for each weight, a square root or a norm representation $w=x^2+y^2$ over $\mathbb Q$ (**Supplied**; see the import table). The construction $\psi(v)_i=\operatorname{sgn}(v_i)\sqrt{|v_i|/M(v)}$ with $\rho=\psi\psi^{\mathsf T}$ is a definition; the claimed bound that its alignment statistic is below one is open.

**Capacity for interference.** Over the Gaussian integers, with the unnormalized two-sector readout $(|a+b|^2,|a-b|^2)$: for any nonzero $a,b$ no function of $(|a|^2,|b|^2)$ determines the readout on the product of the weight fibres; rotating one amplitude by $i$ or $-1$ suffices. The readout difference is $4\operatorname{Re}(a\bar b)$, the mix doubles total weight, and a zero sector makes the readout descend. **Derived** in the proof checker, two sectors only. A matrix descends through the phase-blind population report iff every row has at most one nonzero entry, provided the zero vector stays a distinct output; without it the claim is false for $\begin{psmallmatrix}1&1\\1&1\end{psmallmatrix}$ on rays. **Derived** in the proof checker for 2×2 integer matrices; the $n\times n$ case is **Witnessed**. Two diagonal states with equal weights have equal $\pm$ expectations at zero coherence and different ones at nonzero coherence (**Derived**, one case). So the lift is redundant for probability and needed for interference. That physical dynamics are linear or unitary is not derived.

**Phase averaging.** Under independent uniform phases, $\mathbb E|\langle u,\psi(\theta)\rangle|^2=\sum_\gamma|u_\gamma|^2w_\gamma$. **Witnessed**: the two-sector sign average and the 2×2 diagonal pinching are in the proof checker, the value $37/16$ for $w=(2,1,1)$ is an exact replay, and the implementation replaces the uniform measure by a declared finite phase group. The uniform measure and independence are **Supplied**.

**Additivity alone does not force the square.** Additive sector weights leave other normalized readouts. The normalized quadratic and quartic rules agree at $(1,0)$ and at $(1,1)$, where both give $(1/2,1/2)$, and differ at $(1,2)$: $P_2(1,2)=(1/5,4/5)$ while $P_4(1,2)=(1/17,16/17)$. **Derived** in the proof checker for these values; that the quartic rule has the same additive structure is a native check (**Witnessed**). A pairing exists and a quartic rival exists on one state (**Witnessed**).

### 4.1 The import list

The pass from ℓ¹ weights to a finite Hilbert readout imports seven structures. The record that keeps this list is open by design: no finite matrix calculation discharges it. The table gives what each import is, what is proved about it here, and what stays supplied.

| Import | What is established | What stays supplied |
| --- | --- | --- |
| Square roots of weights | Real rational amplitudes need each normalized weight to be a rational square, which fails in general: $(2p+1)^2\ne 2q^2$ (**Derived**). The implemented constructor, a rational root times a declared phase, returns amplitudes only in that case (**Witnessed**). Gaussian-rational amplitudes need less: $|c|^2=w$ has a solution $c=x+iy\in\mathbb Q(i)$ exactly when $w=x^2+y^2$ with $x,y\in\mathbb Q$. For example $c=(1+i)/2$ gives $|c|^2=1/2$, which is not a rational square (**Derived**, by direct arithmetic). A positive rational is a sum of two rational squares iff every prime $\equiv 3 \pmod 4$ divides it to an even power (**Supplied**, classical number theory), so a weight such as $1/3$ still has no amplitude in $\mathbb Q(i)$. | Over $\mathbb Q(i)$: weights that are norms from $\mathbb Q(i)$, or a further extension for the others. Over $\mathbb Q$: rational squares, or a field with the needed roots. |
| Complex field | Under the real/complex/quaternionic matrix restriction and composite dimension multiplicativity $K_d(nm)=K_d(n)K_d(m)$ with $K_d(n)=n+d\binom n2$, the value $d=2$ is selected; the real tag fails by a product-test-invisible witness over $\mathbb Q$, the quaternionic tag by a dimension count, and the Gaussian-rational product span holds for every finite index type. Stand-in $\mathbb Q(i)$; $\mathbb Z[i]$ is not a field. **Derived**, proof checker, conditional on the supplied inputs. | Local tomography, the matrix restriction (including exclusion of spin factors, direct sums and the exceptional algebra), completeness of the field. |
| Unit phases | The torsion of the unit Gaussian rationals is exactly $\mu_4$ (**Derived**). The sign group suffices for the finite phase tasks tested; excluding it needs an extra condition of exponent not two, which Gaussian units and the order-3 cyclic group meet (**Witnessed**). In $\mathbb Q(i)$, $u=(3+4i)/5$ has no square root and $n\mapsto u^n$ is injective, so no homomorphism $(\mathbb Q,+)\to U(1)(\mathbb Q(i))$ sends 1 to $u$ (**Derived**). Modulo 7, $x^2+y^2=1$ has exactly the 8 powers of $(2,2)$ (**Derived**). | The circle group and continuity of a one-parameter phase group. |
| Inner product | Given sector additivity of the quadratic readout on disjoint supports and transitive sector symmetry, the form is unique up to a unit scale. Without transitivity the diagonal is constant only on orbits: $\operatorname{diag}(1,2)$ and $\operatorname{diag}(1,1,2)$ are countermodels. **Derived, conditional on** both laws. | Both laws, the sector index, the scalar field and the quadratic shape of the readout. |
| Orthogonal additivity | For a sector-additive rational coefficient matrix each off-diagonal pair sums to zero and the readout is the sum of diagonal squares; the integer matrix $\begin{psmallmatrix}1&1\\-1&1\end{psmallmatrix}$ keeps nonzero off-diagonal entries with $a^2+b^2$ as its form. **Derived, conditional on** sector additivity. | Symmetry of the matrix, additivity on arbitrary orthogonal frames, projection measures. |
| Independent uniform phases | Finite phase-group replacement only (**Witnessed**). | The uniform measure and independence. |
| Linear isometric dynamics | On $\mathbb Q(i)^n$ with the inner product fixed up to scale, every ray map preserving Born transition probabilities is induced by a $\mathbb Q(i)$-linear similarity ($F^{\mathsf H}F=d\cdot 1$, $d>0$) or by conjugation followed by one; it is invertible, with no continuity hypothesis. A scale-3 countermodel preserves transition probabilities and is neither unitary nor antiunitary. **Derived, conditional on** the transition-probability law. So "reversible linear isometries" is strictly stronger than what the finite carrier supports; the finite statement is "reversible linear or antilinear similarities". | Preservation of transition probabilities. Unitarity needs the scale to be a norm from $\mathbb Q(i)$. Continuous time (Stone's theorem). |

The transition-probability law resists weakening. On $\mathbb Q(i)^2$, reversible ray dynamics can preserve norms, basis and real pair statistics, report-swap covariance and orthogonality while moving one transition probability from $9/10$ to $1/10$; a reversible linear automorphism of the subspace lattice moves another from $1/2$ to $1/5$ (**Witnessed**). Two packages suffice and both add structure: a Gaussian-rational linear lift with zero-probability calibration and a nonzero anchor, or nonvanishing together with all-state fixed-frame statistics, which fixes every ray. Neither is a derivation from primitive difference.

A realification $R(A)=\begin{psmallmatrix}P&-Q\\Q&P\end{psmallmatrix}$ is an injective real-linear multiplicative representation with $J^2=-I$ and $\operatorname{Tr}_\mathbb R R(A)=2\operatorname{Re}\operatorname{Tr}_\mathbb C A$; a real matrix is in its image iff it commutes with $J$. This is a definition with a supplied $J$; it does not select $J$.

### 4.2 What the finite route recovers

Over Gaussian-integer coefficients and a finite report set of size $n$, every additive homogeneous endomorphism is left multiplication by a unique $n\times n$ Gaussian-integer matrix, product is composition and conjugate transpose is the adjoint of the admitted pairing (**Derived**, proof checker). This is $M_n(\mathbb Z[i])$, not $M_n(\mathbb C)$: $1+i$ has no inverse and a self-adjoint Gaussian-integer matrix need not have a Gaussian-integer eigenvalue. Recovering $M_n(\mathbb C)$ is open.

On the module $(\mathbb Z/4)^2$ the endomorphisms $A=\begin{psmallmatrix}0&1\\0&0\end{psmallmatrix}$ and $B=\begin{psmallmatrix}0&0\\1&0\end{psmallmatrix}$ give $AB-BA=\begin{psmallmatrix}1&0\\0&3\end{psmallmatrix}\ne 0$ (**Witnessed**). This one module does not supply an operator-algebra shadow in general; that record is open.

### 4.3 Completion, given its two hypotheses

Supply a scalar field $k\in\{\mathbb R,\mathbb C\}$ and the ℓ² uniformity. Then the exact finite carriers $\mathrm{Fin}\,n\to\mathbb Q$ form a tower under zero padding; the Hausdorff completion of the finitely supported sequences over $k$ is a complete inner-product completion into which the exact carrier embeds isometrically, injectively and compatibly with padding; a sequence of exact vectors is Cauchy there exactly when it is rational-ℓ²-Cauchy; the completion is linearly isometric to $\ell^2(\mathbb N,k)$; the coordinate-sum functional has no continuous extension. **Derived** in the proof checker, **conditional on** the two hypotheses. Two parts hold only for $k=\mathbb R$. The rational real vectors are dense in the real completion, and there every $\mathbb Q$-linear map of the exact carrier with rational quadratic bound $C$ extends uniquely to a continuous operator of norm at most $\sqrt C$ (**Derived**, proof checker, real case). For $k=\mathbb C$ the rational real vectors are not dense; the Gaussian-rational vectors $a+ib$ are, with the exact inner-product identity. The operator extension is not proved for $k=\mathbb C$, and uniqueness from continuity and agreement on rational real vectors fails there: the identity and coordinatewise conjugation are continuous, $\mathbb Q$-linear and isometric, agree on every rational real vector, and differ at $ie_0$ (**Witnessed**). A complex statement would need complex linearity and agreement on Gaussian-rational vectors. The ℓ¹ uniformity has a different Cauchy structure, so the choice of ℓ² is real, and no record derives either hypothesis. Dynamics and generators are not lifted.

## 5. Born readout

**Exponent two in the power family.** In the family $P_p(i)=|c_i|^p/\sum_j|c_j|^p$, take two rational orthonormal contexts sharing a ray, built from the $(3,4,5)$ rotation. Context independence holds iff $(3/5)^p+(4/5)^p=1$, whose unique positive solution is $p=2$. The real equation is **Derived** in the proof checker; its equivalence with context independence is **Witnessed** for integer $p=1,\dots,8$. This classifies a supplied family; it is not a Gleason theorem.

**Third-order interference.** In the phase-blind family $\alpha|c|^2+\beta|c|^4$, Sorkin's $I_3$ vanishes identically iff $\beta=0$ (**Witnessed**; rational identities on two test vectors are in the proof checker). For $p=2$, $I_3=0$ for all amplitudes. For $p=1$ it depends on the amplitudes: on nonnegative real amplitudes $|a+b+c|$ is additive and $I_3=0$, but for signed amplitudes $(a,b,c)=(1,1,-1)$ gives $I_3=1-2-0-0+1+1+1-0=2$ (**Derived**, proof checker). So $I_3$ separates $p=1$ from $p=2$ once signed amplitudes are admitted, and fails to separate them only when amplitudes are restricted to nonnegative reals. Whether $I_3=0$ alone selects $p=2$ among all positive powers on signed or complex amplitudes is not established here.

**A finite carrier gate.** On one exact Gaussian-rational state carrier and a rational effect list, the unit effect reproduces the norm squared, complementary effects sum to it, rescaling is homogeneous of degree two, phase-blind quadratic readouts have $I_3=0$, and $p=2$ is the unique shared-ray context exponent. **Derived** in the proof checker for that carrier.

**Effect-additive Born.** Supply rational symmetric or Gaussian-rational Hermitian matrices with the Hermitian-form order, and a rational-valued valuation $v:\mathrm{Eff}\to\mathbb Q$ with three properties: normalization $v(I)=1$, nonnegativity $v(E)\ge 0$ for every effect $E$, and effect additivity $v(E+F)=v(E)+v(F)$ whenever $E$, $F$ and $E+F$ are effects. Then there is a unique Hermitian, positive semidefinite, trace-one $\rho$ with Gaussian-rational entries (rational entries in the symmetric case) and $v(E)=\operatorname{Re}\operatorname{Tr}(\rho E)$. **Derived** in the proof checker, **conditional on** the carrier and all three properties. Each hypothesis is needed. Additivity alone is not enough: $v\equiv 0$ is additive and has no trace-one representative. The rational codomain is needed too: with $a=\sqrt2/2$, $v(E)=aE_{11}+(1-a)E_{22}$ is normalized, nonnegative and additive on $2\times 2$ effects, yet $v(\operatorname{diag}(1,0))=a\notin\mathbb Q$, so no Gaussian-rational $\rho$ represents it (**Witnessed**). The record is conditional: the operational justification of effect additivity is open. A weaker unit-effect contract has two disagreeing pairings, 4 versus 1 on a false indicator at amplitudes $(2,1)$ (**Witnessed**).

**The trace norm from channels.** If norms $N_n$ on trace-zero Hermitian $n\times n$ complex matrices satisfy $N_m(\Phi(X))\le N_n(X)$ for every channel $\Phi$ in Kraus form, then $N_n=c\|\cdot\|_1$ for one $c>0$ on every nonzero dimension. **Derived** in the proof checker for every dimension, with the complex matrices and the channel class **Supplied**. Here ℓ¹ returns: once channels are given, the trace norm is the only monotone norm.

**Entropy.** For an algebraic spectrum, von Neumann entropy is zero iff the state is pure and positive for mixed spectra (**Derived**). Transcendence of mixed entropy follows from Baker's theorem, which is supplied as a hypothesis.

## 6. Gleason on finite rays

A frame function assigns values to nonzero vectors, constant on rays, summing to one on every orthogonal triple (or pair in dimension two). Gleason's theorem says that over $\mathbb C^3$ a nonnegative frame function is quadratic (**Supplied**, cited and not proved here). The question is what survives on rational and Gaussian-rational rays.

**Dimension two.** On rational pairs there is a scale-invariant $\{0,1\}$-valued frame function with no quadratic representation (**Derived**, proof checker). The dimension condition of Gleason's theorem is needed.

**Rational triples.** On $\mathbb Q^3$, define on integer vectors not all even $\mathrm{exotic}(v)=(1+\operatorname{sgn}v)/3$, where $\operatorname{sgn}$ is a mod-4 sign of the two odd coordinates when exactly two are odd and 0 otherwise. It is a frame function on all rational rays, takes values $0,1/3,2/3$, and is not quadratic (**Derived**, proof checker). So on rational triples frame additivity does not select the Born form, even among nonnegative frame functions.

**Gaussian-rational triples.** Over $\mathbb Q(i)^3$ (**Derived**, proof checker):

- a frame function is constant on rays;
- every residue-mod-2 class function on $(1+i)$-primitive Gaussian-integer vectors that is a frame function equals $1/3$ there (56 explicit frames);
- no frame function takes only the values 0 and 1;
- the rational exotic function has no signed extension to $\mathbb Q(i)^3$;
- nine-ray Hermitian tomography reconstructs a unique trace-one Hermitian form;
- explicit bounded zero-weight residuals built from the inert primes 3 and 7 give nonnegative frame functions $(1+s_3)/3$ and $(1+s_7)/3$ with values in $\{0,1/3,2/3\}$ that are not quadratic, and they are linearly independent; the construction extends to every inert prime $p$ under a stated arithmetic hypothesis, with $p=11$ instantiated.

So unrestricted quadratic rigidity on $\mathbb Q(i)^3$ is **refuted**, for signed and for nonnegative frame functions. The refutation concerns the unrestricted assertion; the counterexample theorems themselves are proved.

**What restores the quadratic form.** If a signed frame function on $\mathbb Q(i)^3$ is uniformly continuous on rays (one rational $\delta$ for each rational $\varepsilon$ in the squared ray distance $1-|\langle u,v\rangle|^2/(\langle u,u\rangle\langle v,v\rangle)$), then $f(v)=\langle v,\rho v\rangle/\langle v,v\rangle$ with $\rho$ the Hermitian trace-one matrix reconstructed from nine tomography rays. **Derived, conditional on** uniform ray continuity. Each such $f$ extends uniquely and continuously to all complex rays, represented by a Hermitian, trace-one, positive semidefinite matrix, and every quadratic ray function is uniformly continuous with an explicit rational modulus (**Derived, conditional on** uniform continuity, nonnegativity and the complex completion). The bounded residuals above are eliminated by Archimedean continuity at one tomography ray, or by linearity through the ray projectors.

**Continuous Gleason over $\mathbb C^3$.** For $F:\mathbb C^3\to\mathbb R$ with weight $W$ on every orthogonal triple and continuous away from zero, there are a complex orthonormal frame $p,q,r$ and reals $M,\alpha,m$ with $F(v)=(M|\langle p,v\rangle|^2+\alpha|\langle q,v\rangle|^2+m|\langle r,v\rangle|^2)/\|v\|^2$. **Derived** in the proof checker, **conditional on** the real and complex completions, compactness and continuity. Automatic continuity from nonnegativity alone is not covered.

**Open.** Does pointwise continuity of a frame function on $\mathbb Q(i)^3$ at every nonzero vector imply uniform continuity on rays? The question is reduced to five equivalent conditions on chain drift; fixed-anchor collar chains need unboundedly many steps, and $\mathbb Q(i)^3$ lacks the compactness that settles the continuum case. The signed and nonnegative versions are stated separately.

## 7. Contextuality

**A cochain reading.** Over $\mathbb F_2$ the cochain complex of any finite measurement scenario satisfies $d_1d_0=0$; the Cabello scenario has no global section; no $\pm1$ assignment of the Mermin–Peres square has all row products $+1$ and column products $+1,+1,-1$. **Derived** in the proof checker.

**Parity.** The 18 Cabello integer rays in 9 orthogonal tetrads admit no 0/1 frame assignment: each ray lies in two tetrads, so the count of ones would be even, while it must be 9. **Derived**. Frame additivity with bounded nonnegativity does not force positive semidefiniteness on that system (**Derived**). The vertex enumeration of the Cabello frame polytope is **Witnessed** by exhaustive exact computation; the general real-polytope statement is open.

**A finite Kochen–Specker scenario over $\mathbb Q(i)^3$.** A scenario of 108 listed orthogonal frames on 49 primitive box rays and their completion rays, 99 distinct rays in all, admits no 0/1 valuation and does admit the nonnegative non-quadratic frame function $(1+s_3)/3$ (**Derived**, recorded under the Born uniqueness record). The completion rays carry the obstruction: only 26 distinct frames lie entirely on the 49 box rays, and those 26 do admit a 0/1 valuation (**Witnessed**). Noncontextual 0/1 assignments fail; noncontextual nonnegative assignments exist and are not Born.

## 8. Bell-type bounds

**Classical bound.** If four $\pm1$ responses $A_0,A_1,B_0,B_1$ share one positive normalized joint law, every deterministic assignment has $S\in\{-2,2\}$ and $|S|\le 2$ by convexity (**Derived**). The rational converse (a common joint law exists exactly when the CHSH family holds) is open. A physical reading needs locality and setting independence (**Supplied**).

**A rational violation.** A rational density matrix with $(3,4,5)$-triangle observables gives $S=14/5>2$; its four pair distributions have full support and no positive common joint law. **Witnessed** ($5S=14$ and the bound on integer mixtures with weights summing to 25 are in the proof checker). Full support is not enough for a joint law; positivity is.

**Tsirelson in $\mathbb Q(\sqrt2)$.** With $A_0=Z$, $A_1=X$, $B_{0,1}=(Z\pm X)/\sqrt2$ and $|\Phi^+\rangle$, the CHSH operator meets two exact sum-of-squares inequalities and attains $2\sqrt2$ (**Witnessed**). The witness is real and static: no complex phase and no time are used.

**Which geometry gives which bound.** For a supplied norm on real vectors (a cost map with the triangle inequality and scaling), unit vectors and contractive linear effects, the CHSH value is at most the sum of the sum and difference norms, hence at most 4. Two-dimensional ℓ¹ and ℓ^∞ witnesses attain 4. A supplied parallelogram law gives squared bound 8, and polarization then reconstructs the inner product; an ℓ² witness attains $2\sqrt2$. A nonnegative global mixture of deterministic signs is bounded by 2. **Derived** in the proof checker, **conditional on** the norm, the effects and the binary probability rule $(1+abE)/4$. The CHSH ceiling alone is not claimed to characterize inner-product geometry.

Composite systems, the tensor rule and channels are the subject of a separate paper. Here we note only that general finite composition follows from supplied local complex quantum theory, independent preparation and testing, local tomography, local unitaries and a calibrated controlled shift (**Derived, conditional on** these), and that the operational form of local tomography is equivalent to it, so it re-expresses rather than derives it.

## 9. What is not derived

The finite results above consume a declared interface: a scalar field ($\mathbb Q(i)$ or a cyclotomic $\mathbb Q(\zeta_n)$), an inner-product carrier, positivity and effects, the trace pairing, tensor composition, declared channels and, where used, a unitary step (**Supplied**). The cyclotomic carrier fixes conductor 120 as a target without a proof of minimality and cites Kronecker–Weber without proof. Primitive difference does not select this interface: running a packet walk is an integration result, with every quantum ingredient supplied independently of the computed difference (**Conditional** record, open in substance).

A census lists eight extras: the complex field, the spectral theorem, Gleason at $n\ge 3$, CPTP, tensor uniqueness, the circle group, continuous time and a dual check. The complex field, the spectral theorem and continuous time are lost on the finite host with obstruction evidence; necessity of the other extras is open (**Derived** as a census, not as a necessity theorem). The two-state toggle has no report-level square root; over complex coefficients interpolants exist at scale 4 and are not unique (**Witnessed**). Collapse has exactly four reversible dilations when the ancilla starts at false (**Witnessed**, under that convention). On Bool × Bool a bilinear, integer-homogeneous, Kronecker-normalized map is the pointwise product, and a weaker combining interface has a rival that discards the right report (**Witnessed**).

The interpretive readings of lifted phases, branch localization and many worlds, are conjectures and are not part of these theorems.

## 10. Open records

Mathematical content:

| Record | Question |
| --- | --- |
| L1-GS001-GAUGE-L1 | Does a faithful, edge-additive, maximal bounded-linear gauge symmetry give weighted ℓ¹ on a general presentation? |
| L1-QM002-O022A-PHI1-QUOTIENT | Is $\Phi_1([x])$ the Banach quotient norm of the cofibre, as a checked identity rather than a definition? |
| L1-DENSITY-LIFT-SIGNED-SQRT-PUB009 | Is the alignment statistic of the signed square-root lift strictly below one? |
| L1-QM122-LEFTOVER-MNC-NOT-RECOVERED | Recover $M_n(\mathbb C)$; with it Gleason at $n\ge3$, CPTP, tensor uniqueness and the circle. |
| L1-U1-SELECTOR-OTHER-SEGMENT | Select $\mathbb C$ and $U(1)$ from finite carriers: finite fields and rings, cyclotomic extensions, completion, continuity. |
| L1-QM020-C10-BRANCH-LOCALIZATION | Branch-localization and many-worlds readings of lifted phases. |
| FQ-GLEASON-QI3-POINTWISE-TO-UNIFORM | Does pointwise continuity imply uniform ray continuity for frame functions on $\mathbb Q(i)^3$? |
| TFQ-0006 | The seven imports of the ℓ¹ to ℓ² lift; kept open until each is derived or kept named. |
| TFQ-0284 | The descent criterion for updates through an observation map, on a declared carrier. |
| TFQ-0286 | The descent census of quantum ingredients; uniqueness conjecture deferred. |
| TFQ-0297 | Inner-product admission: the sesquilinear form, coefficients, and the failure mode of a second Gram form. |
| TFQ-0298 | A declared section of each ray, with its residual freedom. |
| TFQ-0308 | A finite certificate separating redundant normalization from Born uniqueness. |
| TFQ-0313 | A written operator-algebra shadow of noncommuting endomorphisms of a finite module. |

Record keeping, no mathematical content: FQ-GAP-CUSTODY-AND-RECEIPTS, FQ-GAP-CORPUS-REWRITE, FQ-GAP-C500-ORIGINAL-TARGETS.

Refuted: FQ-GLEASON-QI3-FRAME-FUNCTIONS, the unrestricted quadratic rigidity of frame functions on $\mathbb Q(i)^3$ (section 6).

Conditional, with the supplied hypothesis that keeps each one conditional: the inner product (sector additivity, transitive symmetry); orthogonal additivity (sector additivity, frame additivity); linear dynamics (transition-probability preservation); Born uniqueness (effect additivity, or the projection lattice with Gleason's hypotheses); tensor uniqueness (local tomography and the operational premises); the circle (the circle group and continuity); the continuum lift (field and ℓ² uniformity); uniform-continuity Gleason, its continuum completion and continuous Gleason over $\mathbb C^3$ (continuity and completeness); selection of the quantum interface from primitive difference (the whole interface).

```

## `atlas/archive/quantum_like_files/finite_dynamics_and_action.md`

- original: `atlas/archive/quantum_like_files/finite_dynamics_and_action.md`
- sha256: `079858db108bef424f824b1876ca30e73c1919bf0a4179ec5c8b80eb665a0b6b`
- words: 6028

```markdown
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

```

## `atlas/archive/quantum_like_files/finite_quantum_mechanics.md`

- original: `atlas/archive/quantum_like_files/finite_quantum_mechanics.md`
- sha256: `cc95c2fea4367cc3a532719d56d33615d7a4074b0eb3baba0995fdc6e816044e`
- words: 19978

```markdown
<div align="center">

# Finite Quantum Mechanics

### Can Quantum Mechanics Be Presented on a Finite Carrier — and If Not, Exactly Where Does It Break?

**Author:** Jeremy H. Carroll

**Date:** 2026-10-14

**Version:** 0.55.0

**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)

</div>

## Abstract

We study finite-dimensional quantum models over specified rational and
algebraic scalar fields, distinguishing a finite presentation from a finite set
of states. The principal results are exact constructions and obstructions under
explicit assumptions on states, effects, composition, dynamics, and readout. A
normalized clock seed gives a constructive finite Weyl intertwiner. Equal
population reports can fail to preserve answers to a common future experiment.
An unconditional measure-and-prepare transfer of an unknown qubit has average
survival probability at most three quarters on four specified preparations,
with an attaining strategy. Finite Bell tables distinguish support compatibility
from the existence of a positive common joint distribution, while central-sector
weights constrain purification in a specified direct-sum tensor model.

Exact finite examples, written arguments, and selected formalizations accompany
one another with separate scopes. A positive global joint law implies the CHSH
bound $|S|\leq 2$; a supplied rational quantum model reaches $S=14/5$; and a
supplied tensor-state-observable model with entries in $\mathbb Q(\sqrt 2)$ (carried
in $\mathbb Q(\zeta_8)$ by the implementations) attains
$S=2\sqrt 2$ and has an exact sum-of-squares upper certificate. These results do
not derive the quantum state space, Born pairing, tensor composition, or
continuous dynamics from primitive difference. They identify which supplied
structures each conclusion uses and which reconstruction questions remain open.

## Guide to the paper

The main text is organized by mathematical questions. Source provenance and
reproduction details accompany the results without determining their truth.

| Question | Location | Evidential boundary |
| --- | --- | --- |
| Which finite and algebraic structures are being assumed? | §1 | Declared carrier and scalar data are not derived conclusions |
| What counts as a proof or finite certificate? | §§2–3 | Evidence is matched to the quantifiers of the statement |
| Which mathematical results are established? | §§4 and 11 | Each theorem keeps its scalar, dimension, positivity, and composition premises |
| Where does the proposed reconstruction remain open? | §§5, 7, and 9 | A missing selection argument is not an impossibility theorem |
| How can the computations be reproduced? | §§6, 10, and 12 | Validation and serialization checks do not establish physical predicates that fields only name |
| What do the carrier and measurement examples establish? | §13 | Conditional operational separations; no individual-outcome selection law |

## 1. Finite presentations, supplied structure, and target examples

A finite-dimensional quantum model need not have finitely many states. This
paper distinguishes four notions:

1. a finite graph or cell complex;
2. a finite presentation by exact algebraic data;
3. a finite-dimensional vector space, which normally has infinitely many
   normalized states; and
4. a finite list of preparations, effects, or experiments.

On a declared directed graph the primitive coboundary is

$$
(d_0f)(u,v)=f(v)-f(u).
$$

For an edge cochain $x$, a weighted quotient such as

$$
\Phi_1([x])=\inf_{\alpha}\|x-d_0\alpha\|_{1,w}
$$

measures the residual after the admitted vertex repairs. This construction is
mathematically useful, but it does not by itself select complex scalars,
positivity, inner products, tensor composition, the Born pairing, or continuous
time. Those choices must be supplied or derived separately.

### 1.1 An eight-rung inventory

The eight rungs below are an assumption audit, not an eight-step derivation of
quantum mechanics.

| Rung | Established once the inputs are supplied | Additional supplied structure | Remaining boundary |
| --- | --- | --- | --- |
| 1. Difference | Finite differences, equality tests, and graph coboundaries | A carrier and equality relation | No preferred norm, topology, or physical geometry is selected |
| 2. Quotient repair | Exact finite quotient values and primal/dual certificates | Coefficient space, weights, and repair image | The quotient does not choose a quantum state space |
| 3. State--effect pairing | Positive normalized weights and conditional identities in stated models | Positive states, effects, and a pairing | The Born rule is not derived from difference |
| 4. Phase | Relative phases and phase-sensitive interference on a supplied complex or cyclotomic carrier | Complex conjugation and a phase group | Population data alone do not select the phase fiber |
| 5. Composition | Product states, entangled states, partial traces, and Bell tables in a supplied tensor model | Tensor composition and positivity | Tensor products are not forced by graph products |
| 6. Reversible dynamics | Exact finite unitaries and rational Cayley steps | An inner product, reversible maps, and a time step | Continuous time and a generator require topology and interpolation |
| 7. Measurement and channels | POVM probabilities, conditional updates, exact channels, and finite dilations | Effect algebra, instruments, and completely positive maps | Unitary dilation does not select one realized outcome |
| 8. Representation boundary | Finite frame constraints, contextuality witnesses, and finite-dimensional commutator obstructions | The hypotheses of Gleason/Busch-type representation theorems | Restricted algebraic ray sets do not automatically extend to complete projective geometry |

Two elementary cautions are important. First, the difference and equality
relation do not select the norm, topology, or physical geometry needed later;
they do not exclude every metric construction. Second, projective
state space is

$$
\mathbb P(\mathcal H)
=(\mathcal H\setminus\{0\})/\mathbb C^\times
\cong S(\mathcal H)/U(1),
$$

where $S(\mathcal H)$ is the unit sphere. The group quotient
$\mathbb C^\times/U(1)$ instead records positive scale and is not the
projectivization of the state space.

### 1.2 Twenty-two finite targets

The target list tests exact finite presentations against familiar structures.
Each row states the object actually considered; it is not a claim that the
corresponding general physical theory has been reconstructed.

| Target | Finite object and present scope |
| --- | --- |
| 1 | Primitive difference and zero self-difference on a declared carrier |
| 2 | A diamond-shaped 2-complex with exact cyclotomic holonomy data |
| 3 | A three-path amplitude fixture with vanishing Sorkin third-order term [7] under a supplied quadratic readout |
| 4 | Rational Cayley transforms in $\mathfrak{so}(8,\mathbb Q)$ and exact orthogonality checks |
| 5 | Rational $S_3$ braid relations and recoupling-shaped examples; no general pentagon theorem |
| 6 | Cabello's 18-ray parity system, its 146-vertex rational frame polytope, and exact positivity filtering |
| 7 | Signed permutation unitaries on a finite layered model |
| 8 | A rational CHSH model with $S=14/5$ and an exact positive-extension obstruction |
| 9 | The three-qubit bit-flip code, whose distance is one against unrestricted Pauli errors |
| 10 | Four-branch teleportation identities over exact Gaussian-rational data |
| 11 | Superdense-coding identities on a supplied Bell pair and gate set |
| 12 | A four-qubit $[[4,2,2]]$ stabilizer example with exact syndrome and distance checks |
| 13 | Prime-$5$ discrete Wigner phase-point operators and selected covariance/negativity witnesses (Python: floating-point diagnostic with absolute tolerance $10^{-10}$; exact arithmetic: Rust `wigner.rs`) |
| 14 | The Shor $[[9,1,3]]$ stabilizer construction and single-qubit error syndromes |
| 15 | Four-point phase-estimation identities over a specified cyclotomic carrier (exact replay: Rust `phase_estimation.rs`; the Python function returns the closed-form probabilities, not values computed from the transform) |
| 16 | A finite toric/surface-code incidence model and its declared anyon relations |
| 17 | Four-item Grover search as two exact Householder reflections |
| 18 | Finite Clifford conjugation identities and a scoped transversal-gate limitation [25] |
| 19 | The finite commutator trace obstruction and a constructive finite Weyl representation |
| 20 | Exact Richardson weights and the variance cost of finite zero-noise extrapolation |
| 21 | A finite quantum walk on a supplied Cayley graph with exact norm preservation |
| 22 | Exact mutually unbiased-basis tomography in dimensions three and four, with positivity checked separately from linear reconstruction |

The detailed target definitions, implementation addresses, and formalization
scope are in the source-notes supplement. Three results deserve emphasis here:
the Bell separation in §11.4, the Cabello census in §11.5, and the following
finite Weyl construction.

### 1.3 Constructive finite Weyl equivalence from an anchored seed

Let $N \ge 1$ and let $K \subseteq \mathbb C$ be a conjugation-stable subfield containing a primitive $N$th root of unity $\omega$. Equip $K^N$ with the standard Hermitian pairing. Supply unitary $N \times N$ matrices $X', Z'$ over $K$ satisfying the finite Weyl relations [4]

$$
Z'X'=\omega X'Z',\qquad (X')^N=I,
$$

and a normalized vector $v \in K^N$ satisfying

$$
Z'v=v,\qquad v^\dagger v=1.
$$

Define the canonical shift and clock by $X e_j = e_{j+1 \pmod N}$ and $Z e_j = \omega^j e_j$, for $0 \le j < N$. Then

$$
W = \begin{pmatrix} v & X'v & \cdots & (X')^{N-1}v \end{pmatrix}
$$

is unitary and satisfies $X'W=WX$ and $Z'W=WZ$. The joint commutant of $X'$ and $Z'$ consists of scalar matrices. Any two unitary intertwiners between the fixed pairs differ by multiplication by a unit-modulus scalar in $K$.

*Proof.* Induction in the Weyl relation gives $Z'(X')^j v = \omega^j (X')^j v$. These $N$ eigenvalues are distinct. Since $Z'$ is unitary, their eigenvectors are orthogonal, and unitarity of $X'$ makes all $N$ orbit vectors have norm one. The explicitly $N$-dimensional carrier makes them a basis. The period of $X'$ closes the shift relation, and the displayed eigenvalue equation gives the clock relation. A matrix commuting with the canonical clock is diagonal; commuting with the shift makes all its diagonal entries equal. Conjugating by $W$ establishes the commutant statement, and applying it to the ratio of two intertwiners establishes uniqueness up to scalar.

The normalized eigenvalue-one seed and scalar field are supplied inputs. This result does not find or normalize such a seed over every number field. If a supplied seed has eigenvalue $\omega^r$ instead, replace it by $(X')^{-r}v$ before using this construction. On a larger carrier the orbit spans a cyclic invariant subspace, not necessarily the whole carrier; no scalar-commutant conclusion for the larger carrier follows.

## 2. Standards of evidence

The mathematical statement, its premises, its implementation and its
reproduction record are separate. We use the following evidence classes
throughout the paper:

| Class | What it supports | What it does not support |
| --- | --- | --- |
| Written proof | The quantified statement under the assumptions used in its argument | A claim of Lean verification or physical realization |
| Scoped Lean proof | The actual elaborated declaration, including its input hypotheses and coefficient types | A broader theorem suggested by a filename, comment or surrounding prose |
| Exact finite computation | An identity, enumeration or certificate replay on its declared input domain | An unrestricted theorem from a sample of instances |
| Numerical demonstration | A reported approximation with its algorithm and tolerance | Exact zero, exact positivity or exact optimality without additional certificates |
| Imported theorem or conditional model | A standard theorem with its hypotheses, or a result conditional on supplied structures | Derivation of those hypotheses or structures from finite history data |
| Historical observation / unreproduced claim | What an identified earlier source or execution record reported | A fresh successful run or endorsement of every present source claim |

A finite computation can decide a finite theorem completely, and a checked
linear basis can establish an identity for its entire finite-dimensional
space. Conversely, a general written proof remains a proof even when no
Lean mechanization is supplied. Neither direction should be collapsed into
the ledger's software status labels.

The most important conclusions have these boundaries:

| Conclusion | Premises and supporting argument | Current scope |
| --- | --- | --- |
| Finite Weyl equivalence and scalar commutant | Primitive root, unitary $N \times N$ pair, period and normalized eigenvalue-one clock seed; explicit eigenvector-orbit proof in Target 19 | Written theorem; the exact verifier is Rust `intertwiner_from_clock_seed` (intertwiner and refusals, not the commutant or uniqueness conclusions); no Python verifier; Lean checks the stated commutant fragment |
| Born normalization | Supplied positive trace-one state, POVM summing to identity and trace pairing; linearity of trace | General algebraic identity; specialized two-level Lean models and exact channel checks |
| Gleason/Busch representation [1,3] | Full projective domain at dimension at least three, or an all-effects additive positive normalized domain | Imported theorems; rational-plane obstruction and finite tomography do not prove a general number-field representation theorem |
| Phase-blind reports can lose future answers | Two equal present reports separated by an admitted common future experiment | Explicit exact counterexample; no exclusion of every classical enlarged model |
| Bell joint-extension obstruction | Four supplied pair tables and one positive joint law on all sixteen local assignments | Finite convex separation and CHSH proof; a physical Bell reading also assumes setting independence and local response factorization |
| Classical-storage survival at most $3/4$ | Full qubit positive states/effects, affine unconditional encoding/retrieval, unknown input and no quantum side memory | General written proof with sharp control in §13.7; exact native instances |
| Central-sector purification obstruction and bounds | Full states of direct-sum complex matrix algebras and standard tensor composition | General written proof in §13.8; sharpness needs sufficient ancilla capacity; Lean assumes the pure-block representation |
| Native history quotient | A declared finite reachable history/action system and protected future questions, including availability | Minimal report relative to those questions; no quantum scalar, positivity or composition selection |

Repository-only checks validate status vocabulary, evidence paths and named
Rust test functions. They enforce bookkeeping; they do not decide whether a
file establishes a claim.
The source-by-source discussion in the source-notes supplement (its §4, subsections 11.1–11.60) supplies that interpretation and
retains counterexamples and open obligations. Its old execution counts are
historical unless an explicitly dated current replay is named.

## 3. Claims and supporting evidence

The evidence obligation is determined by the statement's quantifiers. A general
mathematical statement requires an adequate written proof or a formal proof of
the same statement. A claim over a finite domain may instead be settled by a
complete exact enumeration, provided the domain and enumeration are justified.
An example test establishes only the stated example.

Accordingly, each unresolved statement must receive one of the following
treatments:

1. an adequate written proof;
2. a matching formal proof;
3. a complete exact finite argument appropriate to its quantifiers;
4. a restriction to the domain actually established;
5. an explicit statement that it remains open; or
6. withdrawal after a counterexample.

File existence, compilation, schema validation, serialization, access control,
and a change of status label cannot decide whether this obligation has been
discharged. The repository maintains a historical evidence register for
reproduction, but its row counts and labels are not a measure of mathematical
progress and are not part of this monograph's scientific summary.

The sixty-seven source manuscripts are preserved in the paper archive. Six
are redirect, alias or annex stubs whose mathematical content is treated with
the destination result: the residual-density redirect (source-notes
supplement §11.4), the finite-realization redirect (§11.6), the earlier
phase-selector alias (§11.27), and the annex stubs for phase-gauge residuals
(§§11.28–11.29), the no-signaling model (§§11.33–11.34) and the completely
positive import boundary (§11.38).

## 4. Established results

The results below are stated by mathematical content rather than by repository
status. Their detailed hypotheses, arguments, and source addresses appear in
§§11–13.

1. **Finite Weyl equivalence from an anchored seed (§1.3, Target 19).** Given the
   stated conjugation-stable scalar field $K \subseteq \mathbb C$, primitive $N$th root $\omega$,
   unitary $N \times N$ pair $X', Z'$ with $(X')^N = I$, and normalized clock eigenvector
   $Z'v = v$ with $v^\dagger v = 1$, the orbit columns form an orthonormal eigenbasis and give
   an explicit unitary intertwiner $W$. The scalar-commutant conclusion on $K^N$ follows by the
   displayed basis argument. Finding or normalizing such a seed over an arbitrary number field
   is not included; on a larger carrier the orbit spans an invariant cyclic subspace.
2. **Finite cochain certificates (source-notes supplement §§11.3, 11.4 and 11.8).** An exact potential establishes
   membership in $\operatorname{im}d_0$; a separating functional vanishing on
   that image establishes non-exactness; and a nonzero $d_1x$ establishes
   failure of closure. Numerical linear programming is reported separately.
3. **Power-family context dependence (source-notes supplement §11.58, positive-power context independence).** Two rational contexts assign a
   shared ray the weights $1/2$ and
   $1/(1+(3/5)^p+(4/5)^p)$. For positive real $p$, equality holds exactly at
   $p=2$. This classifies the specified family, not all frame functions.
   Exact replay covers $p=1,3,4$ (Rust); uniqueness over real $p$ follows
   because $(3/5)^p+(4/5)^p$ is strictly decreasing in $p$, a written step that
   is not mechanized.
4. **Positive Bell extension (§13.8).** The full-support rational table has CHSH
   value $14/5$. Every deterministic assignment is support-compatible, yet no
   nonnegative common joint distribution reproduces the four marginals. The
   separating inequality is verified on all sixteen deterministic vertices.
5. **Classical-storage survival bound (§13.7).** Under the stated full qubit
   state/effect domain, affine unconditional measure-and-prepare transfer,
   unknown input, and absence of quantum side memory, the average survival on
   four preparations is at most $3/4$, and the bound is attained. Replayed exactly
   on declared instances in Rust; there is no Python or Lean replay.
6. **Central-sector bounds (§13.8).** In the specified direct-sum matrix-algebra
   state space with standard tensor composition, central weights bound extension
   purity and the trace distance from a pure-composite marginal. Attainability
   requires sufficient ancilla capacity.
7. **Primal and dual trace-norm certificates (source-notes supplement §11.35).** For
   $H=P-N$, positivity of $P,N$, the inequalities $-I\preceq W\preceq I$, and
   $\operatorname{tr}(WH)=\operatorname{tr}P+\operatorname{tr}N$ certify the
   claimed value independently of the implementation's label. Lean covers the
   two-coordinate integer inequality only.
8. **Phase-blind descent with a retained zero point (§11.1).** When the
   quotient keeps the zero vector as a distinct output, the population report
   of $Ac$ depends only on that of $c$ exactly when every row of $A$ has at
   most one nonzero entry. On projective space alone the rank-one all-ones
   matrix is a counterexample. Written proof and exact two-dimensional replay.
9. **Trace-zero repair duality (§11.2).** The dual norm of
   $\frac12\|\cdot\|_1$ on $\operatorname{Herm}_0(n)$ is the spectral diameter.
   On $K_{2,3}$ with the stated qutrit defects the trace-zero repair value is
   $6$ and the all-Hermitian value is $9/2$, each certified by an exact primal
   potential and a dual witness [13]. Lean covers two integer eigenvalues
   (`Eig2`); the $K_{2,3}$ values are replayed in Rust.
10. **CPTP monotonicity selects the trace norm (§11.3).** A family of norms on
   trace-zero Hermitian matrices that no CPTP map increases is one positive
   multiple of the trace norm. Written proof by exact measure-and-prepare
   transport, with Rust transport replays. Lean (`TraceZeroDuality.lean`)
   records only that positive multiples of a contractive metric stay
   contractive.
11. **The Cabello frame polytope (§11.5).** The frame polytope of the eighteen
   Cabello rays has exactly 146 vertices, all half-integral, and none of their
   unique trace-one real-symmetric representatives is positive semidefinite.
   Exact enumeration with characteristic-polynomial certificates.

## 5. Open problems and limitations

The unresolved scientific questions are stated here directly rather than by
internal tracking codes. A question is closed only by a dated argument or
replayable result; renaming or reclassifying it does not resolve it.

The seven principal finite-to-continuum boundaries are:

1. **The continuum Hilbert lift.** No source constructs the passage from a
   finite presented carrier to an infinite-dimensional Hilbert space. Source Notes §11.52
   explicitly refuses that conclusion.
2. **Born uniqueness (Gleason [1]).** The Born rule is imported
   as a declared input throughout, never derived.
3. **Continuous time and Stone's theorem.** The finite examples distinguish
   finite-order integral evolutions from specified infinite-order rational
   rotations. Rational unitaries can also have finite order (the identity and
   rational quarter-turn suffice).
   A dense cyclic orbit has a closure only after choosing an ambient topology;
   that closure neither selects a time parameter nor a unique logarithm.
   Topology, continuous interpolation and its generator therefore remain
   additional inputs in both sectors.
4. **The Gleason dimension condition at $n \ge 3$.**
   Gleason's theorem [1] uses every orthonormal basis of a space of dimension
   at least three, and Busch's version [3] uses every effect. A finite ray set
   gives only part of that conclusion. On the Cabello set in $\mathbb Q^4$, on
   its three- and six-basis prefixes, and on the 24-ray Peres set, every
   function that sums to one on each declared basis is the restriction of a
   real-symmetric trace-one form (exact rank computation). The form is unique
   once the ray projectors span the ten-dimensional space of real symmetric
   $4\times4$ matrices, which holds on every listed set except the
   three-basis prefix. Nonnegativity on the declared rays does not give
   positive semidefiniteness: the 146 vertex representatives of §11.5 are
   nonnegative on the eighteen Cabello rays, the research note
   `research/frame_function_finite_map.md` displays a rational
   trace-one form nonnegative on both the Cabello and the Peres rays, and none
   of these is positive semidefinite. The finite data fix the linear
   representative but not the positive cone, so the dimension condition
   remains an imported premise.
5. **The rational boundary of Everett-style branch counting.**
   Branch counting on fine-grained trees reproduces Born weights if and only if all weights lie
   in $\mathbb{Q}$. For weights in $\mathbb{Q}(\zeta_n)^+ \setminus \mathbb{Q}$, finite integer
   fine-graining encounters an exact arithmetic obstruction.
6. **Choice of real embedding.**
   The maximal totally real subfield $\mathbb{Q}(\zeta_n)^+$ has $\phi(n)/2$ real embeddings into $\mathbb{R}$ (16 at target conductor $n = 120$). Gram matrices of pure states stay positive semidefinite under every Galois conjugation, since each conjugate is again a Gram matrix, but mixed-state witnesses (starting at $n = 5$) exhibit embedding-relative positivity. The Galois group acts transitively on embeddings; selecting an ordered real embedding is an external declaration.
7. **The transcendental von Neumann entropy interface for mixed states.**
   For a non-pure density operator with algebraic spectrum, entropy in
   natural-log units, $S=-\sum_{\lambda_i>0}\lambda_i\ln\lambda_i$, is
   positive and is a nonzero algebraic linear combination of logarithms of
   algebraic numbers. Baker's theorem on linear forms in logarithms [24,27] makes
   this value transcendental.
   The claim is unit-sensitive: in bits, $S(I_2/2)=1$, so it does not assert
   that every base-two entropy is transcendental. The natural-log quantity
   lies outside $\mathbb Q(\zeta_n)$; the declared external interface uses a
   certified rational enclosure $[L_k,U_k]$ of width at most $2^{-k}$,
   with its midpoint error bounded by half that width.

If finite quantum mechanics fails as a reconstruction programme, the failure is
most likely to be exhibited at one of these seven boundaries. The useful outcome
would be a precise theorem locating that boundary, not a change in a project
status label. Historical packaging corrections and evidence-register statistics
are retained in the source notes and reproduction records. They are not measures of
the mathematical content established here.

### 5.1 Executable examples do not close the derivation gap

The repository contains executable interferometer, finite-cochain, Cayley-step,
and positive-semidefinite filtering examples. They consume a declared graph,
scalar field, state or amplitude data, readout rule, and experiment. Their
successful execution establishes facts about those inputs; it does not derive
the inputs or their quantum interpretation from primitive difference.

The exact examples retained in the main text use rational or specified
algebraic arithmetic. Older numerical linear-programming examples remain
numerical demonstrations. Historical execution counts and migration details
are recorded in the source-notes supplement, not used as theorem counts.

### 5.2 Three-layer finite-map decomposition of the quantum imports (QM-207 to QM-231)

Each of the five external imports (`QM-207` to `QM-211`), the perturbative loop-graph enclosure extension (`QM-212`), the hierarchical non-Abelian dressing control (`QM-213`), the second Symanzik 2-forest and BPHZ forest renormalization control (`QM-214`), the Dirac / Kulish–Faddeev dressed matter and Clifford Ward–Takahashi identity $Z_1 = Z_2$ control (`QM-215`), the 1-loop QED vacuum polarization $\Pi_R(q^2)$, running coupling $\alpha_{\mathrm{eff}}(q^2)$, and Uehling / Lamb shift control (`QM-216`), the exact $\mathfrak{su}(2)$ Kravchuk harmonic oscillator and $\mathfrak{so}(4)$ Pauli–Runge–Lenz Hydrogen bound-state spectrum control (`QM-217`), the relational Page–Wootters clock dressing, cyclotomic $\mathbb{Q}(\zeta_8)$ Tsirelson SOS certificate, and $(\mathbb{Z}_3)^2$ discrete Weyl–Wigner phase space control (`QM-218`), the foundational derivation closure for bipartite composition, $5 \times 5$ countermodel independence, and $\mathbb{Z}[\zeta_{12}]$ Sorkin readout classification (`QM-219`), the electroweak and strong gauge controls (`QM-220`, `QM-221`), the Gribov-copy-free tree dressing and Regge deficit controls (`QM-222`), the finite-graph spin-statistics and Pauli exclusion controls (`QM-223`), the relativistic Dirac–Coulomb, Lamb-shift, and Helium / Roothaan–Hartree–Fock controls (`QM-224`, `QM-225`), the tree-level QED Klein–Nishina / Bhabha / Møller, chiral $V-A$ muon decay / CKM, and ABJ / Gell-Mann–Okubo hadronic controls (`QM-226`–`QM-228`), and the post-Newtonian gravity, 3-qubit GHZ/Mermin + Page–Wootters + Kraus phase-damping, and QWZ/Haldane Chern parity controls (`QM-229`–`QM-231`) separates into three distinct layers: (i) an exact finite invariant computed over $\mathbb{Q}$ or a finite cyclotomic field $\mathbb{Q}(\zeta_N)$ on the declared carrier, (ii) the Cauchy-completion, direct-limit, or rational interval-enclosure step, and (iii) the residual external import that is not derived from transition weights.

| Import locus | Exact finite invariant (computed over $\mathbb{Q}$ or $\mathbb{Q}(\zeta_N)$) | Completion or enclosure step | Residual import |
| :--- | :--- | :--- | :--- |
| `QM-207` complex phase fiber and $\mathrm{U}(1)$ transport | $N$-torsion $\mu_N \subset \mathbb{Q}(\zeta_N)^\times$ edge 1-cochain $\tau$; gauge classes $\operatorname{Hom}(H_1(G,\mathbb{Z}), \mu_N)$ of size $N^{\beta_1(G)}$; relative report phase equals path holonomy $\tau(p_1)\tau(p_2)^{-1}$ | $\varinjlim_N \mu_N = \mathbb{Q}/\mathbb{Z}$ and metric completion to $\mathbb{R}/\mathbb{Z} \cong \mathrm{U}(1)$ | Non-triviality and order $N$ of the edge phase cochain $\tau$ |
| `QM-208` quadratic $L^2$ readout and Sorkin $I_3$ | Inside the phase-blind family $\alpha |c|^2 + \beta |c|^4$, third-order Sorkin interference satisfies $I_3 \equiv 0 \iff \beta = 0$; two-path cross term $2|a|^2 \operatorname{Re}\operatorname{Hol}(p_1 p_2^{-1})$ is gauge-invariant | None required for finite rational weights ($\sqrt{w}$ algebraic; $\sqrt{3} \in \mathbb{Q}(\zeta_{12})$) | Add-then-square amplitude composition rule and restriction to the polynomial readout family |
| `QM-209` noncommutative algebra and context parity | Weyl commutator $X^a Z^b X^{-a} Z^{-b} = \omega^{-ab} I$ over $\mathbb{Q}(\zeta_d)$ for a primitive $d$th root of unity $\omega = \zeta_d$, trivial ($\omega^{-ab} = 1$) iff the phase-exponent congruence $d \mid ab$ holds; Peres-Mermin $\mathbb{F}_2$ incidence matrix has rank $5$ with cokernel $H_0(K_{3,3};\mathbb{F}_2)$ and total-parity obstruction $1$ | Density of cyclotomic unitaries in $\mathrm{U}(d)$ and norm closure of $\mathcal{B}(\mathcal{H})$ | Admission of a second, non-diagonal measurement context |
| `QM-210` Born pairing and frame functions | Exact frame identity $\sum_i (v_i \otimes v_i)/\langle v_i, v_i\rangle = I_d$; zero linear Gleason residual on Cabello prefixes ($3$ tetrads inside the $8$-dim projector span; $6$ and $9$ tetrads and Peres $24$-ray set on the full $10$-dim $\operatorname{Sym}_4(\mathbb{Q})$, modulo the $6$-dim imaginary skew-Hermitian kernel in $\operatorname{Herm}_4(\mathbb{C})$); $\mathbb{F}_2$ Kochen-Specker parity inconsistency; explicit rational trace-one $\rho_2 \ge 0$ on all $24$ Peres rays (which contain the $18$ Cabello rays) with leading $2 \times 2$ minor $-1/16 < 0$ and quadratic value $-1/2 < 0$ on $(2,1,0,0)^{\mathsf{T}}$ | Gleason positivity closure requires the full continuum frame bundle $S^{d-1}$ for $d \ge 3$ | Positive-semidefinite cone requirement ($\rho \succeq 0$) and real-symmetric vs. complex-Hermitian quadratic carrier |
| `QM-211` cyclotomic clock tower and unitary steps | Finite spectral projection $U = \sum_k \lambda_k P_k$ over $\mathbb{Q}(\zeta_{24})$ ($F_4$ multiplicities $[2,1,1,0]$); $2^{|\{k : m_k > 0\}|}$ diagonal phase-choice unitary square roots within a fixed spectral decomposition (while sectors with $m_k \ge 2$ admit continuous unitary square-root families inside $\mathrm{U}(m_k)$); clock refinement iff $m \mid m'$; stochastic swap has $4$ unitary half-steps over $\mathbb{Q}(i)$ and $0$ real or stochastic half-steps | Direct limit $\varinjlim_m \frac{1}{m}\mathbb{Z}/\mathbb{Z} = \mathbb{Q}/\mathbb{Z}$, metric completion to $\mathbb{R}$, and Stone's theorem | Strong continuity, physical action scale $\hbar$, and coherent branch selection across refinements |
| `QM-212` dressed Symanzik graph polynomial and QED $g-2$ | Exact spanning-tree polynomial $\mathcal{U}_G(x) = \sum_{T} \prod_{e \notin T} x_e$ on $L = 1, 2, 3$ loop graphs with $\deg = L$; vertex dressing $C = d_0 \phi$ preserves cycle holonomy and $\mathcal{U}_G$; rational interval enclosure of $a_e^{(1,2,3)}$ to $12$ decimal places (width $\le 10^{-15}$, asserted in Python; the coefficients $c_2$, $c_3$ and $\alpha^{-1}$ are typed-in literature constants) | Period-integral brackets for $\pi, \zeta(2), \zeta(3), \zeta(4), \zeta(5), \ln 2, a_4$ and truncated loop order $L \le 3$ | Feynman parameter integration measure, UV renormalization subtraction, and external $\alpha^{-1}$ input |
| `QM-213` substantial vs. artificial and hierarchical non-Abelian DFM | Patch-cohomology separation of artificial (`LocalGreen` + `GlobalGreen`) vs. substantial (`LocalGreen` + `GlobalRed`) dressings; two-stage Borel factorization $N \triangleleft B_2(\mathbb{Q})$ with quotient $B_2/N \cong T_2$; exact $B_2/N$-covariance of dressed curvature $K^u = bA^u + A^u \smile A^u$ and discrete Bianchi identity $D_{A^u}K^u = 0$ on $P_5$ | None required for finite poset/cell-complex carriers over $\mathbb{Q}$ | Non-Abelian fiber dimension $d \ge 2$, normal subgroup filtration $N \triangleleft B$, and spanning-tree gauge choice $T \subset E(G)$ |
| `QM-214` second Symanzik 2-forest polynomial $\mathcal{F}_G$, DFM momentum routing, and BPHZ forest subtraction | Combinatorial 2-forest sum $\mathcal{F}_0(\alpha; q) = \sum_{(F, V_1, V_2)} (\prod_{e \notin F}\alpha_e)\|\sum_{v \in V_1} q_v\|^2$ equals Kirchhoff-Schur complement $\mathcal{U}_G \tilde{q}^{\mathsf{T}} (L_G^{(0)})^{-1}\tilde{q}$ and DFM tree-routing loop completion across all $8$ diamond spanning trees; Zimmermann BPHZ forest sum $\sum_{\mathfrak{F}} \prod_{\gamma \in \mathfrak{F}}(-T^{\omega(\gamma)})$ cancels $(\lambda_1, \lambda_2) \to (0, 0)$ UV boundary poles over $\mathbb{Q}$ | Schwinger-parameter period quadrature of the BPHZ-subtracted regular rational integrand | External renormalization point $\mu^2$, spacetime dimension $D = 4$ entering $\omega(\gamma)$, and physical mass parameters $m_e^2$ |
| `QM-215` Dirac / Kulish–Faddeev dressed matter and Clifford Ward–Takahashi $Z_1 = Z_2$ | $C\ell_{1,3}(\mathbb{Q}(i))$ anticommutation $\{\gamma^\mu, \gamma^\nu\} = 2\eta^{\mu\nu}I_4$; spanning-tree fermion dressing $\Psi_v = u_T[U](v)^{-1}\psi_v$ restores $\mathrm{U}(1)$ gauge invariance of $\langle\bar{\Psi}_y, \Psi_x\rangle$ across all $8$ diamond trees; 1-loop integrand Ward–Takahashi $q_\mu\mathcal{I}_\Lambda^\mu = \mathcal{I}_\Sigma(p,k) - \mathcal{I}_\Sigma(p+q,k)$ and $\mathcal{I}_\Lambda^\mu(p,p;k) = -\partial_{p_\mu}\mathcal{I}_\Sigma(p,k)$ in $M_4(\mathbb{Q}(i))$ give $Z_1 / Z_2 = 1$; exact IR cutoff $\lambda_{\mathrm{IR}}$ and pole $\varepsilon_{\mathrm{IR}}^{-1}$ cancellation | Certified `BigRational` / `RationalInterval` enclosure of the Kulish–Faddeev soft-photon attenuation factor $\mathcal{S}_{\mathrm{KF}} = 0.997892261461\ldots$ to $12$ decimal places (width $< 10^{-14}$) at $v = 3/5$, $2\Delta E / m = 1/2$ | External fine-structure constant $\alpha^{-1}$, fermion mass $m$, and soft-photon detector resolution $\Delta E / m$ |
| `QM-216` 1-loop QED vacuum polarization $\Pi_R(q^2)$, running $\alpha_{\mathrm{eff}}(q^2)$, and Uehling / Lamb shift | Transverse Ward projector $P_T^{\mu\nu}(q) = \eta^{\mu\nu} - q^\mu q^\nu / q^2 \in M_4(\mathbb{Q})$ ($q_\mu P_T^{\mu\nu} = 0$, $P_T^2 = P_T$, $\operatorname{tr}(P_T) = 3$); exact $4 \times 4$ Clifford Dirac trace on the 1-loop bubble numerator in $M_4(\mathbb{Q}(i))$; Symanzik bubble reduction $\mathcal{U}_{G_{\mathrm{bub}}}(x, 1-x) = 1$, $\mathcal{F}_{G_{\mathrm{bub}}} = m^2 - x(1-x)q^2$; BPHZ on-shell subtraction $\Pi_R(q^2) = \Pi(q^2) - \Pi(0)$ cancelling $\Lambda^2$; Feynman-parameter moments $M_n = ((n+1)!)^2 / (2n+3)!$ ($M_1 = 1/30 \implies$ Uehling slope $1/15$, $M_2 = 1/140$, $M_3 = 1/630 \implies 1/945$); Hydrogen $2S_{1/2}$–$2P_{1/2}$ rational contact sum $5/6 + 1/8 - 1/5 = 91/120$ (self-energy $5/6$, removal of the $2P_{1/2}$ anomalous-moment term $-1/8$, Uehling $-1/5$; equal to the QM-224 constant) | Certified `BigRational` / `RationalInterval` enclosures to $12$ decimal places (width $< 10^{-14}$) for $\Pi_R(-9m^2/4) = -0.000284802666\ldots$, $\alpha_{\mathrm{eff}}^{-1}(-9m^2/4) = 136.996970947974\ldots$, and Uehling $2S_{1/2}$–$2P_{1/2}$ shift $-27.128756729153\ldots\,\mathrm{MHz}$ | External fine-structure constant $\alpha^{-1}$, electron Compton frequency $m_e c^2 / h$, and relativistic Bethe logarithm $\ln k_0(n,l)$ |
| `QM-217` Exact $\mathfrak{su}(2)$ Kravchuk harmonic oscillator and $\mathfrak{so}(4)$ Pauli–Runge–Lenz Hydrogen spectrum | $\mathfrak{sl}(2, \mathbb{Q})$ Kravchuk oscillator ($N = 2j \in \{1,2,3,4\}$) with $G$-metric adjointness $J_+^{\mathsf{T}} G = G J_-$, Casimir $C_2 = j(j+1)I_{2j+1}$, equidistant spectrum $H_{\mathrm{osc}} = \operatorname{diag}(1/2, 3/2, \dots, 2j+1/2)$, ground-state Robertson–Schrödinger saturation $\langle Q^2\rangle_0\langle P^2\rangle_0 = 1/16 = \frac{1}{4}|\langle J_z/(2j)\rangle_0|^2$, and Kravchuk polynomial orthogonality $\sum_x \binom{N}{x}K_k K_{k'} = 2^N\binom{N}{k}\delta_{k,k'}$; $\mathfrak{so}(4) \cong \mathfrak{su}(2)_A \oplus \mathfrak{su}(2)_B$ Hydrogen shell $\mathcal{H}_n = V_j \otimes V_j$ ($n = 2j+1 \in \{1,2,3,4\}$, $\dim = n^2$) with Pauli constraint $\mathbf{L}\cdot\mathbf{K} = 0$, Casimir $C_2(\mathfrak{so}_4) = (n^2 - 1)I_{n^2}$, Balmer–Rydberg spectrum $E_n / E_{\mathrm{Ryd}} = -1/n^2 \in \{-1, -1/4, -1/9, -1/16\}$ (Lyman-$\alpha$ jump $3/4$, Balmer-$\alpha$ jump $5/36$), $\operatorname{tr}(\mathbf{L}^2) = n^2(n^2-1)/2 \in \{0, 6, 36, 120\}$, and $n=2$ projectors $\Pi_{2S} = I_4 - \frac{1}{2}\mathbf{L}^2$ ($\operatorname{tr}=1$), $\Pi_{2P} = \frac{1}{2}\mathbf{L}^2$ ($\operatorname{tr}=3$) with Dirac fine-structure degeneracy $C_{\mathrm{FS}}(2S_{1/2}) = C_{\mathrm{FS}}(2P_{1/2}) = -5/128$ lifted by radiative contact coefficient $91/120$ | Certified `BigRational` / `RationalInterval` enclosures to $12$ decimal places (width $< 10^{-14}$) for gross Lyman-$\alpha$ frequency $2467.381467264629\ldots\,\mathrm{THz}$ and $2S_{1/2}$–$2P_{1/2}$ radiative contact splitting $617.179215588248\ldots\,\mathrm{MHz}$ | External fine-structure constant $\alpha^{-1}$, electron Compton frequency $m_e c^2 / h$, and relativistic Bethe logarithm $\ln k_0(n,l)$ |
| `QM-218` Relational Page–Wootters clock dressing, $\mathbb{Q}(\zeta_8)$ Tsirelson SOS bound, and $(\mathbb{Z}_3)^2$ Weyl–Wigner phase space | Page–Wootters history shift $W = S_C \otimes U_S \in \mathrm{U}(8, \mathbb{Q}(i))$ ($W^4 = I_8$), static constraint projector $\Pi_{\mathrm{PW}} = \frac{1}{4}\sum_{k=0}^3 W^k$ ($C_{\mathrm{PW}}\Pi_{\mathrm{PW}} = 0$, $\operatorname{tr}(\Pi_{\mathrm{PW}}) = 2$), DFM clock dressing $D^\dagger W D = S_C \otimes I_2$, and relational observables $\mathcal{O}_{\mathrm{rel}}(\tau; O_S)$ reproducing $\langle\sigma_x\rangle_\tau = (1,0,-1,0)$ and $\langle\sigma_y\rangle_\tau = (0,1,0,-1)$ on static $|\Psi_{\mathrm{hist}}\rangle$; classical CHSH polytope bound $2$ ($16$ vertices) vs. $\mathbb{Q}(\zeta_8)$ ($s_2 = z - z^3$, $s_2^2 = 2$) Landau identity $\mathcal{B}_{\mathrm{CHSH}}^2 = 4I_4 - [A_0,A_1][B_0,B_1]$ and SOS decomposition $4I_4 - s_2\mathcal{B}_{\mathrm{CHSH}} = W_1^\dagger W_1 + W_2^\dagger W_2$ with $\mathcal{B}_{\mathrm{CHSH}}|\Phi^+\rangle = 2s_2|\Phi^+\rangle$; $(\mathbb{Z}_3)^2$ phase-point operators $A(q,p) \in M_3(\mathbb{Q}(\zeta_3))$ with exact line marginals and Wigner negativity $W_{|0\rangle - |1\rangle}(2,0) = -1/3 < 0$ ($\mathcal{N}_{\mathrm{Wigner}} = 2/3$) | Self-certified rational bracket $\mathrm{lo}^2 \le 2 \le \mathrm{hi}^2$ over $\mathbb{Q}$ enclosing $2\sqrt{2} = 2.828427124746\ldots$, Bell excess $2\sqrt{2} - 2 = 0.828427124746\ldots$, and $\sqrt{2}/2 = 0.707106781186\ldots$ to $12$ decimal places (width $< 10^{-14}$) | Zero external constant imports; only unbounded continuum time $t \in \mathbb{R}$ and $L^2(\mathbb{R})$ phase space lie outside the finite cyclic carrier $(\mathbb{Z}_d)^2$ |
| `QM-219` Foundational derivation closure: bipartite composition triad, $5 \times 5$ proxy-predicate separation, and $\mathbb{Z}[\zeta_{12}]$ Sorkin readout classification | Bipartite ($d_A = d_B = 2$) separation of direct sum ($3+3=6$ local parameters, $S_{\mathrm{CHSH}}^2 \le 4$), tensor product ($3+3+9=15$ local-tomography parameters, Tsirelson $S_{\mathrm{CHSH}}^2 = 8$), and PR box ($S_{\mathrm{PR}}^2 = 16 > 8$, violating Landau/SOS); $5 \times 5$ countermodel matrix $\mathcal{M}_{-207\dots-211}$ separating the five finite diagnostic proxy predicates (`AdmitsImport` in `FiniteQM.lean`), accompanied by the explicit Born-vs-quartic divergence on $\psi=(3/5,4/5,0,0)^{\mathsf{T}}$ ($\operatorname{tr}(\rho E_0)=9/25 \neq 81/625$, basis sum $337/625 \neq 1$, renormalized $81/337 \neq 9/25$) and the $3$-ray positivity vs. full-PSD witness $\rho_{\mathrm{alt}} = \begin{pmatrix}1/2 & -3/4 \\ -3/4 & 1/2\end{pmatrix}$ ($\det = -5/16 < 0$); $\mathbb{Z}[\zeta_{12}]$ unit identity $(\zeta - 1)(-\zeta^2 - \zeta^3) = 1$ forcing $L \equiv 0$, rank-$8$ / nullity-$2$ $\mu_{12}$-action on $\operatorname{Sym}^2(\mathbb{Q}^4)$ spanned by $(N_0, N_1)$ where $R_{A,B}(x) = A N_0(x) + B N_1(x)$ ($A=\alpha+\beta$, $B=\sqrt{3}(\alpha-\beta)$) is $\mathbb{Q}$-valued for all $(A,B)\in\mathbb{Q}^2$ and positive definite iff $A > 0$ and $B^2 < 3A^2$ (leading Gram minors on $1,\zeta,\zeta^2,\zeta^3$ are $A$, $(4A^2-B^2)/4$, $A(3A^2-B^2)/4$, $(3A^2-B^2)^2/16$; $(A,B)=(1,1)$ gives an integer-valued positive-definite counterexample with minors $(1,3/4,1/2,1/4)>0$ and unequal unit weights $R_{1,1}(v_+)=11 \neq 3=R_{1,1}(v_-)$), while Galois invariance under $\sigma(\zeta_{12})=\zeta_{12}^5$ ($\sigma(\sqrt{3})=-\sqrt{3}$) selects $B = 0 \iff \alpha = \beta$ | Self-certified rational bracket $\mathrm{lo}^2 \le 3 \le \mathrm{hi}^2$ over $\mathbb{Q}$ enclosing $\sqrt{3} = 1.732050807568\ldots$, $2 + \sqrt{3} = 3.732050807568\ldots$, and $2 - \sqrt{3} = 0.267949192431\ldots$ to $12$ decimal places (width $< 10^{-14}$) | Bipartite local tomography + joint PSD cone (`FQM-COMPOSITION-IMPORT`), full semantic import independence beyond proxy predicates, and Galois/automorphism invariance selecting $\alpha = \beta$ |
| `QM-220` Finite electroweak $\mathrm{SU}(2)_L \times \mathrm{U}(1)_Y \to \mathrm{U}(1)_{\mathrm{EM}}$ DFM dressing, Weinberg projectors, custodial $\rho_{\mathrm{EW}} = 1$, and $\mathrm{U}(1)_Y^3$ anomaly cancellation | Doublet dressing $U(\alpha, \beta) \in M_2(\mathbb{Q}(i))$ eliminates all $3$ real Goldstone modes via $\Phi^u = U(\alpha,\beta)^\dagger(\alpha,\beta)^{\mathsf{T}} = (0,1)^{\mathsf{T}}$ when $|\alpha|^2 + |\beta|^2 = 1$ and leaves the dressed vacuum $\Phi^u$ invariant under the unbroken electric charge generator $Q_{\mathrm{EM}} = T_3 + Y = \operatorname{diag}(1,0)$ ($Q_{\mathrm{EM}}\Phi^u = 0$, while $[U(\alpha,\beta), Q_{\mathrm{EM}}] \neq 0$ for $\alpha \neq 0$); neutral mass matrix $M_0^2 = \frac{v^2}{4}\begin{pmatrix}g^2 & -gg' \\ -gg' & g'^2\end{pmatrix}$ has $\det(M_0^2) = 0$, $\operatorname{tr}(M_0^2) = M_Z^2$, orthogonal Weinberg projectors $P_\gamma, P_Z \in M_2(\mathbb{Q}(g,g'))$, and custodial $\rho_{\mathrm{EW}} = M_W^2 / (M_Z^2 \cos^2\theta_W) = 1$ vs. a pure $Y=1$ triplet vacuum value, for which $\rho_{\mathrm{EW}} = 1/2 \neq 1$ (no mixed doublet-triplet formula is implemented); one-generation Standard Model chiral hypercharges cancel $[\mathrm{SU}(3)_c]^2\mathrm{U}(1)_Y$, $[\mathrm{SU}(2)_L]^2\mathrm{U}(1)_Y$, $[\mathrm{grav}]^2\mathrm{U}(1)_Y$, and $\mathrm{U}(1)_Y^3$ at $N_c = 3$, while $[\mathrm{SU}(2)_L]^2\mathrm{U}(1)_Y$ ($-1/3$) and $\mathrm{U}(1)_Y^3$ ($+1/2$) fail at $N_c = 1$ | Certified `BigRational` / `RationalInterval` enclosures to $12$ decimal places (width $< 10^{-14}$) at the exact rational samples $\sin^2\theta_W \in \{9/25, 3/8\}$ used in the controls; no enclosure at $\sin^2\theta_W = 23122/100000$ is implemented | External vacuum expectation value $v$, weak mixing parameter $\sin^2\theta_W$, and empirical Yukawa couplings |
| `QM-221` 1-loop $\mathfrak{su}(3)_c$ QCD Gross–Wilczek–Politzer $\beta_0 = 11 - \frac{2}{3}n_f$, 2-loop Banks–Zaks ratio $1/302$, and Wilson-loop Creutz confinement witness | Rational-weighted Gell-Mann generators $\tilde{T}_a \in M_3(\mathbb{Q}(i))$ with weights $w = (1,1,1,1,1,1,1,1/3)$ satisfy $9 \times 9$ Fierz completeness $\sum_a w_a (\tilde{T}_a)_{ij}(\tilde{T}_a)_{kl} = \frac{1}{2}\delta_{il}\delta_{kj} - \frac{1}{6}\delta_{ij}\delta_{kl}$, $C_F = \frac{4}{3}I_3$, $C_A = 3$, singlet attraction $-4/3 < 0$ vs. octet repulsion $+1/6 > 0$ ($\operatorname{tr} = 8(1/6) - 4/3 = 0$), and $512$ Jacobi triples; $\beta_0(n_f) = 11 - \frac{2}{3}n_f > 0$ for $0 \le n_f \le 16$ ($\beta_0(16) = 1/3$, $\beta_0(17) = -1/3$) and $\beta_1(n_f) = 102 - \frac{38}{3}n_f$ give Banks–Zaks ratio $-\beta_0(16)/\beta_1(16) = 1/302 > 0$; on the $3 \times 3$ planar grid ($V=9, E=12, T=8, b_1=4$), Creutz ratio $\chi(R,T)$ isolates $u_\sigma$ under area-law $W_{\mathrm{area}}(R,T) = C u_p^{2(R+T)}u_\sigma^{RT}$ and gives $1$ under perimeter-law $W_{\mathrm{perim}}(R,T) = C u_p^{2(R+T)}$ | Certified `BigRational` / `RationalInterval` enclosures to $12$ decimal places (width $< 10^{-14}$) for strong-coupling string tension $\sigma a^2 = 2\ln 3 = 2.197224577336\ldots$ and 1-loop running $\alpha_s$ ($0.103072040480\ldots$ and $0.091557149048\ldots$) at $n_f = 5$, $\alpha_s(M_Z^2) = 1179/10000$ | Non-perturbative continuum Yang–Mills mass gap in $D = 4$, physical reference coupling $\alpha_s(M_Z^2)$, and the lattice coupling $\beta = 2$ ($u = 1/9$) with the area law behind the Creutz witness |
| `QM-222` Spanning-tree Gribov-copy-free non-Abelian dressing and discrete Regge hinge curvature | Unique spanning-tree trivialization of non-Abelian graph connections vs. lattice Landau-gauge Gribov copies on the 4-vertex diamond graph ($64 = 4^3$ anchored copies); rational boost-composition hinge holonomies (trace $16/3$ in 4D, $10/3$ in the boost plane) and a telescoping Bianchi product over $\mathbb{Q}$ | None required for finite simplicial / graph carriers over $\mathbb{Q}$ | Choice of spanning tree $T \subset E(G)$ and continuum metric identification |
| `QM-223` Finite-graph $\operatorname{Conf}_2^{(2)}(G)$ square 2-complex spin-statistics, Pauli exclusion, and shell closures | Square 2-complex $\operatorname{Conf}_2^{(2)}(G)$ homology over $\mathbb{Q}$ and $\mathbb{F}_2$: $P_3$ has $(V,E,F_\square)=(3,2,0)$, $b_1^{(2)}=0$; star $Y=K_{1,3}$ has $(6,6,0)$, $b_1^{(2)}(\mathbb{Q})=b_1^{(2)}(\mathbb{F}_2)=1$, $\operatorname{tors}_{\mathbb{Z}_2}=0$; $C_4$ has $(6,8,2)$, $b_1^{(1)}=3$, $\operatorname{rank}(\partial_2)=2$, $b_1^{(2)}(\mathbb{Q})=b_1^{(2)}(\mathbb{F}_2)=1$, $\operatorname{tors}_{\mathbb{Z}_2}=0$; planar 3-connected $K_4$ has $(6,12,3)$, $b_1^{(1)}=7$, $\operatorname{rank}(\partial_2)=3$, $b_1^{(2)}(\mathbb{Q})=b_1^{(2)}(\mathbb{F}_2)=4$, $\operatorname{tors}_{\mathbb{Z}_2}=0$ ($H_1 \cong \mathbb{Z}^4$); nonplanar 3-connected $K_5$ has $(10,30,15)$, $b_1^{(1)}=21$, $\operatorname{rank}_{\mathbb{Q}}(\partial_2)=15$, $\operatorname{rank}_{\mathbb{F}_2}(\partial_2)=14$, $b_1^{(2)}(\mathbb{Q})=6$, $b_1^{(2)}(\mathbb{F}_2)=7$, $\operatorname{tors}_{\mathbb{Z}_2}=1$ ($H_1 \cong \mathbb{Z}^6 \oplus \mathbb{Z}_2$; whether the exchange loop represents the $\mathbb{Z}_2$ class is not established here, and Lean shows only $\chi^2 = 1 \iff \chi \in \{+1,-1\}$ over $\mathbb{Q}$ from supplied $(V,E,F)$ counts); Slater determinant vanishing on equal orbitals, Jordan–Wigner CAR $c_i^2 = 0$, HBT factor $2$, and shell capacities $2n^2 = (2,8,18,32)$ with noble-gas closures $Z \in \{2,10,18,36,54,86,118\}$ (Lean checks the closures through $Z = 86$) | None required (exact combinatorial and integer/rational homology identities) | 3D orbital energy ordering $(n+l, n)$ beyond hydrogenic degeneracy |
| `QM-224` & `QM-225` Relativistic Dirac–Coulomb fine structure, Lamb shift, and Helium / RHF screening | $n=2$ Dirac–Coulomb coefficients $c_{2,1/2}^{(4)} = 5/128$ ($2S_{1/2}$ kinetic $13/128$ + Darwin $-8/128$ = $2P_{1/2}$ kinetic $7/384$ + spin–orbit $8/384$) and $c_{2,3/2}^{(4)} = 1/128$, splitting $\Delta c_{\mathrm{FS}}^{(4)} = 1/32$; Lamb contact sum $5/6 - 1/5 + 1/8 = 91/120$; Helium Kellner optimum $E_{\mathrm{He}}(27/16) = -729/256\,E_h$ with $2T+V=0$, $1s2s$ exchange $K_{1s2s} = 32/729\,E_h > 0$, and $\ell_1$-contractive affine Clementi–Slater screening relaxation ($\lambda = 1/4$) | Certified rational brackets for $2P_{3/2}$–$2P_{1/2}$ splitting ($[10949.28, 10949.29]\,\mathrm{MHz}$), $2S$–$2P$ Bethe logarithm $\ln k_0(2S) - \ln k_0(2P) \in [2.841786, 2.841787]$ yielding pure 1-loop non-recoil shift $[1052.19, 1052.20]\,\mathrm{MHz}$ + higher-order $[5.645, 5.655]\,\mathrm{MHz} \subset [1057.70, 1057.95]\,\mathrm{MHz}$, and 4-term Hylleraas Helium ground state ($[-2.9038, -2.9024]\,E_h$) | External $\alpha^{-1}$, Rydberg energy, Bethe logarithm $\ln k_0(n,l)$, higher-order $\mathcal{O}(\alpha(Z\alpha)^5)$ / 2-loop / recoil / proton-radius remainder, and empirical Clementi–Slater screening constants $\sigma$ |
| `QM-226`–`QM-228` Tree-level QED Klein–Nishina / Bhabha / Møller, chiral $V-A$ muon decay / CKM, and ABJ / Gell-Mann–Okubo | Klein–Nishina ratio $R(x,u) = \frac{1}{2}\eta^2(\eta + \eta^{-1} - (1-u^2))$ ($R(x,1)=1$, Thomson $\frac{3}{8}(1+u^2)$ normalized to $1$); $s \leftrightarrow u$ crossing $M_{\mathrm{M\o ller}}(s,t,u) = M_{\mathrm{Bhabha}}(u,t,s)$ vs. $s \leftrightarrow t$ counterexample at $(5,-2,-3)$; Weyl-basis $P_L + P_R = I_4$, $P_L P_R = 0$; muon phase polynomial $f_0(x) = (1-x)(1-7x-7x^2+x^3)$; Cayley CKM $V = (I-A)(I+A)^{-1} \in \mathrm{U}(3,\mathbb{Q}(i))$ with $z_1+z_2+z_3=0$ and $J \neq 0$; ABJ factor $S(3)/S(1) = 3 \implies \Gamma(3)/\Gamma(1) = 9$; polynomial Gell-Mann–Okubo octet ($2(M_N+M_\Xi) = 3M_\Lambda + M_\Sigma$) and decuplet equal-spacing identities | Machin $\pi$, atanh $\ln x$, and integer-sqrt rational enclosures for $G_F/(\hbar c)^3 \in [1.16638176, 1.16638177]\times 10^{-5}\,\mathrm{GeV}^{-2}$ and $\Gamma(\pi^0\to\gamma\gamma)_{N_c=3} \in [7.690, 7.882]\,\mathrm{eV}$ vs. $N_c=1 \in [0.854, 0.876]\,\mathrm{eV}$ | PDG-style rational mass/lifetime inputs, the Wolfenstein parameters $\lambda = 9/40$, $A = 4/5$ that tune the CKM generator, and higher-loop electroweak/QCD corrections |
| `QM-229`–`QM-231` PPN light deflection / perihelion, 3-qubit GHZ/Mermin + Page–Wootters + Kraus phase damping, and QWZ/Haldane Chern parity | Null-probe tracelessness $e\,\eta(k,k) = 0$ vs. dust trace $\rho$; PPN factors $(1+\gamma)/2 = 1$ ($\delta\varphi_{\mathrm{GR}} = 2\delta\varphi_{\mathrm{Newton}}$) and $(2+2\gamma-\beta)/3 = 1$, $\pi$-free Mercury advance $3888000\,GM/(a(1-e^2)c^2)$ arcsec/orbit; 3-qubit GHZ $A_1 A_2 A_3 = -B$ over $\mathbb{Q}(i)$ giving Mermin eigenvalue $4$ vs. exhaustive 64-vertex classical bound $\le 2$; 4-tick Page–Wootters lowering constraint $(I_C\otimes U - S\otimes I_S)|\Psi\rangle = 0$; Pythagorean $(p,r,q)$ Kraus completeness $K_0^\dagger K_0 + K_1^\dagger K_1 = I_2$ with 3-step $(3,4,5)$ coherence $(3/5)^3 = 27/125$; QWZ Dirac-point parity $2C_1(m) \in \{2,-2,0,0\}$ at $m \in \{-1,1,3,-3\}$ and Haldane sign table | Machin $\pi$ rational enclosure for solar-limb deflection $[1.751190, 1.751191]''$ (GR) vs. $[0.875595, 0.875596]''$ (Newtonian) and Mercury centennial advance $42.980654'' \in [42.97, 42.99]''$ | Solar/planetary orbital parameters ($GM_\odot/(c^2 R_\odot)$, $a, e$) and continuum torus integration beyond Dirac-point parity |

Mechanization scope of `QM-213` to `QM-231`. Rows `QM-213`, `QM-214`, `QM-215` and `QM-218` are Rust and Python only; no Lean theorem states them. For `QM-220` Lean covers a real $\mathrm{SO}(2)$ slice of the doublet dressing and one witness; the three-mode Goldstone statement over $M_2(\mathbb{Q}(i))$ is in Python and Rust. For `QM-221` Lean checks six Cartan entries, not the 81-entry Fierz identity. For `QM-222` the Lean statement is a scalar abelian triangle fixture and $2\times2$ boosts. For `QM-229`–`QM-231` Lean states the single-site Pauli products, the Mermin bound over 64 assignments and the Pythagorean Kraus steps; the $8\times8$ GHZ eigenvalue $4$, the Page–Wootters constraint, the CKM Cayley step, $G_F$, the $\pi^0$ widths, the solar enclosures and the Haldane table are Python and Rust only.

This decomposition isolates the exact finite algebraic content from the completion steps and external postulates, and establishes via `QM-219` the pairwise separation of the five finite diagnostic proxy predicates (`FQM-IMPORT-INDEPENDENCE`) alongside the explicit Born-vs-quartic and 3-ray-vs-PSD gap witnesses, the separation of tensor-product composition from direct-sum and PR-box alternatives (`FQM-COMPOSITION-IMPORT`), and the two-parameter $\mathbb{Z}[\zeta_{12}]$ Sorkin $I_3 = 0$ rational readout cone $R_{A,B}$ together with its Galois-invariance selection of equal embedding weights $\alpha = \beta$ (`FQM-QM208-READOUT-CLASS`), while `QM-220` through `QM-231` extend the same finite-algebraic and rational-enclosure discipline to electroweak and strong gauge sectors, square 2-complex configuration-space homology, atomic structure, tree-level QED/weak/hadronic observables, post-Newtonian gravity, 3-qubit GHZ contextuality, and topological Chern parity. It does not derive Gleason's positive half from finite ray sets, Stone's theorem from finite roots of unity, or continuum spacetime from graph combinatorics.

## 6. How to read the publication package

The main paper states current mathematical results and limitations. The
source-notes supplement preserves the paper-by-paper corrections, original
source addresses, and detailed implementation scope. All retained source
manuscripts cited there are included under `sources/original_papers/` in the
paper ZIP. Companion papers used in the current exposition are included under
`companion_papers/`.

The separate code-companion ZIP contains the shared Rust and Lean source trees
in the same relative layout used by their manifests. This split keeps the
scientific paper readable while allowing a reader to inspect and run the
actual code instead of relying on absent repository paths. Section 12 gives
the focused commands and distinguishes mathematical proof, finite replay,
formal checking, and archive custody.

For an unresolved statement, the obligation is unchanged: provide an adequate
written proof, a formal proof of the same statement, or a complete exact finite
argument appropriate to its quantifiers; otherwise restrict it, identify it as
open, or withdraw it. An example test remains evidence only for its stated
inputs.

## 7. Scope limits

- Nothing here derives the Born rule, complex structure, unitarity, tensor
  factorization, or continuous time. Every one of those enters the source papers
  as a **declared import**, and importing a thing is not deriving it.
- A green test suite in this application certifies that its mechanical constraints
  hold — that files exist, commands exit 0, syntax parses, and unit tests execute.
  It does not by itself certify semantic mathematical validity or that prose claims
  are fully entailed by code/proof terms; those boundaries require substantive review.

## 8. Sources, code, and public-record corrections

The companion publication ZIP contains the retained source manuscripts under
`sources/original_papers/`, the source-notes supplement, and the code used by
the package-local reproductions. A separate code-companion ZIP preserves the
shared Rust workspace and the Lean workspace in their repository-relative
locations so the named commands do not depend on files absent from the
download. Section 12 states the exact commands and the limits of the latest
replay.

Two earlier Zenodo records require author-controlled correction before this
edition is promoted. Prepared errata are included locally:

- `docs/zenodo_errata/20683775_erratum.md` narrows the claimed relationship
  between phase averaging, the Born rule, and Hilbert-space emergence;
- `docs/zenodo_errata/20550459_erratum.md` replaces the incorrect centered
  trace-zero dual and records the exact $K_{2,3}$ counterexample.

These files are proposed public-record corrections, not evidence that Zenodo
has already been updated. The source-notes supplement contains the full
version and custody discussion.

## 9. Limits of the proposed finite derivation

An earlier version of this section claimed a complete 50-step derivation, a
minimal ambient carrier, and resolution of every proposed test. The proofs and
computations do not establish those claims, so they are withdrawn. The
historical wording remains available in version control.

| Topic | What the Lean statements cover | What they do not cover |
| --- | --- | --- |
| Carrier labels | Natural-number divisibility, a directed label system, and Gaussian record identities | An actual field colimit, all-target embedding, or minimal carrier |
| Probability and contextuality | Declared squared-norm weights, two Sorkin fixtures, and finite CHSH/parity arithmetic | Quotient-fiber transport, marginal no-signaling, or a derivation of Born weights |
| Cabello witness | Cabello matrix checks and a norm-25 integer partition | Topology or non-Bornian functions on the dense cyclotomic sphere |
| Discrete dynamics | Boolean endomaps, a scaled $2\times2$ Gaussian square root, integer Cayley identities, and integer-labelled records | Continuous Hamiltonians, logarithms, Stone's theorem, or a necessity proof |
| Commutator obstruction | A $2\times2$ integer commutator trace obstruction and one Weyl example | All dimensions and rings, a completion functor, or an exclusive continuum classification |
| Conductor bounds | Divisibility and least common multiples of declared labels | State embeddings, field minimality, or a general stabilizer or unextendible-product-basis theorem |

The Python Cabello witness satisfies the 18-ray/9-context constraints and has
a checked negative eigenvector. The Peres computation checks 33 rays, 72 pairs
and 16 triads; its binary valuation count is zero. Its finite linear system
has rank 16 (`gleason_cyclotomic.py`, exact row reduction). For the constructed function `f=1/3+z`, the residual
`z`, not `f`, is orthogonal to the declared trace-free quadratic rows.
Neither construction is a frame function on a dense sphere.

Python constructs ten bounded triads. Rust's legacy higher-conductor report
checks four rational triads only; its former six additional offers were not
computed and are withdrawn. No cross-language higher-triad parity is claimed.
The topology, rational-sphere colorability, p-adic and nonstandard-model flags
that lacked implementations are now explicitly unknown. Modular witnesses and
four-conductor discriminant checks retain their finite scope.

Preserving an earlier prediction text does not validate its conclusion. The
proposed refusals are not established, and both Gleason-related questions
remain open under explicit conditions. No “probability wall is absolute” or
“completion is necessary” conclusion survives this review.

The strongest result here is a collection of exact finite computations and
scoped Lean theorems under declared carriers and measures. Finite-dimensional
does not mean finite carrier; countable does not mean discrete topology.

## 10. Higher-dimensional bounds and the Tiles construction

Conductor labels here are sufficient declarations for the named objects, not a
search proving minimality. In particular, a generator or parity-check matrix is
not the same object as a normalized state.

- The five-qubit stabilizer generator/projector declaration uses $\mathbb Q(i)$, label 4;
  the Steane parity-check declaration uses $\mathbb Q$, label 1. No normalized-codeword
  carrier or all-stabilizer classification follows.
- The named GHZ and W normalization declarations use labels 8 and 12.
  A seven-qubit W normalization uses the positive root $\sqrt7$, discriminant 28.
- Prime-qudit normalized setting declarations combine roots of unity and
  the positive root $\sqrt p$. At $p=7$ the bound uses 28 and
  $\operatorname{lcm}(120,28)=840$. (The field $\mathbb Q(\sqrt{-7})$ has
  discriminant $-7$, not 28.)
- Collins–Gisin–Linden–Massar–Popescu (CGLMP) setting bounds use
  $\operatorname{lcm}(4d,\operatorname{disc}\mathbb Q(\sqrt d))$; they exclude an
  optimal entangled state's amplitudes. For $d=3,4,5,6,7,8$ the labels are
  respectively 12, 16, 20, 24, 28, 32, giving joint least common multiples
  with 120 of 120, 240, 120, 120, 840, 480.

The Tiles $3\times3$ example is actual matrix data, not a trace-only
assertion. With five unnormalized product vectors $v_i$, it constructs the
rational matrix

$$
\rho=\frac14\left(I_9-\sum_i\frac{v_iv_i^{\mathsf T}}{v_i^{\mathsf T}v_i}\right).
$$

Python and Rust verify mutual orthogonality, trace one, symmetry, the projector
identity `4 rho^2 = rho`, and equality with its partial transpose.
All 32 assignments of local orthogonality conditions are checked by exact
rank-three minors, excluding a nonzero product vector in the complement.
The entanglement reading uses the declared UPB-complement criterion; this is a
deterministic finite certificate, not a Lean UPB theorem or general classifier.
Duplicate and zero product-vector inputs are rejected.

From `python/`, `python -m finite_qm.entrypoints.replay_review_receipts --check`
regenerates both repaired computation receipts byte-for-byte. Receipt identity does not promote the declarations above.

## 11. Principal exact results

This section collects the strongest results that emerged from the exact
finite analysis. The long source-by-source record is in
[`finite_quantum_mechanics_source_notes.md`](../../../dag/derivations/10_finite_qm_core/finite_quantum_mechanics_source_notes.md).
Each result below is stated by its mathematical content. Implementation names
are supplied only as reproduction pointers. The exact certificates for §11.1,
§11.2, §11.3, §11.5 and §11.6 are Rust and Python tests; no Lean theorem in
`lean4/quantum_mechanics` states these results.

### 11.1 Phase-blind descent requires a retained zero point

Let $A$ be a matrix acting on nonzero vectors and let

$$
\pi(c)_g=\frac{|c_g|^2}{\sum_h|c_h|^2}
$$

be the phase-blind population report. A tempting claim says that
$\pi(Ac)$ depends only on $\pi(c)$ exactly when every row of $A$ has at most
one nonzero entry. That claim is false on projective space. A rank-one matrix
such as

$$
A=\begin{pmatrix}1&1\\1&1\end{pmatrix}
$$

sends every non-annihilated input to the same ray even though each row has two
nonzero entries.

The row-sparsity characterization becomes correct when the quotient retains
the zero vector as a distinct output. If two nonzero entries occur in one row,
relative phase can be chosen so that this row cancels for one representative
but not for another representative with the same population report. The
retained zero point detects that annihilation. Conversely, a row-sparse matrix
cannot create such phase-sensitive cross terms. The exact two-dimensional
counterexamples and the zero-retaining proof are replayed in
`phase_blind_quotient` and described in source-notes supplement §11.25.

### 11.2 Trace-zero repair quotients have a scalar-divergence dual

For Hermitian trace-zero edge defects, compare

$$
\Phi_0(\delta)=\inf_{\alpha_v\in\operatorname{Herm}_0(n)}
\sum_e\frac12\|\delta_e-(d_0\alpha)_e\|_1
$$

with the same infimum over all Hermitian vertex potentials. The polar of
$\frac12\|\cdot\|_1$ on $\operatorname{Herm}_0(n)$ is an observable class
modulo scalar identity, with norm

$$
\|[M]\|^*=\lambda_{\max}(M)-\lambda_{\min}(M).
$$

Accordingly, the trace-zero dual requires spectral diameter at most one and
$(d_0^*M)_v\in\mathbb RI$. The all-Hermitian dual instead requires
$\|M_e\|_{\mathrm{op}}\leq1/2$ and $d_0^*M=0$.

On $K_{2,3}$, orient the legs $u\to w_k\to v$ and put
$D_k=3E_{kk}-I$ on $u\to w_k$. Zero repair and the witnesses $D_k/3$ on both
edges of each leg certify

$$
\Phi_0=6.
$$

The all-Hermitian potential
$\alpha_u=0$, $\alpha_v=-I$, $\alpha_{w_k}=D_k$, together with the witnesses
$D_k/4$, certifies

$$
\Phi_{\mathrm{all}}=\frac92.
$$

The complete theorem and dependency-free exact replay are in the companion
paper *Trace-Zero Repair Quotients on a Finite Graph* [13].

### 11.3 CPTP monotonicity selects the trace norm on state differences

For each finite dimension $n$, let $N_n$ be a norm on the real vector space $\operatorname{Herm}_0(n, \mathbb C)$. Suppose

$$
N_m(\Phi(X)) \le N_n(X)
$$

for every CPTP map $\Phi$ from $M_n(\mathbb C)$ to $M_m(\mathbb C)$ and every $X \in \operatorname{Herm}_0(n, \mathbb C)$. Then there is a single $c > 0$ such that $N_n(X) = c \|X\|_1$ on every nonzero such space. The dimension-one space is zero and satisfies the identity trivially.

To prove this, let $X = X_+ - X_-$ be nonzero and set $t = \operatorname{tr} X_+ = \|X\|_1 / 2 > 0$. For any target $Y = Y_+ - Y_-$ with $s = \operatorname{tr} Y_+ \le t$, choose an output density matrix $\tau$ and put

$$
A = \frac{Y_+}{t} + \left(1 - \frac{s}{t}\right)\tau, \qquad B = \frac{Y_-}{t} + \left(1 - \frac{s}{t}\right)\tau.
$$

These are normalized positive states. If $P$ is the positive spectral support projection of $X$, the map

$$
\Phi(T) = \operatorname{tr}(PT)A + \operatorname{tr}((I-P)T)B
$$

is CPTP and satisfies $\Phi(X) = t(A - B) = Y$ exactly. Equal trace norms admit exact transports in both directions, hence the $N$-values are equal. Absolute homogeneity then gives the common constant $c$. This is a theorem on the full stated channel and matrix domain, not a selection of that domain from primitive difference or an assertion that every construction stays inside an arbitrary smaller scalar field. Exact difference-transport examples are in source-notes supplement §11.36.

### 11.4 Full-support Bell tables require positivity, not support alone

Four rational pair distributions can have full support while admitting no
positive common joint law. The supplied qubit construction uses a rational density matrix and $(3,4,5)$-triangle observables and has

$$
S_{\mathrm{CHSH}}=\frac{14}{5}>2.
$$

Every deterministic assignment is compatible with the support, so a
possibilistic classifier returns no obstruction. A positive common
distribution would be a convex combination of the sixteen deterministic
vertices, each of which satisfies $|S|\leq2$; therefore no such distribution
exists. This cleanly separates support gluing from positive probabilistic
extension. The broader contextuality and no-signaling scope is in §13.8.

### 11.5 The Cabello frame polytope has 146 half-integral vertices

Let $v_1,\ldots,v_{18}$ be the eighteen integer rays

$$
\begin{gathered}
(1,1,1,1),\ (1,1,1,-1),\ (1,1,0,0),\ (1,1,-1,-1),\ (1,0,1,0),\ (1,0,0,1),\\
(1,0,0,-1),\ (1,0,-1,0),\ (1,-1,1,1),\ (1,-1,0,0),\ (1,-1,-1,1),\ (1,-1,-1,-1),\\
(0,1,0,1),\ (0,1,0,0),\ (0,1,-1,0),\ (0,0,1,0),\ (0,0,1,-1),\ (0,0,0,1),
\end{gathered}
$$

and let the nine tetrads be their orthogonal four-element subsets. Every ray lies in exactly two tetrads, and the orthogonality graph and tetrad incidence are isomorphic to those of the Cabello configuration [2]. Put $P_i = v_i v_i^T / (v_i^T v_i)$, and let $A$ be its $9 \times 18$ tetrad incidence matrix. The frame polytope is $\mathcal P = \{f \in \mathbb R^{18} : f \ge 0,\ Af = \mathbf 1\}$. Its real-symmetric operator representative $H_f$ is defined by $\operatorname{tr}(H_f P_i) = f_i$. The ten-dimensional real-symmetric projector span and the rank-nine tetrad constraints give the unique trace-one representative.

Every extreme valuation is obtained by covering the nine tetrad vertices with disjoint isolated edges of weight one and odd cycles of weight one half. An exact enumeration yields 146 valuations. Their characteristic polynomials and multiplicities are:

| Multiplicity | Characteristic polynomial of $H_f$ | Smallest eigenvalue |
| :--- | :--- | :--- |
| 24 | $t^2(t-3/2)(t+1/2)$ | $-1/2$ |
| 72 | $t^2(t^2-t-1/4)$ | $(1-\sqrt2)/2$ |
| 2 | $(t-1)^2(t+1/2)^2$ | $-1/2$ |
| 48 | $(t^2-t/2-1/8)^2$ | $(1-\sqrt3)/4$ |

Hence no vertex representative is positive semidefinite; 26 have smallest eigenvalue $-1/2$, and the other 120 have smallest eigenvalue greater than $-1/4$. The complete input, enumeration argument, vertex list and exact reconstruction checks accompany the result. These statements concern the real-symmetric representatives, not arbitrary complex-Hermitian matrices that agree only on the sampled real rays. The enumeration, rank checks, and exact characteristic-polynomial certificates are described in source-notes supplement §11.52.

In the companion `QM-210` finite-map control (`python/finite_qm/use_cases/frame_function_control.py` and `omega_quantum_physics::quantum_import_finite_maps`), exact $\mathbb{Q}$-rank elimination shows that the linear Gleason residual vanishes not only on the full $9$-tetrad Cabello system (rank $9$, affine dimension $9$ inside the $10$-dimensional real-symmetric space $\operatorname{Sym}_4(\mathbb{Q})$) but also on prefixes of $3$ and $6$ tetrads (affine dimensions $7$ and $9$, with projector-span dimensions $8$ and $10$ respectively) and on the $24$-ray Peres configuration ($24$ contexts, rank $15$, affine dimension $9$, projector-span dimension $10$). Every rational frame function on the $6$-tetrad and $9$-tetrad Cabello sets and on the $24$-ray Peres set is represented by a unique trace-one real-symmetric quadratic form $P \mapsto \operatorname{tr}(\rho P)$ on $\operatorname{Sym}_4(\mathbb{Q})$ (while on the $3$-tetrad prefix, $10$ rays span an $8$-dimensional subspace of $\operatorname{Sym}_4(\mathbb{Q})$, leaving a $2$-dimensional real-symmetric annihilator; in $\operatorname{Herm}_4(\mathbb{C})$ of real dimension $16$, any real ray set additionally leaves open the $6$-dimensional imaginary skew-Hermitian subspace $i\mathfrak{so}(4)$). Over $\mathbb{F}_2$, the corresponding $\{0,1\}$ Kochen-Specker assignment systems have ranks $8$ and $14$ with augmented ranks $9$ and $15$, confirming inconsistency by exact parity elimination. What finite ray sets leave open is the positive-semidefinite cone: the rational trace-one matrix $\rho_2$ with rows $(0,-1/4,0,0)$, $(-1/4,1/2,0,1/4)$, $(0,0,1/2,0)$, $(0,1/4,0,0)$ is nonnegative on all $18$ Cabello rays and all $24$ Peres rays (minimum $0$ on both), yet has leading $2 \times 2$ principal minor $-1/16 < 0$ and quadratic value $-1/2$ on $(2,1,0,0)^T$.

### 11.6 A single rational context pair selects $p=2$ among power rules

Consider the positive-power family

$$
P_p(i)=\frac{|c_i|^p}{\sum_j|c_j|^p},\qquad p>0.
$$

For $\psi=(1,1,0)$, compare the standard basis with the rational orthonormal
basis obtained by a $(3,4,5)$ rotation fixing the first coordinate. The shared
ray has weight $1/2$ in the first context and

$$
\frac{1}{1+(3/5)^p+(4/5)^p}
$$

in the second. Agreement is equivalent to
$(3/5)^p+(4/5)^p=1$. The left side is strictly decreasing for $p>0$ and equals
one at $p=2$, so $p=2$ is the unique positive solution. This classifies the
declared power family; it is not a general Gleason theorem. Sorkin's
third-order sum [7] does not make this selection: for the polynomial measures
$(a+b+c)^p$ it vanishes identically at $p=1$, the additive case, and at $p=2$,
the quadratic case (source-notes supplement §11.52, check C46). Exact rational
controls for the integer powers $p = 1, \dots, 4$ accompany the general
monotonicity argument in source-notes supplement §11.58.

## 12. Reproduction and package boundaries

The publication is distributed as two archives with different purposes.

1. The paper archive contains this monograph, the source-notes supplement,
   retained source manuscripts, package-local Python reproductions, exact
   receipts, and checksum manifests.
2. The code-companion archive preserves the shared Rust workspace, the finite
   quantum mechanics native crate and campaign crate, and the Lean workspace in
   their repository-relative locations. Its own manifest binds every member.

The exact filename, byte count, and SHA-256 digest of the code companion are
recorded in `docs/code_companion.md` and bound again by
`CODE_COMPANION.sha256`.

From the extracted code-companion root, the focused trace-zero certificate is
run with

``​`text
cargo test --manifest-path omega_engine/crates_rs/Cargo.toml \
  -p omega_quantum_physics --test channels \
  trace_zero_repairs_need_uncentred_witnesses_on_two_cycles_of_qutrit_defects
``​`

The complete Lean workspace is built with

``​`text
cd lean4/quantum_mechanics
lake build
``​`

The dependency-free replay for the standalone $K_{2,3}$ paper (standard-library
rational arithmetic and focused `pytest` tests) lives in the sibling package
`papers/013_trace_zero_quotient_duality/code` and is not part of this
archive; `companion_papers/trace_zero_quotient_duality_monograph.md` holds the
monograph text only. The paper archive is checked by

``​`text
python scripts/regen_sha256sums.py --check
python verify_deposit.py
``​`

These commands have separate evidence scopes. Exact certificate replay establishes
the displayed finite identities. A Rust or Lean build checks the statements
actually encoded in those sources. Manifest and archive verification establish
byte custody. None of these operations derives the physical premises named in
the manuscript, and this edition does not claim a fresh successful build of
every Rust and Lean target. The full implementation history and per-module
scope are retained in the source-notes supplement.

## 13. The quantum carrier, observer, and measurement problem

### 13.1 The current answer and the questions it leaves open

Our best current answer is a conditional operational account. A quantum carrier
supports the declared states, interactions and effects. An observer specifies
which of those operations are available, how an apparatus registers a result,
and which distinctions its reports must preserve. Measurement couples carriers
and makes information available in a record. A classical description can then
be sufficient for a specified set of questions even while the larger carrier
retains quantum coherence.

That account separates three objects: **the probability distribution of
records, the state conditioned on an obtained record, and one actual event**.
Neither a report label nor a reduced density matrix supplies the last object
by itself. A decision rule evaluates a supplied record; it is not a physical
mechanism that makes a particular outcome occur.

This account does not imply that every observer requires a quantum carrier. Defining
an observer model requires an adequate carrier, but does not determine
complex scalars, a Hilbert space, a tensor product or the Born rule. Those are
currently explicit inputs to the quantum models in this paper.

There are several measurement problems, with different obligations [9]:

- **Carrier and interaction:** why this state space, composition law and
  measuring dynamics are physically appropriate.
- **Preferred records:** which alternatives are distinguishable and stable
  under the actual apparatus and environmental couplings.
- **Probabilities:** why a specified instrument has its stated outcome weights,
  and under which domain and assumptions those weights have a Born form.
- **Definite outcomes:** what accounts for one event rather than the joint
  state or its distribution of possible records.
- **Agreement:** when records from different observers can be compared and
  composed without assigning incompatible experiments an unsupported common
  history.

Decoherence addresses the suppression of accessible interference and the
stability of certain records [8, 10]. It does not, under unitary evolution
alone, select a single event. Our finite account makes this boundary explicit
and offers tests at it; it does not announce a solution to every problem above.

### 13.2 The carrier and the declared observer

A finite-dimensional quantum model may have continuously many states; finite
dimension, a finite presentation and a finite state set are different claims.
In our exact models, entries lie in a declared field such as the Gaussian
rationals or a cyclotomic extension, with a specified conjugation and real
embedding. State admission requires Hermiticity, positivity and trace one.
Effects satisfy the operator inequalities between zero and the identity.
Some spectral operations require scalar extensions or supplied witnesses;
an exact implementation can refuse an unsupported input.

One abstract observer model,
\[
\mathcal O=(K,\mathcal F,\mathcal R,\delta,d_0,d_1,J,\mathcal M,\tau),
\]
names the carrier, local spaces, comparisons, defects, repairs, closure test,
gauge, compatible transformations and decision rule. For a quantum experiment
it also needs a preparation domain, system/apparatus/environment split,
interaction, instrument, accessible effect menu, readout and calibration
conditions. A physical apparatus realizes part of that model; a person or
conscious experience is not a required mathematical component.

One declared obstruction observer uses Hermitian edge defects and
\[
 J_Q(h)=\frac12\sum_e\|h_e\|_1,
 \qquad
 \Phi_Q([\delta])=\inf_\alpha J_Q(\delta-d_0\alpha).
\]
For a finite-dimensional real space of Hermitian edge defects and a linear
repair image, this is the quotient norm induced by $J_Q$; finite dimension
makes that image closed. It does not identify every
formal repair with a realizable quantum operation. Nor is every algebraic
projector a positive or completely positive channel. Positivity, physical
availability and question preservation
must be checked separately.

Observer relativity therefore means that the experiment and evaluation are
specified. It does not mean that an arbitrary decision label changes the
physical state, or that different descriptions license contradictory reports
about the same compatible experiment.

### 13.3 Interaction, readout and conditional updating

On a supplied finite quantum carrier, an instrument has completely positive
maps indexed by record labels. In Kraus form,
\[
 \mathcal I_i(\rho)=\sum_a K_{ia}\rho K_{ia}^{\dagger},
 \qquad
 \sum_{i,a}K_{ia}^{\dagger}K_{ia}=I.
\]
The sum of these maps preserves trace. Given the positive trace pairing,
\[
 E_i=\sum_aK_{ia}^{\dagger}K_{ia},\qquad
 p_i=\operatorname{tr}(E_i\rho)
     =\operatorname{tr}\mathcal I_i(\rho),\qquad
 \rho_i=\mathcal I_i(\rho)/p_i\quad(p_i>0).
\]
The unnormalized maps are linear; normalization is conditional on a
nonzero-probability record. A zero-probability branch has no normalized
conditional state. The non-selective state is the sum of the unnormalized
branches. These identities follow from the declared instrument and pairing;
they are not a reconstruction of either from inscription histories.

For an ideal projective instrument, the Kraus operators are the orthogonal
projectors themselves. This gives the Lüders conditional update and an
idempotent non-selective dephasing channel. General instruments need not be
projective, repeatable or idempotent. An effect specifies an outcome's
probability functional, but does not uniquely specify its disturbance map.
The measuring interaction and record grouping are therefore necessary data.

The exact finite implementation checks these identities and a dilation
for admitted Gaussian-rational inputs. It does not generate one physical
event. Conditional updating answers what follows **if this record occurred**;
it cannot be used as its own explanation of occurrence.

### 13.4 An exact record with recoverable coherence

Take two qubits, a system and an apparatus, with
\[
 |\psi\rangle=\tfrac35|0\rangle+\tfrac45|1\rangle,
 \qquad |A\rangle=|0\rangle.
\]
A controlled-NOT from system to apparatus gives
\[
 |\Psi\rangle=\tfrac35|00\rangle+\tfrac45|11\rangle,
 \qquad \rho_{SA}=|\Psi\rangle\langle\Psi|.
\]
Compare this with the dephased joint state
\[
 \sigma_{SA}=\tfrac9{25}|00\rangle\langle00|
             +\tfrac{16}{25}|11\rangle\langle11|.
\]
Both states give the same system reduction, apparatus reduction and pointer
distribution: the diagonal weights are nine twenty-fifths and sixteen
twenty-fifths. Repeated sharp pointer reads are consistent within the ideal
instrument. This is an available classical record distribution under the
declared pointer readout. It is not a proof that the joint state is the mixture
or that one pointer label was selected.

Their difference has only two nonzero entries, each twelve twenty-fifths,
between the basis vectors labelled 00 and 11. Its eigenvalues are
\[
 \tfrac{12}{25},\quad-\tfrac{12}{25},\quad0,\quad0,
 \qquad
 D_{\rm tr}(\rho_{SA},\sigma_{SA})=\tfrac{12}{25}.
\]
The bounded observable consisting of Pauli X on each qubit distinguishes
them: its expectation is twenty-four twenty-fifths for the coherent state
and zero for the mixture. Alternatively, applying the same controlled-NOT
again recovers the initial coherent system state from the first preparation;
the mixture yields a diagonal system state with the apparatus reset to zero.
The system's Pauli-X readout then distinguishes them by the same amount.

Every matrix entry in this example is rational. Its conclusion depends on
the admitted joint controls. If the apparatus or environment cannot be
controlled coherently, this erasure experiment may be unavailable. Extending
the model with an orthogonal environmental record can remove the coherence
from the system/apparatus reduction while retaining it globally. Losing access
to that distinction explains the adequacy of a reduced description for a
restricted task; it is not a derivation of objective collapse.

### 13.5 When a classical report is sufficient

Let the report be a map from the admissible histories or states to a record
space, and let a protected question have answer map q. Exact sufficiency is
\[
 q=\widehat q\circ p
 \quad\Longleftrightarrow\quad
 p(x)=p(y)\ \Longrightarrow\ q(x)=q(y).
\]
The factor is unique on the report image. Equality of the two maps' fibers
would impose a stronger faithfulness condition; factorization only requires
that the report never identifies different protected answers. For a future
experiment, the answer includes its probabilities or conditional reports,
so present agreement alone may be insufficient.

For a supplied nonempty effect menu, denoted separately from the compatible
transformation class by \(\mathcal E_{\rm adm}\), define accessible
distinguishability by
\[
 D_{\mathcal E_{\rm adm}}(\rho,\sigma)
   =\sup_{E\in\mathcal E_{\rm adm}}
      |\operatorname{tr}(E(\rho-\sigma))|.
\]
It is bounded by trace distance. The full complex effect domain implies
equality; a restricted menu also attains equality if it contains an optimal
distinguishing effect for the given pair. An arbitrary finite menu need not.
A classical
description is adequate at a declared tolerance only when it preserves the
protected answers under the admitted preparations, future controls, readouts
and time horizon. If a later control converts a discarded phase into a
readable population, the original population report was not dynamically
sufficient. An algebraic completion may require observables the apparatus
cannot measure jointly or cannot access at all.

A sharp pointer record algebra generated by orthogonal projectors is
commutative. The complete quantum algebra containing it need not be; even the
block-diagonal fixed-point algebra of dephasing can retain noncommuting
degrees of freedom within a higher-rank block. Thus a classical record can
be a subalgebra of a quantum carrier, rather than a moment at which the entire
carrier becomes classical. Its preferred basis comes from a specified
coupling and stability criterion. A degenerate coupling does not choose a
unique basis without further apparatus information.

The existing
[finite sufficient-record derivation](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/0a010adb194d217fa1079be1bdb53a287635e072/research/quantum_to_classical_descent/README.md)
establishes static factorization and invariant-row-space completion on its
declared linear carriers. It also distinguishes autonomous expectation
coordinates from jointly sharp measurements and from a realized event.
Its finite certificates and conditional analytic bounds retain those premises.

### 13.6 Outcomes, observer agreement and the remaining boundary

There is a useful elementary restriction on a density-only deterministic
outcome rule. Suppose an affine map sends every density state to a vertex
of a classical probability simplex and sends two pointer eigenstates to
distinct vertices. On their equal mixture, affinity requires the midpoint
of those vertices, which is not a vertex. No such map satisfies all three
requirements. This argument assumes the density state is the complete input
and classical mixing is represented affinely. It does not exclude an
additional configuration, a stochastic event law, a relative-branch account
or another explicitly enlarged carrier.

Different interpretations provide different further premises. A definite
configuration account supplies variables and dynamics beyond the density
description; an objective-collapse account modifies dynamics; a relative-state
account changes how outcomes are associated with observers and branches;
an operational account can take outcome occurrence as a primitive. These
are distinct positions, not alternative names for the same derived theorem.
None follows solely by assigning a software label or discarding an environment.

Records from multiple observers require compatible instruments, a declared
comparison protocol and retained history. Separate outcome tables do not
automatically admit a common nonnegative joint assignment across incompatible
contexts. Conversely, contextuality does not prevent agreement on compatible
pointer records. An observer who performs a coherent erasure has changed the
experiment relative to one who preserves and rereads the mark; a comparison
must include that change rather than merge both into an undeclared history.

Our current answer therefore explains, under supplied quantum premises,
how interactions furnish record probabilities, why particular reduced
descriptions can be adequate and stable, and how conditional updates compose.
It leaves two foundational burdens explicit: deriving the operational carrier
from native histories, and accounting for actual outcome occurrence under a
stated ontology or event law. Both questions remain open.

### 13.7 Testing two foundational carrier types

Begin with the hypothesis that a quantum carrier and a classical carrier are
distinct foundational types. The claim becomes testable only after declaring
their state spaces, readouts, allowed transfers and composition. Calling the
types distinct does not specify a prediction. Conversely, embedding a classical
register into a quantum matrix algebra does not prove that only quantum things
exist. We separate the following versions of the hypothesis.

| Hypothesis | Finite operational content | Result here |
|---|---|---|
| Two types coexist | Quantum systems and classical registers have their own admitted states and transfers. | Consistent hybrid models exist; the bare claim is not refuted. |
| A population record is the complete future carrier | Presently equal populations imply equal answers after every admitted control. | Refuted on the declared coherent-control protocol below. |
| Classical storage faithfully replaces quantum storage | Positive, normalized encoding and retrieval preserve arbitrary unknown qubit inputs. | Refuted by the sharp four-state bound below. |
| Additional classical variables explain quantum predictions | An enlarged classical description may depend on preparation, context, hidden variables or nonlocal dynamics. | Not excluded by the storage bound; its own premises and predictions must be tested. |
| The full quantum carrier is all that exists | No additional ontology is needed or exists. | Operational sufficiency does not decide this ontological assertion. |

**A consistent two-type countermodel.** Let
\[
 \mathcal A=\bigoplus_{\lambda=1}^{m}M_2(\mathbb C).
\]
A state is a tuple \((\rho_\lambda)_\lambda\), with each block positive and
\[
 \sum_\lambda\operatorname{tr}\rho_\lambda=1.
\]
Effects are tuples \(0\le E_\lambda\le I\); their probabilities are
\[
 \sum_\lambda\operatorname{tr}(E_\lambda\rho_\lambda).
\]
The center carries a
classical label, while each block retains noncommuting qubit observables.
Stochastic label changes and within-block quantum channels furnish consistent
finite operations. A normalized POVM and supplied density preparations give
the block transfer
\[
 \rho_\lambda=\operatorname{tr}(F_\lambda\rho)\sigma_\lambda.
\]
Summing the blocks discards the label.
The model can be presented over \(\mathbb Q(i)\) on its exact finite fixtures.

This is a genuine restriction of the full \(M_{2m}\) quantum model if
coherences and controls between label blocks are prohibited. Its matrix
embedding does not remove that restriction or decide its ontology. It also
supplies a distribution on labels, not a derivation of one occurring event.
Thus the existence of two operational types is mathematically consistent.
A claim that a particular apparatus must inhabit such a restricted type needs
evidence for the prohibited coherences and controls.

**Present equality is not future equality.** In the declared qubit basis let
\[
 |\psi_\pm\rangle=\tfrac35|0\rangle\pm\tfrac45|1\rangle,
 \qquad
 U=\begin{pmatrix}3/5&4/5\\-4/5&3/5\end{pmatrix}.
\]
Both states have population report \((9/25,16/25)\), but after the same
available unitary \(U\), the probability of the first basis outcome is
respectively \(1\) and \(49/625\). A model that identifies these states as the
same complete state cannot predict both answers using only that record.
Dephasing them to the same diagonal density operator makes their future
answers equal; it has changed the state, rather than faithfully retained the
discarded phase. This establishes that the population report is insufficient for
that future question. It does not rule out classical storage of additional
variables, nor assume that the displayed control is available in every device.

**A sharp classical-storage obstruction.** Consider an unconditional,
trace-preserving transfer of an unknown input qubit through a finite classical
alphabet and back to a qubit. The intermediate outcome may be random; the
protocol must succeed without postselection. Use the full positive qubit
state/effect model and affine mixing. The
encoder sees only the input state; it has no preparation label, quantum side
memory or retained coherent environment. The decoder returns a normalized
positive qubit state for each letter. No postselection or conditional success
loophole is included. The test basis is disclosed only after the returned
qubit is fixed; requesting a basis-dependent classical answer is a different
protocol. These premises give the measure-and-prepare form
\[
 \Phi(\rho)=\sum_\lambda
     \operatorname{tr}(F_\lambda\rho)\sigma_\lambda,
 \quad F_\lambda\ge0,\quad\sum_\lambda F_\lambda=I,
 \quad\sigma_\lambda\ge0,\quad
     \operatorname{tr}\sigma_\lambda=1.
\]
A positive affine encoder on the full density-state domain has POVM response
operators; an affine decoder from a probability simplex is specified by its
states at the vertices. Thus the displayed form follows from the stated
operational premises. It is also the standard classical-transfer form of an
entanglement-breaking channel [11]. The finite Choi matrix, with input factor
first, is
\[
 J_\Phi=\sum_\lambda F_\lambda^T\otimes\sigma_\lambda.
\]
It is positive, and tracing its output factor gives \(I\); complete
positivity and trace preservation therefore follow without choosing Kraus
square roots outside the coefficient field.

Let the four equiprobable inputs be
\[
 P_{Z\pm}=\tfrac12(I\pm Z),\qquad
 P_{X\pm}=\tfrac12(I\pm X),
\]
and define their average survival probability
\[
 S(\Phi)=\frac14\sum_{a\in\{X,Z\},\,s\in\{+,-\}}
      \operatorname{tr}\bigl(P_{as}\Phi(P_{as})\bigr).
\]
All four projectors have rational entries. The exact theorem is
\[
 \boxed{S(\Phi)\le\frac34.}
\]
It holds for every finite number of classical letters under the premises
above, and the constant is attained.

For a proof, use the real trace coordinates
\[
 w_\lambda=\operatorname{tr}F_\lambda,\qquad
 f_{\lambda a}=\operatorname{tr}(F_\lambda a),\qquad
 s_{\lambda a}=\operatorname{tr}(\sigma_\lambda a).
\]
The two-by-two determinant and trace conditions for positivity imply
\[
 f_{\lambda X}^{\,2}+f_{\lambda Z}^{\,2}\le w_\lambda^2,
 \qquad
 s_{\lambda X}^{\,2}+s_{\lambda Z}^{\,2}\le1.
\]
The omitted \(Y\) coordinates can only strengthen these inequalities.
Cauchy–Schwarz and \(w_\lambda\ge0\) give the nonnegative margin
\[
 d_\lambda=w_\lambda
       -f_{\lambda X}s_{\lambda X}
       -f_{\lambda Z}s_{\lambda Z}\ge0.
\]
Expanding the four traces and using \(\sum_\lambda w_\lambda=2\) yields
\[
 S(\Phi)=\frac12+\frac{1}{8}\sum_\lambda
      (f_{\lambda X}s_{\lambda X}+f_{\lambda Z}s_{\lambda Z}).
\]
\[
 \frac34-S(\Phi)=\frac18\sum_\lambda d_\lambda.
\]
Measuring \(Z\) and preparing its obtained eigenstate gives survival
probabilities \((1,1,1/2,1/2)\) in the order \(Z+,Z-,X+,X-\), attaining
\(S=3/4\). Identity quantum storage gives \(S=1\). A faithful positive
classical replacement preserving even these four preparations and their
retrieval tests therefore cannot exist under these premises. More classical
letters, shared randomness independent of the input, or an additional letter cannot
improve the bound: each normalized strategy has the same inequality, and
convex mixtures retain it.

For a declared error criterion, if all four survival probabilities are at
least \(1-\varepsilon\), the bound requires \(\varepsilon\ge1/4\).
More generally, if each retrieved state is within trace distance
\(\varepsilon\) of its input, its own projector's survival probability is
at least \(1-\varepsilon\), giving the same necessary bound. Randomly choosing
between \(X\) and \(Z\) measurement/preparation with equal weights attains
survival \(3/4\) and trace distance \(1/4\) on each of the four states:
the retrieved state is \(\tfrac34P+\tfrac14(I-P)\), whose difference from
\(P\) has eigenvalues \(\pm1/4\). Both four-state error bounds are sharp.
This is a bound on an unconditional classical-storage protocol, not a noise estimate
for an arbitrary apparatus or a statement about selectively successful trials.
Its exact rational certificate is the Rust module `classical_storage.rs`; no Lean
proof of this bound is provided.

**A static classical control and the boundary of the conclusion.** Four
classical letters with predetermined signs \((z,x)\in\{+,-\}^2\) reproduce
all the four preparations' static \(X/Z\) readouts: for a \(Z\) eigenstate,
put equal probability on the two matching \(z\) letters, and similarly for
an \(X\) eigenstate. This also preserves the equal-mixture identity
\[
 \tfrac12(P_{Z+}+P_{Z-})=\tfrac12(P_{X+}+P_{X-})=I/2.
\]
These finite tables do not refute a classical explanation.

What they cannot supply is a positive encoding/retrieval on the full qubit
carrier. A letter with definite \(x=z=+1\) would require a retrieved qubit
with both expectations equal to one: the unit-probability readouts force
that requirement on every letter with nonzero weight in both preparations.
The candidate
\((I+X+Z)/2\) has determinant \(-1/4\); allowing an extra \(Y\) coefficient
makes this determinant still smaller. Similarly, extending that letter's
response probability affinely to all qubits requires
\(F_{++}=(I+X+Z+bY)/4\), whose determinant is
\(-(1+b^2)/16\). Positivity fails. Restricting the admitted states and probes
to the four-state convex hull, allowing contextual responses, or supplying
a preparation label changes these premises and can evade the conclusion.
A classical computer storing known matrix entries is also a description of
inputs, not a positive physical encoding of an unknown qubit.

The result establishes a concrete asymmetry: classical records can live
inside a supplied quantum model, and may be sufficient for selected questions;
an unknown quantum state cannot in general be replaced and restored through
a solely classical positive carrier. Classical-looking behavior can reflect
restricted access to coherence, actual loss of coherence, or a restricted
hybrid model. Those possibilities must be distinguished by declared future
controls and protected questions. Neither this obstruction nor coherent
erasure refutes every two-type ontology, establishes that quantum ontology is
exhaustive, or supplies the missing event-selection law.

### 13.8 Three separate carrier distinctions

The two-type hypothesis becomes sharper when three different obstructions
are kept separate. A report can lose a required future answer; compatible
local probability tables can fail to have a positive global extension; and
a declared classical center can conflict with purification of every state. None
of these statements alone establishes that the quantum carrier is all that
exists.

**Test 1: future-question sufficiency.** Supply a finite preparation family,
a present POVM report, a CPTP control and a future POVM. The report is the
whole ensemble probability vector, not one sampled outcome. Ask whether the
probability of outcome zero of the future POVM factors through that report.
Two preparations with the same report and different answers disprove such
a decoder; otherwise a finite decoder is returned on the supplied family.
For
\[
 |\psi_\pm\rangle=(3|0\rangle\pm4|1\rangle)/5,\qquad
 U=\frac15\begin{pmatrix}3&4\\-4&3\end{pmatrix},
\]
Z populations coincide at \((9/25,16/25)\), but the probabilities of zero
after \(U\) are \(1\) and \(49/625\). Identity control passes the same
sufficiency test. Reporting the pulled-back future effect also restores
sufficiency on this family. This is the finite protected-question
criterion and the phase-blind descent obstruction on an exact
fixture. A pass on these two states does not prove sufficiency for every
preparation or every future control.

**Test 2: positive Bell gluing.** Supply the four binary pair distributions
for settings \(00,01,10,11\). Ask for nonnegative weights on the sixteen
assignments \((a_0,a_1,b_0,b_1)\) reproducing all four marginals. Exact convex
membership returns either those weights or a separating functional verified
on all sixteen deterministic vertices. Signed solutions to linear equations
are insufficient. For \(|\Phi^+\rangle\), take
\[
 A_0=Z,\quad A_1=X,\quad B_0=(4Z+3X)/5,\quad B_1=(4Z-3X)/5.
\]
The correlation vector is \((4/5,4/5,3/5,-3/5)\), hence
\(S=E_{00}+E_{01}+E_{10}-E_{11}=14/5>2\). Every context probability is
strictly positive: their numerators over 20 are respectively
\((9,1,1,9),(9,1,1,9),(8,2,2,8),(2,8,8,2)\), in
\((++,+-,-+,--)\) order. Thus a support-only compatibility test admits
all sixteen assignments and misses this obstruction. Another regression
has \(S=0\) for this orientation but violates a different CHSH facet;
the implementation tests the complete convex hull. Uniform independent
outcomes provide the positive extension control. The numerators displayed
here are the ones encoded in the Lean fixture; the Rust violation door V2 in
source-notes supplement §11.33 uses the companion orientation
\(B_1=(3Z-4X)/5\), with correlation vector \((4/5,3/5,3/5,-4/5)\) and the
same \(S=14/5\).

Bell locality and setting independence explain why one would require such
a joint table in a physical model; they are additional premises, not outputs
of the solver. In detail, suppose a common, setting-independent probability
measure $\mu$ on hidden states $\lambda$ and local response distributions
$A(a\mid x,\lambda)$, $B(b\mid y,\lambda)$ give the four pair tables.
Then
\[
 w(a_0,a_1,b_0,b_1)=\int
 A(a_0\mid0,\lambda)A(a_1\mid1,\lambda)
 B(b_0\mid0,\lambda)B(b_1\mid1,\lambda)\,d\mu(\lambda)
\]
is a nonnegative normalized table on the sixteen assignments and has those
pair marginals: sum out the unused response factors, whose sums are one.
This reduction works for finite, countable or continuous hidden-state spaces,
provided the stated probabilities are measurable. Increasing their cardinality
does not evade the obstruction. This finite result excludes that conjunction for the supplied
statistics. It does not exclude nonlocal hidden-variable models or establish
a unique ontology. The obstruction is failure of positivity-constrained
global gluing, which must not be conflated with signed linear exactness or
with a support-only contextuality obstruction. The source manuscript on
finite Bell bounds (source-notes supplement §11.33) already identifies this
joint-table premise; this test adds a shared executable experiment [26] and a
Lean marginal-to-CHSH proof.

**Test 3: central sectors and purification.** Declare the full positive
normalized states of \(A=\bigoplus_i M_{n_i}(\mathbb C)\), standard tensor
composition with another such algebra, and the available ancilla block
sizes. A state has normalized central weights \(p_i\) and block states
\(\rho_i\). A pure composite state occupies one joint central block, so
its marginal has one central weight equal to one. A state with two positive
central weights therefore has no pure extension within this model, for any
ancilla of this form. More quantitatively, every extension \(\omega\) of
that state and every marginal \(\sigma\) of a pure composite state obey
\[
 \operatorname{Tr}(\omega^2)\le\sum_i p_i^2,\qquad
 \tfrac12\|\rho-\sigma\|_1\ge1-\max_i p_i.
\]
For the first inequality, sum the squared weights of normalized joint
blocks, use purity at most one within each block, and then use
\(\sum_j p_{ij}^2\le(\sum_j p_{ij})^2=p_i^2\). For the second, the
central measurement is a trace-distance contraction and distinguishes
\(p\) from a point mass by \(1-p_k\). With a sufficiently large quantum
ancilla both bounds are sharp: purify each \(\rho_i\) inside a chosen
ancilla block for the first; for the second purify \(\rho_k\) in a block
of maximal central weight. The half-half classical mixture gives both
bounds \(1/2\). The exact finite calculation separately computes tighter
purity, rank and marginal-distance constraints for the listed ancilla sizes.
Lean establishes only the qualitative no-pure-extension statement, taking the
pure-block fact as a premise; the purity and trace-distance inequalities have
the prose proof above and a Rust replay.

A single sector has no central obstruction, but an undersized ancilla can
still prevent purification. The control with spectrum \((9/25,16/25)\)
needs an ancilla block of size at least two. Requiring purification for every
state rules out nontrivial centers only under these state-space,
composition and purity premises. It neither rules out a consistent hybrid
model that declines that requirement nor derives purification as a law of
nature. This is the conditional center-elimination step in the companion obstruction analysis;
real quantum theory's purification and the associativity of quaternion
multiplication are unaffected.

#### 13.8.1 Relation to finite report quotients

The three tests address distinct interfaces. Phase-sensitive readouts ask
whether a report preserves answers to declared future experiments. Positive
Bell extension asks whether compatible pair distributions are marginals of one
nonnegative joint law. The central-sector bounds ask what extensions are
possible in a specified direct-sum tensor model. None of these questions
selects the underlying quantum state space.

A finite protected-question quotient identifies two histories only when every
admitted continuation gives the same answer and remains available. That is a
minimal report relative to one finite experiment, not a derivation of positive
operator algebras, complex scalars, or tensor composition. Similarly, true
marginals and products of one-site marginals can each satisfy their consistency
conditions even when their difference is nonzero. Report locality, local
tomography, and Bell local causality therefore require different hypotheses.
The detailed comparison and local source addresses are in the source-notes
supplement and companion manuscript [12].

#### 13.8.2 From primitive difference to Bell: the endpoint and the open step

Two questions must be separated. First, the finite algebra of a Bell/CHSH
model closes once its state, observables, composition and probability rule are
supplied. Second, primitive difference alone does not force those quantum
inputs. Positive $L^1$ weights are additional carrier data, not a theorem of a
bare distinction relation. Once four binary response variables
$A_0,A_1,B_0,B_1\in\{\mathord{-}1,+1\}$ share one positive normalized joint
law, every deterministic assignment has

$$
S=A_0(B_0+B_1)+A_1(B_0-B_1)\in\{-2,2\},
$$

and convexity gives $|S|\leq2$. This conditional joint-extension theorem is proved in source-notes
supplement §11.33; it is not a derivation of Bell's theorem from $L^1$ alone. In
the CHSH scenario, Fine's theorem identifies existence of the relevant common
joint distribution with satisfaction of the complete Bell/CHSH family under
the compatibility assumptions [16]. Bell's physical conclusion additionally
uses locality and an identification of preparations, settings and outcomes
[14,15].

The quantum side is now equally explicit. On the declared bipartite carrier,
let

$$
\begin{aligned}
A_0&=Z,& A_1&=X,\\
B_0&=(Z+X)/\sqrt2,& B_1&=(Z-X)/\sqrt2,
\end{aligned}
$$

and use the entangled state $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$
with the trace/Born pairing. The exact implementation constructs the CHSH
operator and verifies the two sum-of-squares inequalities

$$
-2\sqrt2 I\leq B_{\rm CHSH}\leq2\sqrt2 I\, .
$$

The same witness evaluates to
$S=2\sqrt2$ [17]. Every matrix entry in this witness is fixed by complex
conjugation: the construction lives in the real field $\mathbb Q(\sqrt2)$, the real subfield of $\mathbb Q(\zeta_8)$ in which the QM-218 code computes.
It is also static. Therefore a specifically complex $U(1)$ phase fiber and
continuous unitary time evolution are not necessary for a Tsirelson-saturating
CHSH witness.

| Boundary | What is now closed | What remains supplied or open |
| --- | --- | --- |
| primitive difference to positive weights | finite difference/cochain and quotient machinery | positivity and normalized preparation weights are admitted data |
| classical Bell face | one positive global joint law implies $\lvert S\rvert\leq2$ exactly | physical locality, setting independence and experiment identification |
| strict quantum violation | rational density matrix and observables give $S=14/5>2$ and no positive joint table | tensor composition, entangled preparation, measurements and Born/trace readout |
| quantum endpoint | exact SOS upper bound and exact witness give $S=2\sqrt2$ over $\mathbb Q(\sqrt2)$ | derivation or operational selection of the quantum inputs from native histories |

This also corrects the proposed “five-import boundary.” Its five imports (the
phase fiber, the quadratic readout, context parity, the frame function and the
clock tower, each mapped to finite data in the finite-map notes `research/phase_fiber_holonomy_bridge_finite_map.md`
through `research/clock_tower_finite_map.md`) remain useful as a catalogue of structures used by **full complex quantum
mechanics**, but they are neither proved independent nor a minimal basis for
Bell. Quadratic/inner-product geometry and the Born pairing overlap rather than
forming an established independence theorem. Same-party noncommutativity is
load-bearing for the maximal CHSH construction, while cross-party observables
commute. Bipartite composition and entangled preparation are load-bearing but
absent from the five-item cascade. Complex phase and continuous dynamics belong
to the larger theory, not to the static Bell minimum.

**Verdict.** The finite algebraic road ends at Bell: conditional on the declared
quantum interface, this repository now contains the classical bound, an exact
violation, the Tsirelson upper certificate and an attaining witness. The
foundational road from primitive difference does not end there. Its remaining
step is the first derivation target in Source Notes §6 (retained subsection
§13.9):
derive or operationally justify the positive composite algebra, state, effects
and pairing without silently importing the quantum model that the Bell calculation
uses.

#### 13.8.3 Čech contextuality and the Regge firewall

The sheaf-theoretic language sharpens the local-to-global part of this story,
but only when its objects and degrees are kept distinct. A measurement
scenario consists of a measurement set and a cover by compatible contexts. An
empirical model is a family of probability distributions on those contexts
whose marginals agree on overlaps. In Bell scenarios this compatibility is the
no-signalling condition; in general contextuality scenarios it is often called
no-disturbance. This is the compatible-family, or Čech degree-zero, condition
for the declared distribution presheaf [18]. It is not yet a first-cohomology
obstruction.

Abramsky and Brandenburger identify a global section of the distribution
presheaf with a noncontextual hidden-variable realization for a general
measurement cover [18]. Fine's theorem is the more specific CHSH result used
in §13.8.2 [16]. The cohomological refinement instead chooses a local section
in an abelian presheaf derived from the support and constructs an obstruction
class. A nonzero class is sufficient for contextuality, but the test is not
complete: contextual models with a vanishing chosen cohomological obstruction
exist [19]. Three distinctions follow.

1. Vanishing of the relevant obstruction class does not say that the whole
   cohomology group is zero.
2. Compatible local distributions do not automatically constitute a nonzero
   Čech $H^1$ class; the coefficient presheaf, chosen local section and
   coboundary maps must be declared.
3. The scalar CHSH excess

   $$
   \Delta_{\rm CHSH}=\max(0,|S|-2)
   $$

   is a useful violation margin, not a magnitude or norm of a Čech class. Thus
   the rational witness in §13.8.2 has $\Delta_{\rm CHSH}=4/5$, and a PR box
   would have $\Delta_{\rm CHSH}=2$, but these arithmetic facts do not define
   a cohomology theory. The rational witness excludes a positive global joint
   law; it does not, without a separately declared support construction,
   compute a Čech obstruction. PR boxes are among the examples for which the
   standard support-derived obstruction is known to be nonzero [19].

The Mermin--Peres scenario does support an exact finite local-to-global obstruction. Let
$d_0:\mathbb F_2^V\to\mathbb F_2^C$ map nine observable values to the six
context parities, let $s\in\mathbb F_2^C$ be the declared sign vector, and let
$\ell$ sum all six context coordinates. Every observable occurs twice, so
$\ell d_0=0$, while the odd target has $\ell(s)=1$. Hence
$s\notin\operatorname{im}d_0$. Every individual context and every five-context
subfamily is satisfiable, but the complete six-context family is not. This is
the exact locally satisfiable but globally inconsistent parity obstruction verified in source-notes supplement §11.50 and is
the finite combinatorial core of the Peres--Mermin argument [5,6,20]. It is safe
to call it a nonzero cokernel class. Calling it an $H^1$ class additionally
requires a declared next coboundary $d_1$ with $d_1s=0$; calling it a class in
$H^2$ requires a declared two-complex. The bare carrier graph has no degree-two
cochains. Finally, the parity contradiction itself is finite $\mathbb F_2$
algebra, but identifying its signs with quantum measurements uses the supplied
commuting two-qubit Pauli operator realization. It is not a derivation of that
quantum realization from parity alone.

Phase holonomy needs the same firewall. Transition functions for a specified
$U(1)$ bundle can form a Čech 1-cocycle, but Aharonov--Bohm and Berry holonomies
also depend on a connection and a loop [22,23]. Nontrivial connection holonomy
can occur on a trivial bundle, so it is not automatically a nonzero class in a
bare $\check H^1$ of transition data. Likewise, calling a phase a coboundary
requires a declared coefficient sheaf, cover and coboundary map. The paper
therefore retains phase holonomy as a conditional structural analogy, not as a
general identification with the contextuality obstruction above.

The same discipline blocks the proposed Regge identification. Regge calculus
places curvature on codimension-two hinges, with deficit

$$
\epsilon_h=2\pi-\sum_{\sigma\supset h}\theta_{\sigma h}
$$

for the appropriate dihedral angles [21]. In a two-dimensional equilateral
triangulation the hinge is a vertex: six triangles give zero deficit, five a
positive deficit and seven a negative deficit. That is a geometric curvature
diagnostic. It neither supplies a measurement cover nor empirical
probabilities. Even zero local deficits do not, without global hypotheses,
force trivial topology or holonomy.

Accordingly, no result here identifies a Čech obstruction with
$|\epsilon_h|$, establishes the bound $S_{\rm CHSH}\leq\min(4,2+|\epsilon_h|)$ or makes
curvature a prerequisite for Bell violation. The existing experimental API records
the angle but returns `None` for the Čech obstruction, Bell bound and
contextuality flag, including at zero deficit. The exact CHSH witness in
§13.8.2 is independent of Regge curvature and reaches $2\sqrt2$, so the
proposed unconditional implication $\epsilon=0\Rightarrow |S|\leq2$ cannot be
a general quantum theorem.

**Narrow claim and next test.** Čech cohomology can witness a declared
local-to-global obstruction, while Regge deficits measure declared simplicial
curvature; their resemblance is presently an analogy, not a bridge. A genuine
bridge must map a specified triangulation and hinge data to a measurement
cover, outcome presheaf and empirical distributions, prove overlap
compatibility, define the coefficient complex, and then derive a bound that
survives both a classical control and the zero-deficit quantum CHSH
counterexample. Until those data and proofs exist, the proposed bridge remains
open.

#### 13.8.4 Three-way finite expressibility, the four-wall reconstruction boundary, and finite-graph spin-statistics (`QM-223`)

The finite-carrier controls implemented in `python/finite_qm/use_cases/finite_qm_expressibility_and_measurement_control.py`, `python/finite_qm/use_cases/four_wall_reconstruction_and_operad_control.py`, and `python/finite_qm/use_cases/pauli_spin_statistics_graph_control.py` and formalized in Parts VIII–X of `lean/FiniteQM.lean` organize the results of this monograph into a three-way finite expressibility classification, four algebraic reconstruction walls, and the finite-graph spin-statistics and Pauli exclusion mechanism:

1. **Class I — Exact finite / cyclotomic algebraic and combinatorial identities of the finite models (zero truncation error on the declared algebraic spine).** Eleven structural pillars are exact on their declared finite-dimensional or finite-graph models over $\mathbb{Q}$ or $\mathbb{Q}(\zeta_N)$ (while continuum UV/IR analytic evaluations and transcendental periods enter via Class II rational interval enclosures):
   - *(i)* Exact finite Weyl clock-and-shift algebra $XZ = \omega ZX$ and discrete Fourier intertwiner $F X F^\dagger = Z$ over $\mathbb{Q}(\zeta_d)$.
   - *(ii)* Contextual parity and Bell/CHSH marginal-compatibility polytope separation ($S_{\mathrm{rational}} = 14/5 > 2$ over $\mathbb{Q}$, $S_{\mathrm{Tsirelson}} = 2\sqrt{2}$ with SOS certificate over $\mathbb{Q}(\zeta_8)$).
   - *(iii)* Exact $\mathfrak{su}(2)$ Kravchuk finite oscillator spectrum and $\mathfrak{so}(4) \cong \mathfrak{su}(2)_+ \oplus \mathfrak{su}(2)_-$ discrete hydrogen degeneracy $n^2$ over $\mathbb{Q}$.
   - *(iv)* Relational Page–Wootters clock dressing on the static constraint kernel $\ker(H_C \otimes I_S + I_C \otimes H_S)$ over $\mathbb{Q}(\zeta_N)$.
   - *(v)* Symanzik spanning-tree ($U_G$) and spanning-2-forest ($F_G$) polynomials and exact rational BPHZ Taylor forest subtraction on finite graphs.
   - *(vi)* Exact tree-gauge dressing and discrete Ward–Takahashi divergence identity $d^* J = 0 \implies Z_1 = Z_2$ over $\mathbb{Q}$.
   - *(vii)* Exact rational Dirac Clifford algebra $\{ \gamma^\mu, \gamma^\nu \} = 2\eta^{\mu\nu} I_4$, chiral projectors $P_L + P_R = I_4$, and $d = 2$ Schwinger axial anomaly census.
   - *(viii)* Exact electroweak $SU(2)_L \times U(1)_Y \to U(1)_{\mathrm{EM}}$ Weinberg projectors ($P_\gamma + P_Z = I_2$), custodial $\rho_{\mathrm{EW}} = 1$, and cubic hypercharge anomaly cancellation $\sum Y^3 = 0$ over $\mathbb{Q}$.
   - *(ix)* Exact 1-loop $\mathfrak{su}(3)_c$ Casimir invariants ($C_A = 3$, $C_F = 4/3$, $T_F = 1/2$) and Gross–Wilczek–Politzer coefficient $\beta_0(n_f) = 11 - \frac{2}{3}n_f > 0$ for $0 \le n_f \le 16$ over $\mathbb{Q}$.
   - *(x)* Spanning-tree Gribov-copy-free non-Abelian graph dressing vs. discrete lattice Gribov ambiguity on the 4-vertex diamond graph, and rational boost-composition hinge holonomy over $\mathbb{Q}$.
   - *(xi)* Finite-graph 2-particle configuration space and Abramsky–Ghrist square 2-complex $\operatorname{Conf}_2^{(2)}(G)$ (`QM-223`, Part X of `lean/FiniteQM.lean`): $P_3$ has $(V,E,F_\square)=(3,2,0)$ and $b_1^{(2)}=0$ (no exchange in 1D); the star $Y=K_{1,3}$ has $(6,6,0)$, $b_1^{(2)}(\mathbb{Q})=b_1^{(2)}(\mathbb{F}_2)=1$, and $\operatorname{tors}_{\mathbb{Z}_2}=0$ ($H_1 \cong \mathbb{Z}$, torsion-free); $C_4$ has $(6,8,2)$, $b_1^{(1)}=3$, $\operatorname{rank}(\partial_2)=2$, $b_1^{(2)}(\mathbb{Q})=b_1^{(2)}(\mathbb{F}_2)=1$, and $\operatorname{tors}_{\mathbb{Z}_2}=0$; planar 3-connected $K_4$ has $(6,12,3)$, $b_1^{(1)}=7$, $\operatorname{rank}(\partial_2)=3$, $b_1^{(2)}(\mathbb{Q})=b_1^{(2)}(\mathbb{F}_2)=4$, and $\operatorname{tors}_{\mathbb{Z}_2}=0$ ($H_1 \cong \mathbb{Z}^4$); whereas nonplanar 3-connected $K_5$ has $(10,30,15)$, $b_1^{(1)}=21$, $\operatorname{rank}_{\mathbb{Q}}(\partial_2)=15$, $\operatorname{rank}_{\mathbb{F}_2}(\partial_2)=14$, $b_1^{(2)}(\mathbb{Q})=6$, $b_1^{(2)}(\mathbb{F}_2)=7$, and $\operatorname{tors}_{\mathbb{Z}_2}=7-6=1 > 0$ ($H_1(\operatorname{Conf}_2^{(2)}(K_5);\mathbb{Z}) \cong \mathbb{Z}^6 \oplus \mathbb{Z}_2$; whether the exchange loop represents the $\mathbb{Z}_2$ class is not established here, and Lean shows only $\chi^2 = 1 \iff \chi \in \{+1, -1\}$ over $\mathbb{Q}$, with the Betti numbers computed from supplied $(V,E,F)$ counts and the $\mathbb{F}_2$/$\mathbb{Q}$ ranks computed in Python and Rust), yielding Slater determinant Pauli exclusion, Jordan–Wigner CAR nilpotency $c_i^2 = (c_i^\dagger)^2 = 0$, the Hanbury Brown–Twiss factor of $2$, and periodic-table shell capacities $2n^2 = (2, 8, 18, 32)$ with Madelung noble-gas closures $Z \in \{2, 10, 18, 36, 54, 86, 118\}$ (Lean checks the closures through $Z = 86$).

2. **Class II — Finite combinatorial spine + certified rational interval enclosures.** Four continuum period and renormalization-group observables have an exact finite graph/matrix spine in Layer 1 while their transcendental/irrational values are enclosed by nested certified rational intervals $[q_{\mathrm{lo}}^{(k)}, q_{\mathrm{hi}}^{(k)}] \subset \mathbb{Q}$ in Layer 2:
   - *(i)* 1-loop QED Schwinger anomalous magnetic moment $a_e^{(1)} = \alpha/(2\pi)$ enclosed to $12$ decimal places over $\mathbb{Q}$.
   - *(ii)* Renormalized 1-loop QED vacuum polarization $\Pi_R(q^2)$ and Uehling/Lamb-shift $s$-wave potential: the Uehling contribution to the $2S_{1/2}$–$2P_{1/2}$ difference is negative (about $-27.13\,\mathrm{MHz}$); separate $2S$ and $2P$ shifts are not computed here.
   - *(iii)* Multi-loop BPHZ forest-subtracted Feynman period integrals over rational simplex quadratures.
   - *(iv)* Integrated non-Abelian RG running coupling flow from rational Padé / interval step bounds.

3. **Class III — Strict finite no-go theorems and the Four-Wall Reconstruction Boundary (Parts VIII & IX of `lean/FiniteQM.lean`).**
   - *(a) Weyl–Heisenberg canonical commutation trace obstruction (`weyl_heisenberg_finite_trace_obstruction`):* For any $d \times d$ matrices $X, P$ over a commutative ring (the standard trace identity; Lean mechanises the $2 \times 2$ case over $\mathbb{Q}$ only), $\mathrm{Tr}(XP - PX) = 0 \neq \mathrm{Tr}(c I_d) = c d$ for $c \neq 0$, obstructing $[X, P] = c I_d$ on the full $d$-dimensional carrier; on the $d$-dimensional truncated / Kravchuk oscillator, $[a_d, a_d^\dagger] = I_d - d\,|d-1\rangle\langle d-1|$ satisfies $P_{d-1}[a_d, a_d^\dagger]P_{d-1} = I_{d-1}$ on the $(d-1)$-dimensional interior subspace $V_{d-1} = \operatorname{span}\{|0\rangle,\dots,|d-2\rangle\}$ while concentrating the trace-restoring boundary defect $-(d-1)$ on the top state $|d-1\rangle$.
   - *(b) Non-compact Lorentz boost unitarity obstruction (`lorentz_boost_non_unitary_in_finite_dim`):* In $1+1$ dimensions ($2 \times 2$; the $4 \times 4$ case is computed in Python only), hyperbolic boosts $\Lambda(\beta)$ preserve $\Lambda(\beta)^T \eta \Lambda(\beta) = \eta$ over $\mathbb{Q}$ but have Euclidean Gram trace excess $\mathrm{Tr}(\Lambda^T\Lambda) - 2 = (4\beta/(1-\beta^2))^2 > 0$ for $\beta \neq 0$.
   - *(c) Closed finite clock Poincaré recurrence vs. Kraus decoherence and Wigner's-Friend obstruction (`finite_clock_poincare_recurrence_vs_kraus_decoherence`, `wigners_friend_rational_chsh_multi_observer_obstruction`):* Closed cyclic clocks recur at $t = N$, whereas CNOT pre-measurement followed by partial trace reduces subsystem purity on $\frac{3}{5}|0\rangle + \frac{4}{5}|1\rangle$ from $1$ to $337/625$, and two-laboratory pre-measurements attain $S_{\mathrm{WF}} = 14/5 > 2$ ($S_{\mathrm{WF}}^2 = 196/25 > 4$).
   - *(d) Four-Wall Finite Reconstruction & Positivity Boundary (Part IX of `lean/FiniteQM.lean`):* (Wall 1) Busch 4-effect IC-POVM reconstruction in $d=2$ using unit Pythagorean Bloch vectors ($\det(M_{\mathrm{prob}}) = 9/1000 \neq 0$, $\det(M_{\mathrm{Bloch}}) = 18/125 \neq 0$) vs. the polyhedral Cabello/Peres frame-cone witness $\rho_2 \ge 0$ on all $24$ Peres rays (which contain the $18$ Cabello rays) with leading $2 \times 2$ minor $-1/16 < 0$ and quadratic value $-1/2 < 0$ on $(2,1,0,0)^{\mathsf{T}}$; (Wall 2) Galois-invariant SOS total positivity in $\mathbb{Q}(\sqrt{5}) \subset \mathbb{Q}(\zeta_5)$ (field norm $1/81 > 0$) vs. Galois-conjugate-indefinite field elements (field norm $-1/16 < 0$); (Wall 3) Characteristic-0 Mermin–Peres parity cocycle ($-1 \neq +1$) and Choi transpose singlet expectation ($-1/2 < 0$) vs. $\mathbb{F}_2$ collapse ($2 \equiv 0 \pmod 2$); and (Wall 4) exact rational Cayley unitarity $(1 - (\delta/2)^2)^2 + \delta^2 = (1 + (\delta/2)^2)^2$ and rational Rényi moments ($337/625, 193/625$) vs. truncated Taylor norm drift $1 + \delta^2 > 1$.

#### 13.8.5 Relativistic hydrogen fine structure, $2S_{1/2}$–$2P_{1/2}$ Lamb shift, and multi-electron helium / Roothaan–Hartree–Fock (`QM-224` & `QM-225`)

The atomic bound-state controls in `python/finite_qm/use_cases/atomic_dirac_lamb_hartree_fock_control.py` (`omega_quantum_physics::atomic_dirac_lamb_hartree_fock` and Part XI of `lean/FiniteQM.lean`) extend the finite algebraic spine to relativistic single-electron fine structure, radiative Lamb-shift degeneracy lifting, and multi-electron Coulomb-exchange and affine screening relaxation over $\mathbb{Q}$:

1. **Relativistic Dirac–Coulomb fine structure and $j=1/2$ degeneracy (`QM-224`, `dirac_coulomb_fine_structure_n2_and_darwin_spin_orbit_degeneracy`).**
   In the Sommerfeld–Dirac power series $E_{n,j}/(m_e c^2) = 1 - \alpha^2/(2n^2) - c_{n,j}^{(4)}\alpha^4 + \mathcal{O}(\alpha^6)$ with $c_{n,j}^{(4)} = \frac{1}{2n^4}\!\left(\frac{n}{j+1/2} - \frac{3}{4}\right) \in \mathbb{Q}$, the $n=2$ levels satisfy:
   - For $2S_{1/2}$ ($n=2, l=0, j=1/2$), the relativistic kinetic coefficient $13/128$ and Darwin contact coefficient $-8/128$ sum to $c_{2,1/2}^{(4)} = 5/128$.
   - For $2P_{1/2}$ ($n=2, l=1, j=1/2$), the relativistic kinetic coefficient $7/384$ and spin–orbit coefficient $+8/384$ sum to the identical rational value $15/384 = 5/128$, preserving exact $2S_{1/2}$–$2P_{1/2}$ degeneracy in the Dirac–Coulomb tree problem.
   - For $2P_{3/2}$ ($n=2, l=1, j=3/2$), the relativistic kinetic coefficient $7/384$ and spin–orbit coefficient $-4/384$ sum to $c_{2,3/2}^{(4)} = 3/384 = 1/128$, giving the exact rational fine-structure splitting coefficient $\Delta c_{\mathrm{FS}}^{(4)} = 5/128 - 1/128 = 1/32$ (or $\frac{1}{16}\alpha^2\,\mathrm{Ry}$), enclosing the Dirac–Coulomb splitting within $[10949.28, 10949.29]\,\mathrm{MHz}$ and the anomalous-moment-corrected splitting within $[10969.00, 10969.10]\,\mathrm{MHz}$.

2. **1-loop QED $2S_{1/2}$–$2P_{1/2}$ Lamb shift (`qed_one_loop_lamb_shift_contact_and_bethe_lifting`).**
   Combining the 1-loop vertex/self-energy contact coefficient $5/6$, the Uehling vacuum polarization coefficient $-1/5$ (`QM-216`), and the anomalous magnetic moment difference $1/12 - (-1/24) = 1/8$ gives the exact rational contact constant $5/6 - 1/5 + 1/8 = 19/30 + 1/8 = 91/120 \in \mathbb{Q}$ (the same constant enters `QM-216` and `QM-217`). Together with the true $2S$–$2P$ Bethe-logarithm difference enclosure $\ln k_0(2S) - \ln k_0(2P) \in [2.841786, 2.841787]$ ($\ln k_0(2S) \approx 2.81176989$, $\ln k_0(2P) \approx -0.03001671$), the Python and Rust controls compute the pure 1-loop non-recoil shift $\Delta E_{\mathrm{Lamb}}^{(1\text{-loop})} \in [1052.19339, 1052.19355]\,\mathrm{MHz} \subset [1052.19, 1052.20]\,\mathrm{MHz}$ (the Bethe logarithms are imported literature constants; Lean establishes the rational contact sum and the bracket arithmetic, not the MHz enclosure). Adding an externally supplied net higher-order remainder of $[5.645, 5.655]\,\mathrm{MHz}$ (which already includes the $\mathcal{O}(\alpha(Z\alpha)^5)$ binding term of about $+7.14\,\mathrm{MHz}$, two-loop, nuclear-recoil and proton-radius terms) gives an enclosure $[1057.70, 1057.95]\,\mathrm{MHz}$ that contains the Lundeen–Pipkin benchmark $1057.845\,\mathrm{MHz}$; this is consistency with an imported benchmark, not a prediction.

3. **Helium ground state, $1s2s$ ortho/para exchange splitting, and affine Clementi–Slater screening relaxation (`QM-225`, `helium_kellner_variational_bound_and_virial_identity`, `helium_ortho_para_exchange_splitting_and_rhf_contraction`).**
   - *Kellner–Hartree variational identity & Hylleraas secular matrix:* For $Z=2$, the hydrogenic screening functional $E_{\mathrm{He}}^{(1)}(Z_{\mathrm{eff}}) = Z_{\mathrm{eff}}^2 - \frac{27}{8}Z_{\mathrm{eff}}$ completes the square over $\mathbb{Q}$ as $(Z_{\mathrm{eff}} - 27/16)^2 - 729/256$, attaining its stationary minimum $E_{\mathrm{He}}^{\mathrm{var}} = -729/256\,E_h = -2.84765625\,E_h$ at $Z_{\mathrm{eff}}^* = 27/16 = 1.6875$ (improving on the unscreened value $-11/4 = -2.75\,E_h$ with exact virial balance $2T + V = 0$), while the 4-term rational Hylleraas correlated basis $(1, s, u, t^2)$ at $\zeta = 29/16$ gives the Rayleigh–Ritz upper bound $E_4 \approx -2.902450\,E_h$ (3-term $(1, u, t^2)$: $-2.902425\,E_h$); the displayed window $[-2.9038, -2.9024]\,E_h$ contains both, and its lower end is an imported benchmark, not a computed lower bound.
   - *Orthohelium vs. parahelium exchange splitting:* On the excited $1s2s$ manifold at $Z=2$, the direct Coulomb integral $J_{1s2s} = 34/81\,E_h$ and strictly positive exchange integral $K_{1s2s} = 32/729\,E_h > 0$ separate triplet orthohelium ($E({}^3S_1) = E_0 + J_{1s2s} - K_{1s2s} = -3097/1458\,E_h$) below singlet parahelium ($E({}^1S_0) = E_0 + J_{1s2s} + K_{1s2s} = -2969/1458\,E_h$) by $2K_{1s2s} = 64/729\,E_h > 0$.
   - *Affine Clementi–Slater screening relaxation and effective single-particle ionization surrogates:* For $\mathrm{He}$ ($1s^2$), $\mathrm{Be}$ ($1s^2 2s^2$), and $\mathrm{Ne}$ ($1s^2 2s^2 2p^6$), the damped affine relaxation map $T_{\mathrm{RHF}}(\mathbf{Z}_{\mathrm{eff}}) = \frac{1}{4}\mathbf{Z}_{\mathrm{eff}} + \frac{3}{4}(\mathbf{Z} - \sigma)$ driven by fixed imported empirical screening constants (He: $\sigma_{1s} = 5/16$; Be: $(5/16, 7/5)$; Ne: $(5/16, 11/4, 83/20)$ for $(1s, 2s, 2p)$; their provenance is not recorded in the repository) contracts in $\ell_1$ with factor $\lambda = 1/4 < 1$ toward $\mathbf{Z}_{\mathrm{eff}}^* = \mathbf{Z} - \sigma$ (He $27/16$; Be valence $13/5$; Ne valence $117/20$) and yields the effective screened single-particle ionization surrogates $I_1(\mathrm{Be}) = 169/500\,E_h < I_1(\mathrm{He}) = 217/256\,E_h < I_1(\mathrm{Ne}) = 13689/16000\,E_h$ (where $I_1(\mathrm{He}) = 729/256 - 2$ uses the Kellner functional, $I_1(\mathrm{Be}) = Z_{2s}^2/20$ and $I_1(\mathrm{Ne}) = Z_{2p}^2/40$).

#### 13.8.6 Tree-level QED scattering, chiral $V-A$ weak decay and CKM unitarity, and ABJ / Gell-Mann–Okubo hadronic identities (`QM-226`, `QM-227`, `QM-228`)

The controls in `python/finite_qm/use_cases/qed_weak_hadronic_control.py` (`omega_quantum_physics::qed_weak_hadronic_finite_maps` and sections `QM-226`–`QM-228` of `lean/FiniteQFTAndGravity.lean`) extend the three-layer architecture to tree-level Compton/Bhabha/Møller scattering, chiral $V-A$ weak currents and CKM mixing over $\mathbb{Q}(i)$, and anomalous/flavor hadronic identities:

1. **Klein–Nishina ratio, Thomson normalization, and Bhabha/Møller $s \leftrightarrow u$ crossing (`QM-226`, `kn_forward`, `kn_thomson`, `thomson_normalized`, `moller_eq_bhabha_su`, `crossing_st_witness`).**
   With $x = \hbar\omega/(m_e c^2)$, $u = \cos\theta$, and $\eta(x,u) = 1/(1+x(1-u))$, the Klein–Nishina ratio $R(x,u) = \frac{1}{2}\eta^2(\eta + \eta^{-1} - (1-u^2))$ satisfies $R(x,1) = 1$, reduces at $x = 0$ to $R(0,u) = \frac{1}{2}(1+u^2)$ with normalized angular antiderivative $F(1) - F(-1) = 1$, and takes exact rational values on the sample grid $x \in \{1/10, 1, 2\} \times u \in \{-1, 0, 1\}$. For massless tree-level $e^+e^-$ (Bhabha) and $e^-e^-$ (Møller) reduced amplitudes with $s + t + u = 0$, the $s \leftrightarrow u$ crossing identity $M_{\mathrm{M\o ller}}(s,t,u) = M_{\mathrm{Bhabha}}(u,t,s)$ and $t \leftrightarrow u$ symmetry $M_{\mathrm{M\o ller}}(s,t,u) = M_{\mathrm{M\o ller}}(s,u,t)$ hold over $\mathbb{Q}$ for all nonzero $(s,t,u)$, while the $s \leftrightarrow t$ exchange is refuted at $(s,t,u) = (5,-2,-3)$ ($361/25 \neq 1444/225$).
2. **Weyl-basis chiral projectors, muon phase-space polynomial and $G_F$ enclosure, and Cayley CKM matrix over $\mathbb{Q}(i)$ (`QM-227`, `chiral_projectors`, `projL_projR_vec`, `muonF0_factor`, `muon_qed_correction_negative`).**
   In the Weyl representation over $\mathbb{Q}(i)$ with $\gamma^5 = \operatorname{diag}(-1,-1,1,1)$, the projectors $P_L = (I_4 - \gamma^5)/2 = \operatorname{diag}(1,1,0,0)$ and $P_R = (I_4 + \gamma^5)/2 = \operatorname{diag}(0,0,1,1)$ satisfy $P_L^2 = P_L$, $P_R^2 = P_R$, $P_L P_R = P_R P_L = 0$, $P_L + P_R = I_4$, and $\operatorname{tr}(P_L) = \operatorname{tr}(P_R) = 2$, so the $V-A$ projector $P_L$ annihilates every right-handed spinor $P_R v$. The muon tree phase-space polynomial $f_0(x) = 1 - 8x + 8x^3 - x^4$ factors as $(1-x)(1-7x-7x^2+x^3)$, and any rational lower bound $p > 5/2$ for $\pi$ makes the 1-loop Kinoshita–Sirlin factor $25/4 - \pi^2 < 0$, enclosing $G_F/(\hbar c)^3 \in [1.16638176, 1.16638177]\times 10^{-5}\,\mathrm{GeV}^{-2}$. A skew-Hermitian generator $A \in M_3(\mathbb{Q}(i))$ near $\lambda = 9/40$, $A_W = 4/5$ produces via the exact Cayley transform $V = (I_3 - A)(I_3 + A)^{-1} \in \mathrm{U}(3,\mathbb{Q}(i))$ a unitary CKM matrix with exact $d$–$b$ unitarity-triangle closure $z_1 + z_2 + z_3 = 0$ and nonzero Jarlskog invariant $J = \operatorname{Im}(V_{ud}V_{cs}V_{us}^*V_{cd}^*) \neq 0$.
3. **Adler–Bell–Jackiw $\pi^0 \to \gamma\gamma$ colour factor and Gell-Mann–Okubo octet/decuplet relations (`QM-228`, `abj_factor_closed`, `abj_rate_ratio`, `gmo_octet`, `gmo_decuplet_equal_spacing`, `gmo_omega_from_spacing`).**
   For $Q_u = 2/3$ and $Q_d = -1/3$, the ABJ anomaly trace $S(N_c) = N_c(Q_u^2 - Q_d^2) = N_c/3$ gives $S(3) = 1$, $S(1) = 1/3$, and rate ratio $\Gamma(3)/\Gamma(1) = 9$, separating the $N_c = 3$ decay width enclosure $[7.690, 7.882]\,\mathrm{eV}$ from the $N_c = 1$ enclosure $[0.854, 0.876]\,\mathrm{eV}$. Under the broken-$\mathrm{SU}(3)_F$ mass operator $M = M_0 + M_1 Y + M_2(I(I+1) - Y^2/4)$, the baryon octet relation $2(M_N + M_\Xi) = 3M_\Lambda + M_\Sigma$ and the decuplet equal-spacing relations $M_{\Sigma^*} - M_\Delta = M_{\Xi^*} - M_{\Sigma^*} = M_\Omega - M_{\Xi^*} = -(M_1 + \frac{3}{2}M_2)$ hold identically as polynomials in $(M_0, M_1, M_2)$.

#### 13.8.7 Post-Newtonian light deflection and perihelion advance, 3-qubit GHZ/Mermin and 4-tick Page–Wootters / Kraus phase damping, and QWZ/Haldane Chern parity (`QM-229`, `QM-230`, `QM-231`)

The controls in `python/finite_qm/use_cases/regge_gravity_ghz_chern_control.py` (`omega_quantum_physics::regge_gravity_ghz_chern_finite_maps` and sections `QM-229`–`QM-231` of `lean/FiniteQFTAndGravity.lean`) complete the finite-map sequence across post-Newtonian gravity, 3-qubit multipartite contextuality and open-system decoherence, and 2D lattice Chern numbers:

1. **Stress-tensor trace separation, PPN light deflection, and $\pi$-free Mercury perihelion advance (`QM-229`, `flow_tensor_trace`, `null_probe_traceless`, `dust_trace`, `deflection_factor_values`, `gr_deflection_twice_newton`, `perihelion_factor_gr`, `mercury_per_orbit_arcsec`).**
   For the flow tensor $T^{\mu\nu} = e\,k^\mu k^\nu$, the Minkowski trace $T^\mu{}_\mu = e\,\eta(k,k)$ vanishes identically for a null probe $k = (1,1,0,0)$ and equals $\rho$ for rest dust $u = (1,0,0,0)$. The PPN deflection factor $(1+\gamma)/2$ equals $1$ at $\gamma = 1$ (GR) and $1/2$ at $\gamma = 0$ (Newtonian), giving $\delta\varphi_{\mathrm{GR}} = 4GM/(c^2 b) = 2\delta\varphi_{\mathrm{Newton}}$ ($[1.751190, 1.751191]''$ vs. $[0.875595, 0.875596]''$ at the solar limb), while the PPN perihelion factor $(2+2\gamma-\beta)/3 = 1$ at $(\gamma,\beta) = (1,1)$ yields the $\pi$-free exact rational per-orbit advance $3888000\,GM/(a(1-e^2)c^2)$ arcseconds ($42.980654''/\text{century} \in [42.97, 42.99]''/\text{century}$).
2. **Three-qubit GHZ/Mermin parity contradiction, 4-tick Page–Wootters clock history, and Pythagorean Kraus phase damping (`QM-230`, `pauli_ghz_sites`, `mermin_deterministic_bound`, `mermin_bound_attained`, `step_unitary_order_four`, `clock_shift_order_four`, `kraus_completeness`, `phase_damping_three_applications`, `phase_damping_coherence_three_steps`).**
   Over $\mathbb{Q}(i)$, the 3-qubit Pauli observables $A_1 = X\otimes Y\otimes Y$, $A_2 = Y\otimes X\otimes Y$, $A_3 = Y\otimes Y\otimes X$, and $B = X\otimes X\otimes X$ commute pairwise and satisfy $A_1 A_2 A_3 = -B$ via the single-site identities $XYY = X$, $YXY = -X$, $YYX = X$; the unnormalized GHZ state $(1,0,0,0,0,0,0,1)^{\mathsf{T}}$ has exact eigenvalues $(-1,-1,-1,+1)$ and Mermin eigenvalue $4$ for $M = B - A_1 - A_2 - A_3$, whereas all $64$ deterministic assignments $(x_i, y_i) \in \{\pm 1\}^6$ satisfy $|x_1 x_2 x_3 - x_1 y_2 y_3 - y_1 x_2 y_3 - y_1 y_2 x_3| \le 2$ (and non-eigenvectors such as $Z\otimes X\otimes X|\mathrm{GHZ}\rangle$ raise a typed `ReggeGravityGhzChernRefusal`). For the non-diagonal Gaussian-rational unitary $U = W\operatorname{diag}(1,i)W^\dagger$ ($W = \frac{1}{5}\begin{pmatrix}3 & 4i \\ 4i & 3\end{pmatrix}$, $U^4 = I_2$) and cyclic lowering shift $S$ ($S^4 = I_4$), the 4-tick history $|\Psi\rangle = \sum_{t=0}^3 |t\rangle \otimes U^t|\psi_0\rangle$ satisfies $(I_C\otimes U - S\otimes I_S)|\Psi\rangle = 0$ while the raising shift fails on $\psi_0 = (1,0)^{\mathsf{T}}$. For any Pythagorean triple $p^2 + r^2 = q^2$, the phase-damping Kraus pair $K_0 = \operatorname{diag}(1, p/q)$, $K_1 = \operatorname{diag}(0, r/q)$ satisfies $K_0^\dagger K_0 + K_1^\dagger K_1 = I_2$ and after three steps at $(3,4,5)$ maps $\rho_+$ to off-diagonal entry $27/250$ (coherence $(3/5)^3 = 27/125$).
3. **Qi–Wu–Zhang (QWZ) Dirac-point Chern parity and Haldane phase table (`QM-231`, `chern_table`, `chern_gap_closings_odd`, `chern_parity`).**
   Evaluating $\operatorname{sgn}(m + \cos k_x + \cos k_y)$ at the four high-symmetry Brillouin-zone points $k \in \{0,\pi\}^2$ gives $2C_1(m) = \operatorname{sgn}(m+2) - 2\operatorname{sgn}(m) + \operatorname{sgn}(m-2)$, which equals $(2, -2, 0, 0)$ at $m = (-1, 1, 3, -3)$ ($C_1 = (+1, -1, 0, 0)$), is odd at $m = \pm 2$, and is even for all $m \notin \{-2, 0, 2\}$; at $m = 0$ the gap also closes, the formula gives $0$, and $C_1$ is undefined there. In the Haldane honeycomb model, comparing $M^2$ against $27 t_2^2 s^2$ over $\mathbb{Q}$ classifies the topological phases $C = \mp 1$ ($|M| < |D|$) and trivial insulator $C = 0$ ($|M| > |D|$) without square roots.

#### 13.8.8 Pre-genesis to finite-QM derivation DAG mechanization (`DerivationDagQMClosure`)

The 177-node, 172-route pre-genesis to finite-QM derivation directed acyclic graph (`omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/dag_pregenesis_to_finite_qm/derivation_dag.json`) is mechanized in `lean/DerivationDagQMClosure.lean` (mirrored byte-for-byte in `lean4/quantum_mechanics/DerivationDagQMClosure.lean`, containing $116$ kernel-checked Lean 4 theorems with zero `sorry`) and paired with $31$ exact rational/integer witness families in `native/src/derivation_dag_witnesses.rs` (mirrored byte-for-byte in `omega_quantum_physics::derivation_dag_witnesses` and `omega_symbol_game::derivation_dag_witnesses`):

1. **DAG partition and dual-home witness floor (`master_dag_177_node_10_stage_and_172_route_partition_conservation`, `verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness`).**
   Across all $10$ stages (`PREGENESIS`, `GENESIS`, `MSSN_SN`, `WDP`, `L1_EMERGENCE`, `L1_TO_L2`, `FINITE_QM_CORE`, `FINITE_QM_DYNAMICS`, `FINITE_QM_STRUCTURE`, `IMPLEMENTATION`), the $177$ nodes partition into $132$ `PROVED_LEAN`, $0$ `CONDITIONAL`, $25$ `IMPORTED_ASSUMPTION`, $14$ `DEFINITION`, $3$ `ADMITTED_PRIMITIVE`, and $3$ `OPEN` nodes ($132 + 0 + 25 + 14 + 3 + 3 = 177$, with zero `CONDITIONAL` nodes remaining across all ten stages), while the $172$ routes partition into $149$ `DERIVED_LEAN`, $12$ `CONDITIONAL_ON_IMPORT`, and $11$ `GAP_NO_DERIVATION` routes ($149 + 12 + 11 = 172$). Every node carries at least two Lean 4 theorem bindings and two Rust witness bindings across the paper package and the workspace crates.
2. **Coordinatewise $\ell_1$ emergence, Tier-1 maximal-symmetry gauge proportionality, replica extensivity, and $Z$-pinched branch localization (`gs003_coordinate_l1_weighted_sum_and_orbit_collapse`, `gs001_maximal_symmetry_direction_independence_and_gauge_proportionality`, `wdp_ch08_c01_replica_extensivity_homogeneity_and_l2_separation`, `l1_qm020_c10_branch_pinching_and_residual_sector_orbit_closure`, Family 26).**
   Section 21 of `lean/DerivationDagQMClosure.lean` and Family 26 of `native/src/derivation_dag_witnesses.rs` establish: (i) coordinatewise weighted $\ell_1$ decomposition $\nu(x_0, x_1, x_2) = \sum_i x_i \nu(e_i)$ under disjoint-support additivity and single-axis homogeneity, collapsing to $w \sum_i x_i$ under edge-transitive automorphisms, with drop-one countermodels separating quadratic $(1+1)^2 = 4 \neq 2$, anisotropic weights $(1,2,1)$, and $\ell_\infty$ max gauges; (ii) Tier-1 direction independence $j(u) = j(v)$ on unit vectors when endomorphism contractions act transitively, yielding gauge proportionality $j(x) = j(u_0)\|x\|$ and single-orbit weight uniformity; (iii) disjoint-replica extensivity of both $\ell_1$ and $\ell_2^2$, paired with degree-1 homogeneity failure of $\ell_2^2$ ($100 \neq 50$ on $2\cdot(3,4)$) and disjoint-support additivity failure of unsquared $\ell_2$ ($5 \neq 3+4$); and (iv) off-diagonal annihilation under $Z$-decoherence pinching $A + ZAZ = 2\operatorname{diag}(d_0, d_1)$, whereby $2|+\rangle\langle+|$ and $2|-\rangle\langle-|$ share the identical diagonal shadow $\operatorname{diag}(2,2)$ while separating on $\operatorname{Tr}(X\cdot)$ ($+2 \neq -2$).
3. **Spanning-tree holonomy gauge triviality, bit-shadow $P_7\text{-}C_{10}$ Bloch-contraction refutation, bare-table CHSH / PR-box separation, and `O022` registry-relative minimality (`ds_qm063_tree_gauge_triviality_vertex_repair_and_l1_non_factorization`, `ds_qm072_bit_shadow_q1_q4_obstruction_and_p7_c10_bloch_refutation`, `ds_qm073_bare_table_separability_single_joint_bound_and_pr_box_obstruction`, `ds_qm090_093_o022_registry_minimality_and_tier3_pr_box_bridge`, Family 27).**
   Section 22 of `lean/DerivationDagQMClosure.lean` and Family 27 of `native/src/derivation_dag_witnesses.rs` establish: (i) the Gaussian-integer two-path coherent intensity identity $|z_1 + z_2|^2 = |z_1|^2 + |z_2|^2 + 2\operatorname{Re}(\bar{z}_1 z_2)$, quarter-turn vertex gauge invariance $|i z_1 + i z_2|^2 = |z_1 + z_2|^2$, explicit vertex-potential trivialization $(\phi_0,\phi_1,\phi_2,\phi_3) = (0, c_1, c_1+c_2, c_1+c_3)$ on any 3-edge spanning tree, and $\ell_1$ non-factorization ($4 \neq 0$ at unit modulus); (ii) classical bit-shadow collapse of $2|+\rangle\langle+|$, $2|-\rangle\langle-|$, and $I_2$ onto $(1,1)$ alongside the $P_7\text{-}C_{10}$ linear map $(r_x, r_y, r_z) \mapsto (2r_x, 0, r_z)$ that preserves the diagonal coordinate on $(0,0,1)$ ($r^2 = 1$) while expanding $(1,0,0)$ to $r^2 = 4 > 1$ without complete positivity; (iii) exact rank-1 local product decomposition of any single $2\times 2$ context table, the 16-vertex deterministic CHSH identity $S^2 = 4$ ($|S| = 2$), and the four-tier squared CHSH hierarchy $100 < 196 < 200 < 400$ ($2^2 < (14/5)^2 < (2\sqrt{2})^2 < 4^2$, cleared by $25$); and (iv) unique selection of Row 6 (complex-Hilbert CPTP) within the frozen 7-row `O022` capability registry, paired with the $[5,7]$ super-registry non-transfer witness ($\min(5,7) = 5 \neq 7$) and the $24 = 16 + 8$ decomposition of $(2,2,2)$ no-signaling extreme rays into $16$ local deterministic vertices and $8$ PR-box vertices.
4. **Three-layer $\mathrm{U}(1)$ selector exclusions, Everett reduced-state overlap and isometric refinement, threshold repair-image monotonicity, and four-tier plaquette descent (`ds_qm062_and_l1_u1_selector_frob_exclusions_and_gaussian_ring_injectivity`, `ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation`, `ds_qm101_threshold_repair_image_monotonicity_and_nogo_suppression_corollary`, `ds_qm206_four_tier_cochain_exactness_holonomy_invariance_and_nonfull_nonfaithful_descent`, Family 28).**
   Section 23 of `lean/DerivationDagQMClosure.lean` and Family 28 of `native/src/derivation_dag_witnesses.rs` establish: (i) the three-layer $\mathrm{U}(1)$ selector algebra across `DS-QM062-U1-SELECTOR-LAYERS` and `L1-U1-SELECTOR-OTHER-SEGMENT`, combining conjugation involution $S^2 = I_2$ ($S \neq I_2$), Frobenius exclusion of split-real zero divisors ($K^2 = +I_2$ with $(I_2+K)(I_2-K) = 0$) and non-abelian Pauli pairs ($X_2 Z_2 \neq Z_2 X_2$), and Gaussian-integer $\operatorname{cx}(a,b) = aI_2 + bJ$ ring additivity and injectivity; (ii) the Everett relative-state reduced-density record-overlap formula (`DS-QM094-EVERETT-RELATIVE-STATE-CONTACT`), where off-diagonal coherence $c_0 c_1 r$ vanishes at orthogonal record overlap $r = 0$, Pythagorean child sub-amplitudes $p^2 + q^2 = s^2$ conserve parent branch weight $p^2 w_0 + q^2 w_0 = s^2 w_0$, and the global swap observable separates the coherent entangled composite state from a genuinely collapsed diagonal mixture ($4 \neq 2$); (iii) combinatorial repair-image monotonicity (`DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE`, $B(x) \Rightarrow B'(x)$ implies $(1 - \mathbf{1}_{B'(x)}) \le (1 - \mathbf{1}_{B(x)})$), five-obligation conditional no-go suppression equivalence, and sub-threshold vs. super-threshold geometric scaling ($32 > 16 > 8$ vs. $96 < 144 < 216$); and (iv) 4-vertex plaquette cochain exactness $d_1(d_0 f) = 0$, coboundary invariance of plaquette holonomy, and Theorem 2.1 non-full / non-faithful diagonal descent $F_{\mathrm{Descent}}$ (`DS-QM206-BOUNDARY-SYNTHESIS`).
5. **Feynman two-slice action and refinement compatibility, discrete Hermitian graph Schrödinger mass conservation, diagonal exchange suppression, and Tier-3 survival / five-import cascade (`ds_qm032_feynman_refinement_compatibility_terminalizer_and_two_slice_action`, `ds_qm033_hermitian_graph_schrodinger_mass_conservation_and_lggr_holonomy`, `ds_qm073_diagonal_exchange_suppression_and_bell_three_clause_obstruction`, `ds_qm090_093_and_207_211_tier3_survival_rebit_tomography_and_five_import_cascade`, Family 29).**
   Section 24 of `lean/DerivationDagQMClosure.lean` and Family 29 of `native/src/derivation_dag_witnesses.rs` establish: (i) the finite-shadow two-slice free-particle action values $(2, 0, 2)$ on $\{-1, 0, 1\}$, two-step coarse-graining compatibility $r_{n,n+1}(r_{n+1,n+2}(k_2(y))) = k_0(y)$ vs. explicit `RefinementTear` refusal on mismatched intermediate slices, and the `CODA-A` convergence terminalizer (`DS-QM032-CONTINUUM-LIMIT-CONDITIONAL`); (ii) 2-vertex Hermitian graph Schrödinger probability mass rate conservation $\sum_v \dot{\rho}_v = 0$ via skew-symmetry of the off-diagonal probability current $(a_0 b_1 - b_0 a_1) + (a_1 b_0 - b_1 a_0) = 0$, paired with LGGR 3-cycle phase holonomy gauge invariance (`DS-QM033-SCHRODINGER-DISCRETE-COCHAIN`); (iii) characteristic-0 diagonal exchange suppression $c = -c \iff c = 0$ (`PL-GTOC-20` / `P8-C9`) vs. the $\mathbb{Z}/4\mathbb{Z}$ zero-divisor countermodel $2 \equiv -2 \pmod 4$, together with the three-clause Bell nature-claim obstruction (`DS-QM073-BELL-THEOREM-OBSTRUCTED`); and (iv) the `QM-093` Tier-3 survival theorem (`DS-QM090-093-QM-UNIQUENESS-TIER3`, with real-rebit local-tomography dimension failure $9 \neq 10$ vs. complex qubit $16 = 16$) and the 5-import `L1 -> QM` cascade (`DS-QM207-211-FIVE-IMPORT-CASCADE`).
6. **Genesis-to-WDP five-obligation bridge, residual sector-weight non-uniqueness vs. $C_4$ orbit selector, `QM-122` eight-extra finish table, and conductor-5 real-embedding / `C750` Baker dichotomy (`pg_wdp_genesis_bridge_o01_o05_observer_completion_and_diamond_curl`, `l1_residual_sector_weights_minimizer_nonuniqueness_and_dihedral_selector`, `l1_qm122_leftover_mnc_eight_extra_finish_table_and_dilation_classifications`, `fq_embedding_relativity_and_entropy_baker_dichotomy_closure`, Family 30).**
   Section 25 of `lean/DerivationDagQMClosure.lean` and Family 30 of `native/src/derivation_dag_witnesses.rs` establish: (i) the `GEN-WDP-O01..O05` five-obligation Genesis-to-WDP bridge gate, observer completion dimension decomposition $d_H + (d_K - d_H) = d_K$ (`GEN-WDP-46`/`70`), two-event causal diamond price-curl flatness vs. assertion-fee curl $(1+2)-(1+1)=1\neq 0$ (`GEN-WDP-42`/`45`), and rational scalar norm obstruction $p^2 \neq 2q^2$ (`PG-WDP-GENESIS-BRIDGE-OBLIGATIONS`); (ii) 4-cycle minimum-$\ell_1$ representative non-uniqueness $(1,1,0,0)$ vs. $(0,0,1,1)$ yielding distinct 2-sector weights $(2,0) \neq (0,2)$ at $\Phi_1 = 2$ without a selector (`QM-020` Thm 3), collapsed by the dihedral $C_4$ orbit average to $(4,4)$ (`L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED`); (iii) the `QM-122-C31..C37` eight-extra finish table ($3+4+1=8$), $\mathbb{Z}[i]$ two-mode mixing weight doubling $|z_0+z_1|^2 + |z_0-z_1|^2 = 2(|z_0|^2+|z_1|^2)$ (`QM-122-C34`), `swapI` norm preservation outside the 2 real coordinate permutations (`QM-122-C35`), and the $2\times 2 = 4$ reversible dilation count on $\mathrm{Bool}\times\mathrm{Bool}$ (`L1-QM122-LEFTOVER-MNC-NOT-RECOVERED`); and (iv) 2D pure-state Gram minor vanishing $c_0^2 c_1^2 - (c_0 c_1)^2 = 0$ under every real embedding vs. the conductor-5 mixed witness $W_5 = \operatorname{diag}(-2+\sqrt{5}, 3-\sqrt{5})$ Galois conjugate sign flip ($\operatorname{evalAtS}(9) = (1,3) > 0$ vs. $\operatorname{evalAtS}(-9) = (-17,21)$ with $\varphi(120)/2 = 16$, `FQ-GAP-REAL-EMBEDDING-CHOICE`), together with the Rényi-2 purity deficit $d^2 - (p^2 + (d-p)^2) = 2(dp - p^2)$ and `C750` prime-reduction linear form vanishing $\gamma = 0$ on pure weights vs. $\gamma = 6 \neq 0$ on the uniform 4-state mixture (`FQ-ENTROPY-DICHOTOMY-BAKER`).
7. **Three-carrier `L1 -> QM` survival, Busch 4-effect qubit tomography vs. Cabello non-PSD reconstruction, tensor projection vs. LU-rival exclusion, $\mathrm{U}(1)$ quarter-turn connectedness shadow, Stone vs. finite Cayley/root-of-unity dynamics, Wintner–Wielandt trace obstruction, and 200-series finite shadow closure (`fq_prim_to_qm_selection_and_gleason_busch_tomography_closure`, `fq_tensor_projection_rival_and_u1_connectedness_shadow_closure`, `fq_stone_dynamics_dichotomy_and_continuum_wintner_wielandt_closure`, `ds_qm034_035_050_051_095_200_series_finite_shadows_and_zero_conditional_dag_closure`, Family 31).**
   Section 26 of `lean/DerivationDagQMClosure.lean` and Family 31 of `native/src/derivation_dag_witnesses.rs` establish: (i) joint survival of the classical-simplex, GPT-cone, and complex-Hilbert carriers under bare difference and $\ell_1$ repair ($1+1+1=3 > 1$) vs. unique selection under the 6-import gate (`FQ-PRIM-TO-QM-SELECTION-OPEN`), together with exact $d=2$ Busch 4-effect IC-POVM Bloch inversion ($\det = 18 \neq 0$), non-quadratic $d=2$ indicator frames ($1+0 = 1$), and the Cabello 18-ray non-PSD Hermitian reconstruction witness $\operatorname{diag}(1,-1,2,2)$ (`FQ-GAP-BORN-UNIQUENESS-GLEASON`); (ii) rank-1 product projection factorization $\operatorname{tr}((E\otimes F)(\rho\otimes\sigma)) = \operatorname{tr}(E\rho)\operatorname{tr}(F\sigma)$ paired with single-swap LU-rival exclusion ($N_{C_2} = 0$, $N_{S_3} = -1 < 0$ at $2\times 2 = 4$, `FQ-GAP-TENSOR-UNIQUENESS`), and $\mathrm{U}(1)$ quarter-turn group closure $J^4 = I_2$ vs. sign-group collapse $(-1)^2 = +1$ and rational-slope density non-compactness (`FQ-GAP-U1-CIRCLE`); (iii) rational Cayley norm preservation $(1-t^2)^2 + (2t)^2 = (1+t^2)^2$ and discrete root-of-unity half-step non-uniqueness $(\pm J)^2 = -I_2$ vs. continuous Stone group parameters (`FQ-GAP-STONE-CONTINUOUS-TIME`), paired with the finite-dimensional Wintner–Wielandt trace identity $\operatorname{tr}(XP - PX) = 0 \neq d c$ and Kravchuk top-state defect $d - 1 - (d - 1) = 0$ (`FQ-GAP-CONTINUUM-HILBERT-LIFT`); and (iv) the finite-shadow algebraic core of the 200-series and dynamics stubs (`QM-034`/`035`/`050`/`051`/`095` and `QM-200..205`, `DS-QM034-035-050-051-095-RESERVED-STUBS`), reducing `CONDITIONAL` nodes across all ten stages of `derivation_dag.json` to zero ($132 + 0 + 25 + 14 + 3 + 3 = 177$).

## References

Numbers in square brackets refer to this list; it is also shipped as `docs/references.md`.

1. A. M. Gleason, “Measures on the Closed Subspaces of a Hilbert Space,” Journal of Mathematics and Mechanics 6, 885–893 (1957).
2. A. Cabello, J. M. Estebaranz and G. García-Alcaine, “Bell-Kochen-Specker Theorem: A Proof with 18 Vectors,” Physics Letters A 212, 183–187 (1996).
3. P. Busch, “Quantum States and Generalized Observables: A Simple Proof of Gleason's Theorem,” Physical Review Letters 91, 120403 (2003).
4. H. Weyl, “The Theory of Groups and Quantum Mechanics,” Dover Publications (1950).
5. N. D. Mermin, “Hidden Variables and the Two Theorems of John Bell,” Reviews of Modern Physics 65, 803–815 (1993).
6. A. Peres, “Incompatible Results of Quantum Measurements,” Physics Letters A 151, 107–108 (1990).
7. R. D. Sorkin, “Quantum Mechanics as Quantum Measure Theory,” Modern Physics Letters A 9, 3119–3127 (1994).
8. M. Schlosshauer, “Decoherence, the Measurement Problem, and Interpretations of Quantum Mechanics,” Reviews of Modern Physics 76, 1267–1305 (2004). [arXiv:quant-ph/0312059](https://arxiv.org/abs/quant-ph/0312059).
9. T. Maudlin, “Three Measurement Problems,” Topoi 14, 7–15 (1995). [doi:10.1007/BF00763473](https://doi.org/10.1007/BF00763473).
10. W. H. Zurek, “Decoherence, Einselection, and the Quantum Origins of the Classical,” Reviews of Modern Physics 75, 715–775 (2003). [doi:10.1103/RevModPhys.75.715](https://doi.org/10.1103/RevModPhys.75.715).
11. M. Horodecki, P. W. Shor and M. B. Ruskai, “General Entanglement Breaking Channels” (2003). [arXiv:quant-ph/0302031](https://arxiv.org/abs/quant-ph/0302031); journal version [doi:10.1142/S0129055X03001709](https://doi.org/10.1142/S0129055X03001709).
12. J. H. Carroll, *Projection Obstruction for Factorized States*, author-review version 6.9.16 (2026), §§4.3.2, 7.6, 7.10 and Appendix E. Local companion address: `companion_papers/projection_obstruction.md`.
13. J. H. Carroll, *Trace-Zero Repair Quotients on a Finite Graph: An Exact Qutrit Counterexample and the Correct Scalar-Divergence Dual*, Version 0.57.0 (2026-10-16). Local companion address: `companion_papers/trace_zero_quotient_duality_monograph.md` (byte copy of the sibling release `013_trace_zero_quotient_duality`).
14. J. S. Bell, “On the Einstein Podolsky Rosen Paradox,” *Physics* **1**, 195–200 (1964). [doi:10.1103/PhysicsPhysiqueFizika.1.195](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195).
15. J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, “Proposed Experiment to Test Local Hidden-Variable Theories,” *Physical Review Letters* **23**, 880–884 (1969). [doi:10.1103/PhysRevLett.23.880](https://doi.org/10.1103/PhysRevLett.23.880).
16. A. Fine, “Hidden Variables, Joint Probability, and the Bell Inequalities,” *Physical Review Letters* **48**, 291–295 (1982). [doi:10.1103/PhysRevLett.48.291](https://doi.org/10.1103/PhysRevLett.48.291).
17. B. S. Cirel'son, “Quantum Generalizations of Bell's Inequality,” *Letters in Mathematical Physics* **4**, 93–100 (1980). [doi:10.1007/BF00417500](https://doi.org/10.1007/BF00417500).
18. S. Abramsky and A. Brandenburger, “The Sheaf-Theoretic Structure of Non-Locality and Contextuality,” *New Journal of Physics* **13**, 113036 (2011). [doi:10.1088/1367-2630/13/11/113036](https://doi.org/10.1088/1367-2630/13/11/113036).
19. S. Abramsky, S. Mansfield and R. Soares Barbosa, “The Cohomology of Non-Locality and Contextuality,” *Electronic Proceedings in Theoretical Computer Science* **95**, 1–14 (2012). [doi:10.4204/EPTCS.95.1](https://doi.org/10.4204/EPTCS.95.1).
20. N. D. Mermin, “Simple Unified Form for the Major No-Hidden-Variables Theorems,” *Physical Review Letters* **65**, 3373–3376 (1990). [doi:10.1103/PhysRevLett.65.3373](https://doi.org/10.1103/PhysRevLett.65.3373).
21. T. Regge, “General Relativity without Coordinates,” *Il Nuovo Cimento* **19**, 558–571 (1961). [doi:10.1007/BF02733251](https://doi.org/10.1007/BF02733251).
22. Y. Aharonov and D. Bohm, “Significance of Electromagnetic Potentials in the Quantum Theory,” *Physical Review* **115**, 485–491 (1959). [doi:10.1103/PhysRev.115.485](https://doi.org/10.1103/PhysRev.115.485).
23. M. V. Berry, “Quantal Phase Factors Accompanying Adiabatic Changes,” *Proceedings of the Royal Society A* **392**, 45–57 (1984). [doi:10.1098/rspa.1984.0023](https://doi.org/10.1098/rspa.1984.0023).
24. A. Baker, “Linear Forms in the Logarithms of Algebraic Numbers (III),” *Mathematika* **14**(2), 220–228 (1967). [doi:10.1112/S0025579300003843](https://doi.org/10.1112/S0025579300003843).
25. B. Eastin and E. Knill, “Restrictions on Transversal Encoded Quantum Gate Sets,” *Physical Review Letters* **102**, 110502 (2009). [doi:10.1103/PhysRevLett.102.110502](https://doi.org/10.1103/PhysRevLett.102.110502).
26. *Native joint operations and a Genesis-to-Bell experiment*, The Symbol Game repository, revision `4a4fd192f` (2026); executable as `omega_engine/crates_rs/omega_wdp/src/genesis_bell.rs` with the tests `omega_engine/crates_rs/tests/omega_wdp/genesis_bell_joint.rs`.
27. A. Baker, “Linear Forms in the Logarithms of Algebraic Numbers (I),” *Mathematika* **13**, 204–216 (1966).

```

## `atlas/archive/quantum_like_files/finite_quantum_mechanics_claim_ledger.md`

- original: `atlas/archive/quantum_like_files/finite_quantum_mechanics_claim_ledger.md`
- sha256: `6149d66b784786c6f45f28575558b890c7c5f05328258d26aa87376423b183a6`
- words: 45219

```markdown
# Claim Ledger -- Finite Quantum Mechanics (consolidated)

> **Omega migration note.** The canonical register marks 27 of the published receipted Lean claims open. One additional row has different evidence and historical status. [Row comparison and source limits](publication_sources.md)

<!-- Source TeX uses underscores for subscripts, not Markdown emphasis. -->
<!-- markdownlint-disable MD049 -->

**Package:** `finite_qm` in `atlas/finite_quantum_mechanics`.

**AuthorityEffect:** None.

**Current projection:** 2026-10-14, from [claims/claim_ledger.yaml](claims/claim_ledger.yaml).
The historical application label `apps/finite_qm`, original generation date
2026-09-04 and citation `sealed-derivation-v1 (3100c4e)` describe the imported
ledger revision. They are not a current publication or proof certificate.

**Sources:** the 67 numbered source packages and the WDP source rows named in
the canonical YAML. Their historical observations and separate current-use
decisions are recorded in `claims/source_inventory.yaml` ([source availability](publication_sources.md#source-availability)).
The 13 changed originals and five divergent retained manuscripts are reconciled
for the pinned current imports under GAP-FQM-024/025. This does not replay a
historical proof receipt or equate unrecovered source versions.

## Read this first

Every row below copies the current statement, type, evidence and historical
source-status field from the canonical YAML. A historical source label such as
PROVEN is a quoted source observation; the current Type column and stated
premises control its use. The distribution counts classifications, not fresh
successful executions. Source restoration does not validate stale headers,
and no present-day tree-wide stub census is asserted here.

The manuscript distinguishes general written arguments, mechanized statements
with quantified premises, exact finite checks and numerical examples. Current
premises and remaining obligations are in its sections 1, 3, 11 and 13 and in
[gap_register.yaml](claims/gap_register.yaml).

## Distribution

| Type | Count | Meaning |
| --- | --- | --- |
| ASSERTED | 36 | Source proposal without admitted mechanical support for this claim. |
| SCOPE FENCE | 156 | A scope boundary or non-claim. |
| OPEN | 88 | An unresolved claim or conjecture. |
| DEFINITION | 104 | A declared definition. |
| UNTYPED | 48 | Historical source status still requires triage. |
| CONDITIONAL | 57 | A statement with explicit antecedents and imported structure. |
| REFUTED BY AUDIT | 31 | Historical audit refuted the source claim; do not cite it as true. |
| REFUTED BY COMPUTATION | 10 | A named countermodel refutes the source claim; the corrected boundary is in the statement. |
| LEAN PROVED (RECEIPTED) | 27 | Historical receipted source classification; receipt applicability remains subject to GAP-FQM-020. |
| FINITE COMPUTATION | 160 | Named finite computations with the domains and limits stated in each evidence field; not a general proof. |
| EXACT FINITE ALGEBRA | 80 | An exact algebraic result or finite decision at the declared scope. |
| FINITE FIXTURE | 12 | A declared regression fixture, not a general theorem. |
| DECLARED | 17 | An imported or supplied input. |
| REFUSAL | 7 | A typed refusal. |
| PARTIAL | 1 | A bounded result with the remaining obligation explicitly retained. |
| **Total** | **834** | |

## Current foundational scope

These programme summaries retain the old FQM identifiers for navigation. They
are separate from the 834 source-claim rows counted above. Full premises and
the distinction between algebra, Lean coverage and numerical examples are in
[manuscript section 1.1](finite_quantum_mechanics.md#11-an-eight-rung-inventory).

| Historical programme ID | Current scoped statement | Evidence boundary |
| --- | --- | --- |
| FQM-E1 | A density matrix is defined to be Hermitian, positive semidefinite and unit trace on a supplied matrix carrier. | Exact matrix predicates and numerical demonstrations have different implementation scopes; section 12 identifies the exact owner. |
| FQM-E2 | The declared depolarizing map scales a trace-zero difference by 1-p; it contracts trace distance at admitted CPTP parameters. | Section 11.35 gives the exact dimension/parameter checks and sampled pairs. |
| FQM-E3 | The supplied polar/sign witnesses attain the trace norm on the stated packets. | A quotient-duality certificate additionally requires the admissible repair space and correct dual constraint; section 11.35. |
| FQM-E4 | The declared Mermin-Peres grid has the specified commutation and parity products. | Fixed finite observable/context packet; sections 11.33 and 11.50. |
| FQM-E5 | The declared preparation, channel and projective-update examples preserve their checked state constraints. | Finite implementation checks do not derive preparations or measurement availability. |
| FQM-E6, FQM-F1 | On the declared integer subtraction carrier, D(x,y)=y-x is antisymmetric, satisfies the cocycle identity, and vanishes exactly when x=y. | Subtraction and equality on that carrier are supplied; this does not derive a native report relation or quantum carrier. |
| FQM-E7, FQM-F2 | Boundary maps of the declared finite two-complex satisfy d1 d0=0; stated circulation witnesses distinguish its exact and non-exact classes. | Selected Lean algebra is separate from the floating-point HiGHS quotient-mass implementation and its 1e-9 tolerance. |
| FQM-E8, FQM-E9 | Quotient mass is invariant under adding an admitted coboundary and supports the declared class diagnostic. | The legacy Python LP returns numerical values, not exact optimum/zero certificates; exact Rust packet certificates are separately scoped. |
| FQM-F3 | Positive-total nonnegative weights normalize to a scale-invariant profile. Born normalization follows from a supplied density/effect pairing and a POVM sum equal to identity. | The Born square, Hilbert carrier and effect domain remain imported; section 1.1 separates the general trace identity from the narrower Lean model. |
| FQM-F4 | Declared phase-sensitive mixing can distinguish equal diagonal profiles, and a quadratic readout has vanishing third-order interference. | Zero holonomy can still have a nonzero coherent cross term; the square and continuous phase carrier are not selected by this cancellation. |
| FQM-F5 | A supplied tensor carrier admits non-product vectors and the stated finite contextuality packet. | Neither the finite witnesses nor exclusion of one rival establishes uniqueness of composition. |
| FQM-F6 | Declared unitary steps preserve the supplied norm. Discrete dynamics do not select a continuous interpolation or Hamiltonian logarithm branch. | The QM_034/QM_035 entries in section 11 give the field- and carrier-dependent half-step and generator tests. |
| FQM-F7 | Supplied positive effects summing to identity give normalized nonnegative Born probabilities; declared channels and updates obey their stated quantum definitions. | A selected Kraus family may require square roots, while a larger rational family can avoid that extension; sections 1.1 and 12. |
| FQM-F8 | The finite constructions retain explicit boundaries at carrier selection, Born representation, composition, continuum interfaces and individual outcome selection. | No unconditional reconstruction is claimed; sections 5 and 13. |
| FQM-B1, FQM-B2 | A positive global four-response law gives the exact CHSH bound $|S|\leq2$; a supplied rational tensor model reaches $S=14/5>2$ and has no positive global joint extension. | Exact finite algebra under the stated joint-law and quantum-model premises; sections 11.33 and 13.8.2. |
| FQM-B3, FQM-B4 | Exact sum-of-squares certificates give $|S|\leq2\sqrt2$, and a static real $\mathbb Q(\sqrt2)$ witness attains equality. | The witness shows that specifically complex phase and continuous dynamics are not part of the static Bell minimum. |
| FQM-B5 | The Bell endpoint uses supplied composition, entangled state, observables, positivity and trace/Born pairing. | Scope fence: these inputs are not derived from primitive difference; section 13.8.2. |
| FQM-B6, FQM-B7 | Compatible context distributions express no-signalling/no-disturbance on the declared cover; a support-derived nonzero Čech class is a sufficient, incomplete contextuality witness. The scalar $\max(0,|S|-2)$ is only a CHSH violation margin. | A selected obstruction class is not the whole $H^1$ group, and its construction requires a coefficient presheaf and local section; section 13.8.3. |
| FQM-B8 | The Mermin--Peres target is outside the image of the exact $\mathbb F_2$ observables-to-contexts incidence map. | Its cohomological degree depends on a separately declared complex, while its quantum reading uses supplied Pauli operators; sections 11.50 and 13.8.3. |
| FQM-B9 | Regge deficit angles diagnose simplicial curvature but do not presently determine contextuality or a Bell bound. | RQ-10 returns `Unknown`; no `gamma_Cech = |epsilon|` or `S_CHSH <= min(4, 2 + |epsilon|)` theorem is claimed; section 13.8.3. |
| FQM-DAG1 | The 177-node, 172-route pre-genesis to finite-QM derivation DAG is mechanized across 116 Lean 4 theorems (`lean/DerivationDagQMClosure.lean` and `lean4/quantum_mechanics/DerivationDagQMClosure.lean`) and 31 exact Rust witness families (`native/src/derivation_dag_witnesses.rs`, `omega_quantum_physics::derivation_dag_witnesses`, and `omega_symbol_game::derivation_dag_witnesses`), partitioning into 132 `PROVED_LEAN`, 0 `CONDITIONAL`, 25 `IMPORTED_ASSUMPTION`, 14 `DEFINITION`, 3 `ADMITTED_PRIMITIVE`, and 3 `OPEN` nodes. | Finite algebraic and scope-fence theorems are kernel-checked in Lean 4 and witnessed in exact Rust arithmetic; continuum, infinite-dimensional, and imported Hilbert/Born/tensor/CPTP assumptions remain explicitly separated; section 13.8.8. |

Campaign-specific FQM-C identifiers are not part of the canonical 834-row source
ledger. Their dated campaign artifacts retain their own revision meaning;
current admitted consequences must be read with the manuscript's explicit
premises and current gap dispositions. This projection does not carry forward
an unqualified campaign-wide proof or closure label.

## Historical review summary -- 2026-10-12

This dated summary retains the scope of that review, not a new proof replay.

These entries supplement the historical ledger; archived claims and source pins
retain their original revision meaning. Full premises and reproduction records:
[Weyl/Gleason review](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/0a010adb194d217fa1079be1bdb53a287635e072/research/qm_formal_estate_and_crate_census.md).

| Current claim | Evidence class | Exact limit |
| --- | --- | --- |
| Normalized clock seed yields a verified Weyl intertwiner | Exact Rust construction; d=3 and d=6 regressions | Supplied primitive root, unitary Weyl pair, period and seed; no general irrep classification |
| Distinct clock plus shift-entry propagation forces a scalar commutant | Lean theorem over a field in every positive finite dimension | The clock spectrum and entrywise shift premise are inputs |
| Binary rational-plane frame function is nonquadratic | Lean theorem | All nonzero rational two-vectors and rational rescalings; no d>=3 uniqueness claim |
| Cabello nine-context integer assignment is impossible | Lean parity theorem | Fixed 18-ray configuration; not uniqueness of probability-valued frames |
| Four qubit effect readouts determine/recover a Hermitian candidate | Lean theorem | Global positive representation of the frame function is still open |
| Finite nonnegative frame data can reconstruct a non-PSD matrix | Lean witness and exact Rust regression | Exact density-state admission adds an independent PSD check |
| 864 declared noncyclic candidates are excluded against the fixed Weyl triad | Exact finite Rust enumeration | No row-phase or continuous-family exhaustion; no unrestricted MUB6 upper bound |

## Historical source upgrade suggestions -- imported 2026-09-04

The following quoted source suggestions retain their import-era paths and wording.
Current obligations are the explicitly scoped rows and gap register above.

From the `What would upgrade it` tables: the cheapest available map of what is missing,
written by whoever last understood each paper.

| Source | Claim | What would upgrade it | Difficulty | Lean/numerical? |
| --- | --- | --- | --- | --- |
| 001 | QM-001-C25 / C26 | Declare and replay a multi-interface survival ledger certified by an **external sealed CODA-FDA $\Pi^\sharp$** authority replay (not the local O021 prototype), turning the full SurvivesDescent theorem | Hard (external sealed authority dependen | Mechanical / Misc |
| 001 | QM-001-C22 / C29 | Vendor an in-tree, replayable O020 validator + the populated O022 seven-row registry (the §11 fenced block is currently empty) so the transition ledger and registry adjudication replay in the publishe | Low — fill the placeholder + vendor the | Misc / Numerical (reproducibility, **not honesty-gating**) |
| 002 | QM-002-C8 | Declare a concrete realization functor on the CODA-A residual subcategory and a category-level comparison identifying the realized closure unit with the CODA-FOC repair arrow, discharging the **unrest | Hard — requires a categorical realizatio | Prose (then optional LEAN4) |
| 002 | QM-002-C6 (analytic identity) | Mechanize the **scalar-bridge analytic identity** $\Phi_1([x])=$ quotient norm (inf over coboundaries of weighted-$\ell^1$): needs Mathlib quotient-norm + finite-dim image closedness. (Currently PROSE | Medium — real functional-analysis mechan | LEAN4 (**honesty-gating** — flips C6 from PROSE to MECHANIZE |
| 002 | QM-002-C9 | Vendor `code/gtla_qm_toys/cofiber_banach_bridge.py` into the published tree so the §6 witness replays in-tree | Low — a file move + re-run; no new mathe | Misc / Numerical (reproducibility, **not honesty-gating**) |
| 003 | C17 | Prove the general claim that any admissible reversible/composable residual-sector representation factors through a density-like carrier up to licensed coherence (with explicit coherence-license hypoth | Hard / research-level | Prose + later LEAN4 |
| 003 | ENC-1111 ⇄ paper | Citation-set alignment (VERIFIED 2026-06-18 at sign-off): `ResidualDensityBridge.lean` contains **both** `density_diagnostic_not_authority_certificate` (paper §2/§3 RDB-4) and `density_factor_not_join | Low (clerical, optional) | Mechanical |
| 003 | All RDB rows | Warm-`.lake` full `lake build QM` re-verify with fresh `#print axioms` per RDB module, replacing the recalled 2026-06-16 build provenance with a freshly dated audit. | Low (mechanical), RAM-bounded | LEAN4 / Mechanical |
| 006 | QM-006-C25 / C26 | Derive (not assert) the §18 residual-density recurrence for a *named* architecture with explicit $\lambda_{\mathsf{proj}},\mu_{\mathsf{repair}},\epsilon_{\mathsf{mix}}$ bounds, discharging the Tier-3 | Hard (the gap + pairing-floor lower boun | Prose / Numerical (mechanization optional after) |
| 006 | QM-006-C30 / C19 | Declare and replay the multi-interface survival ledger so the Tier-4 census ("one of only a few surviving systems") and the full SurvivesDescent theorem become checked, not open | Hard (requires the external sealed CODA- | Mechanical / Misc |
| 006 | QM-006-(Demos) | Vendor the `gtla_qm_toys` $M_2$ replay (Demo A) and the `projection_obstruction_benchmarks` CLI (Demo B) into the published tree so the demo pointers are replayable in-tree | Low — file vendoring | Misc / Numerical (reproducibility, **not honesty-gating**) |
| 006 | QM-006-C24 (O025a, absorbed from QM_070) | Mechanize the CODA-MUR-Q Kraus–Choi–Stinespring transport pentagon (O025a) coherence certificate $\chi_Q^{KCS}$ in Lean (the O025a pentagon is presented natively in QM_030 §4.4.1 / carried in QM_081; | Medium — finite linear-algebra identity | LEAN4 |
| 007 | QM-007-C13 | Mechanize the CODA-MUR-Q KCS pentagon (O025a) coherence certificate in Lean (turns the "Lean mechanization open" note into a mechanized representation-coherence certificate) | Medium (finite linear-algebra identity o | LEAN4 |
| 007 | QM-007-C23 / C24 | Declare + replay a multi-interface survival ledger so the O021 SurvivesDescent theorem and the comparative census become checked, not open (requires external sealed CODA-FDA $\Pi^\sharp$) | Hard | Mechanical / Misc |
| 007 | QM-007-C6 / C25 | Strengthen registry-relative minimality toward universal uniqueness (would require ruling out undeclared interfaces — the paper explicitly fences this as not proved) | Hard (open; may be false without further | Prose / Mechanical |
| 011 | QM-011-C9 | Supply the **external sealed CODA-FDA $\Pi_\sharp$** authority replay for the complex-Hilbert Born row, lifting `conditional_imported_complex_born_pairing_local_replay` from a local replay to a sealed | Medium-Hard — external sealed authority | Mechanical / Misc (**not honesty-gating** — row is correctly |
| 011 | QM-011-C13 | Prove a **Born-forcing** implication (declared compatibility skeleton + extra explicit axioms $\Rightarrow$ unique Born), or exhibit a finite counterexample making the import provably irreducible — wo | Hard — the central open reconstruction q | Prose (then optional LEAN4) |
| 011 | QM-011-C6 / C7 / C10 | Declare the missing **composite tensor / marginal / composition contract** for the GPT, Spekkens, and quaternionic rows so their composite tier becomes checked rather than undeclared/refused | Medium — per-carrier composition contrac | Mechanical / Numerical (**not honesty-gating** — rows correc |
| 011 | QM-011-C5..C11 | Vendor an **in-tree replayable seven-check pairing-audit harness** that re-derives every registry row's typed terminal status from its declared $(S,E,\langle\cdot,\cdot\rangle,T,\Pi_\sharp)$, with gol | Low-Medium — engineering harness over th | Mechanical / Numerical (reproducibility, **not honesty-gatin |
| 012 | ~~QM-012-C5~~ | ~~Mechanize `diag_density_*`, `purity_*`~~ → **DONE 2026-06-19** ([index:index:DiagonalDensity.lean](publication_sources.md#historical-lean-index); ENC-1126 MECHANIZED) | — | LEAN4 |
| 012 | QM-012-C8 | The licensed-coherence lift: when off-diagonal structure is admissible (cf. QM_003 RDB-06 licensed coherence) — the next, harder rung | Medium | Prose + Lean |
| 020 | C1 | Restore a lake build receipt for lean4/original_lean_20260809 (or point the paper's mirror at the real kernels); currently the mechanization claim rests on source text, not a replayed build. | | yes / no |
| 020 | C3 | Ledger row C3 lists bare [PROVEN], dropping the paper's own 'CONDITIONAL on chosen sector basis + imported linear representation' scope; the ledger should carry the same conditional tag as the paper h | | yes / no |
| 020 | C4 | Fix the dotted Lean citation (nested namespace L010_01_BornRedundancy does not exist in the source). | | yes / no |
| 020 | C5 | Add an executable Monte Carlo or exact finite-average test; keep the PROVEN CONDITIONAL tag as is. | | yes / no |
| 020 | C6 | Either relabel from '[PROVEN / SCOPE FENCE]' to SCOPE FENCE alone, or formalize a two-representation witness (two distinct structures inducing the same normalized law) to earn the PROVEN tag. | | yes / yes |
| 020 | C8 | The Theorem 7 prose has absorbed ~10 pages of generic Q-level bridge restatement far beyond ledger claim C8's one-line scope; either split the bridge material into its own claim rows or trim it to cit | | yes / no |
| 020 | C9 | Fix the notebook import path and add a test executing the w=(2,1,1) replay and the shadow expectation. | | yes / yes |
| 020 | QM-020-C2b | The Consequence line uses 'unique' and 'canonical'; uniqueness is quantified over the lp family and proven only for the p>1 branch. State the quantifier range explicitly (p>=1 norms) or drop the restr | | yes / no |
| 021 | QM-021-C5 | Mechanize `update_idem`, `outcomeProb_update`, `update_off`, `sectorWeight_update`, `total_update` in [index:index:MeasurementUpdate.lean](publication_sources.md#historical-lean-index) → flips EN | Low (elementary) | LEAN4 |
| 021 | QM-021-C9 | Extend to compatible refining sectors (composition of conditioning projections) and the incompatible/non-commuting case | Medium | Prose + Lean |
| 031 | ~~QM-031-C5~~ | ~~Mechanize `pathSum_eq_matpow`, `matpow_compose` (`FinitePathSum.lean`)~~ → **DONE 2026-06-19**: landed general over any finite index type + `CommSemiring` (`pathSum_eq_matpow`, `matpow_compose`, `ma | — | LEAN4 |
| 031 | QM-031-C14/C15 | Deriving Born-quadratic uniqueness from L1 additivity *without* the Gleason-type imports would upgrade the stand from "position" to "derivation" (and would change clause 4) | Hard / research-level | Prose then LEAN4 |
| 060 | QM-060-C3 | Either prove the small fiber-structure lemma (finite support, gauge global phase) in Lean or strip the U(1)^{\|E_w\|-1} sentence down to pure definition language. | | yes / yes |
| 060 | QM-060-C4 | Repoint the mechanization line to paths that exist (lean4/original_lean_20260809/qm_phase_fiber_interference.lean, qm_l010_01_born_redundancy.lean, qm_rdb_03_amplitude_phase_non_unique.lean); cite rea | | yes / no |
| 060 | QM-060-C5 | Add a packet-local runnable check of the example (restore the lib the notebook and pyproject reference, or point the mirror at the RDB03 theorems). | | yes / yes |
| 060 | QM-060-C9 | If the firewall is ever cited as mechanized, say the Lean statement is definitional (IsAuth := False), not a result. | | yes / yes |
| 060 | QM-060-MECH | Downgrade the label to 'constituents mechanized in archived pub-010 modules (paths listed); this packet's mirror is a scaffold', fix both stale pointers, and cite declarations that exist (e.g. PaperQF | | no / no |
| 060 | QM-060-C4 | Optional: a dedicated [index:index:SuperpositionFiber.lean](publication_sources.md#historical-lean-index) re-packaging pub-010's redundancy + cross term as the "fiber" statement | Low (re-packaging) | LEAN4 |
| 061 | QM-061-C4 | State in the theorem box that the mechanized statement quantifies over 2-sector integer amplitudes ({0,pi} phases); the complex finite-sector form is a prose corollary of the same witness, not the che | | yes / no |
| 061 | QM-061-C8 | Prove cross = g(holonomy) (or a discrete surrogate) to upgrade INTERPRETIVE to PROVEN; already registered as PL-QM044-1. | | no / no |
| 061 | QM-061-C16 | Qualify 'provably cannot restore once lost' as relative to a repair operator defined to act only on the coboundary flag of a 2-bit obstruction model, or supply a richer repair model in which irreparab | | yes / no |
| 061 | QM-061-LEDGER-MECH-HEADER \* | Recount axiom-free theorems under the pinned toolchain and fix the 'five axiom-free' count in paper (md:256) and ledger (:26) | | yes / no |
| 061 | QM-061-C8 | A closed-form theorem `cross = g(holonomy)` linking the numerical cross term to the holonomy value | Medium (needs the continuum cosine / a d | LEAN4 |
| 061 | QM-061-C15 | A specific architecture packet discharging $S_1$–$S_4$ with replayable evidence (would instantiate B1, not strengthen it) | Architecture-scale | Numerical/packet |
| 062 | QM-062-C2 | Either derive the slot transformation law in Lean from a phase action on a ModulusCarrier (closing the §0→§1 bridge), or annotate the ledger's C2 status with the slot-model conditionality the source f | | yes / no |
| 062 | QM-062-C4 | Fix the countermodel's name: call it ∏ₙ Z/(n+1) (or restrict to the direct-sum/colimit if Q/Z is intended — the direct sum would need a different carrier than Nat → Nat). | | yes / no |
| 062 | QM-062-C7 | Discharge the targeted C-ring-iso half (PL-QM046-1 remainder), or nothing — the [INTERPRETIVE] typing already matches the evidence. | | yes / no |
| 062 | QM-062-C8 | Only if promoted above INTERPRETIVE: state the synthesis as one Lean theorem whose hypotheses are the L1/L2/L3 predicates over a common carrier. | | no / no |
| 062 | QM-062-C7 | Remaining half: the ℂ (not just ℤ[i]) ring iso (+ the `rot_mul` matrix form, if wanted). The continuous $SO(2)=U(1)$ angle-addition half was **discharged 2026-06-22** — recursion cycle 005 mechanized | Low–Medium (needs Mathlib Complex) | LEAN4 |
| 062 | QM-062-C9/C10 | Discharge an import: derive continuity of reversible dynamics, or derive global field-uniqueness without local tomography | Hard / research | Prose then LEAN4 |
| 081 | QM-081-C4 | **Mechanize operator trace-norm contractivity on $M_n(\mathbb C)$** — for every CPTP map $\Phi$ and Hermitian density $\rho,\sigma$, $\|\Phi(\rho)-\Phi(\sigma)\|_1\le\|\rho-\sigma\|_1$ — promoting §5 (C4) | Non-trivial — needs Mathlib Schatten-1 + | LEAN4 (**not honesty-gating** — §5 is correctly imported `[S |
| 081 | QM-081-C3 | **Mechanize the spectral Conditional Trace-Distance Selection** (ENC-0246, `lean_status: NOT-STARTED`): a homogeneous + unitary-invariant + classical-reduction gauge equals $\tfrac12\|\cdot\|_1$ on Herm | Medium — a finite spectral reduction; EN | LEAN4 (**not honesty-gating** — C3 is correctly typed `[STAN |
| 081 | QM-091-N2 | **Construct (or refute the existence of) a CPTP-monotone *norm*** on Hermitian trace-zero operators not proportional to $\|\cdot\|_1$ — the breadth upgrade that would mechanize the full analytic non-sel | Hard — an open construction (`looks hard | LEAN4 / Prose (**not honesty-gating** — breadth is correctly |
| 082 | ~~QM-082-C4~~ | ~~Mechanize `stochastic_*`, `kraus_diagonal_stochastic`~~ → **DONE 2026-06-19** ([index:index:StochasticChannel.lean](publication_sources.md#historical-lean-index); ENC-1127 MECHANIZED; Kraus at | — | LEAN4 |
| 082 | QM-082-C6 | The CP lift proper: when off-diagonal/coherence transport is admissible (the CPTP structure above the classical kernel) — the harder rung | Medium | Prose + Lean |
| 090 | QM-090-C3 / C4 | Prove the five §2 conditions *force* complex Hilbert QM (reconstruction), or exhibit a non-QM contextual packet theory satisfying all five (counterexample) | Hard — central open question | Prose (then Lean) |
| 090 | QM-090-C11 / C12 | Lift O022 from registry-relative to a multi-interface / sealed-$\Pi^\#$ result | Medium-Hard — external sealed authority | Mechanical / Misc |
| 090 | QM-090-C13 | Vendor an in-tree replayable packet-distinguishability checker that grades Reading A vs Reading B on a declared packet | Low-Medium (engineering) | Mechanical / Numerical |
| 093 | QM-093-C18 / C4 | Discharge the external sealed CODA-FDA-Q $\Pi^\sharp$ replay (the condition-6 antecedent $\mathsf{SealedReplayTerminalizes}$, mechanized as a *genuinely consumed hypothesis* in `SurvivalTheorem.lean` | Hard (requires the external sealed $\Pi^ | Mechanical / Misc |
| 093 | QM-093-C11 | Lean-mechanize the CODA-MUR-Q KCS transport pentagon ($\chi_Q^{KCS}$) | Medium (finite linear-algebra identity o | LEAN4 |
| 093 | QM-093-C11 (ENC-0247) | Upgrade ENC-0247 (TRACE-001 / LT-L) from lean MECHANIZED-PARTIAL to flat MECHANIZED | Low–Medium (the `cptp_monotone_not_selec | LEAN4 / encyclopedia |
| 101 | QM-101-C9 | **Already done** — combinatorial repair-image monotonicity is MECHANIZED axiom-free as `OmegaCore.QM.repair_monotone` (ENC-1066); no open obligation | — | LEAN4 (done) |
| 101 | QM-101-C8 | Mechanize the §2 scoped corollary (the "no-go does not fire" step) in Lean so the suppression implication is checked, not prose-proved | Medium | LEAN4 |
| 101 | QM-101-C4/C11 | Discharge (or refute via a counterexample class) the architecture-class antecedent: a named realistic class meeting `H(Theta)` at human-significant scale | Hard | Prose / Numerical |
| 101 | QM-101-C7 | Populate THR-001 for a named surface-code architecture (replayable `QCRealizationPacket` fields) so the mapping is a checked worked instance | Medium | Numerical |
| 103 | QM-101-C11 | Replace the §9 illustrative fill with a **fully populated, replayable** packet for a named architecture, turning the schema into a checked instance | Medium — engineering + replay harness | Numerical / Misc (reproducibility, not honesty-gating) |
| 103 | QM-101-C5 | Mechanize the packet schema + refusal-terminal **decision procedure** (input packet → terminal/refusal) as a replayable checker, so `evidence_pipeline_Pi_sharp` is itself executable | Medium — engineering | Mechanical / Misc (reproducibility, not honesty-gating) |
| 110 | QM-110-C6 | General-graph `dim H¹ = E−V+C = b₁` via the components lemma `rank d₀ = V−C` | Medium (finite graph cohomology in Lean) | LEAN4 |
| 110 | QM-110-C8 | Mechanize `j(j+1)` as the `SU(2)` Casimir eigenvalue of `Ê·Ê` (de-import the eigenvalue) | Hard (`SU(2)` rep theory in Mathlib) | LEAN4 |
| 110 | QM-110-C10 | ~~ENC-secure the seven files' theorems~~ **DONE — ENC-1152** (ledger view `paper_qm030.md`) | — | `/omega-math-dev` ✓ |
| 110 | QM-110-C11 | The dynamics (Hamiltonian constraint) — finite shadow + convergence cert + descent trigger | Research / open in LQG | Prose then LEAN4 |
| 111 | QM-111-C2 | de-import the gauge group: continuum `SU(2)` Wilson loop + Riemann tensor (vs the `Q₈` shadow) | Hard (`SU(2)` rep theory / bundles in Ma | LEAN4 |
| 111 | QM-111-C4 | Levi-Civita uniqueness; *which* pairing is forced as the metric | Hard / research | Prose then LEAN4 |
| 111 | QM-111-C7 | ~~ENC-secure the five files' theorems~~ **DONE — ENC-1153** (ledger view `paper_qm031.md`) | — | `/omega-math-dev` ✓ |
| 111 | QM-111-C8 | the Einstein-equation dynamics — finite shadow + convergence cert + descent trigger | Research / Q-held for this finite-descen | Prose then LEAN4 |
| 121 | QM-121-C1 | Root qm_l010_01_born_redundancy.lean in an in-repo lake target (or attach a replay receipt path) so 'MECHANIZED (reuse)' is checkable here; replace the mirror stub with the real statement. | | yes / no |
| 121 | QM-121-C2 | Ledger's Definition-as-theorem audit paragraph still calls C2 PROVED-PROSE while the claim index says MECHANIZED — reconcile the stale text. | | yes / no |
| 121 | QM-121-C3 | Either import the QM.StochasticL1 source or delete that row from the theorem-status table; a MECHANIZED tag pointing at a declaration absent from the tree is not a receipt. | | yes / no |
| 121 | QM-121-C4 | Mark the choice-free graded-replay clause as imported-from-elsewhere or bring FinitePathSumReplay/FiniteFeynmanShadow into the tree. | | yes / no |
| 121 | QM-121-C5 | Fix the receipts paragraph to exclude rung 5, or discharge PL-QM043-1. | | yes / yes |
| 121 | QM-121-C10 | Scope 'forces some signed/cyclic carrier' explicitly to the mechanized Int slot-model; as written the restricted word 'forces' rides on toy-model evidence. | | yes / no |
| 121 | PL-QM043-1 | Remove the stub theorem or rename it so an open obligation cannot be counted as a proved declaration by tooling. | | yes / yes |
| 121 | OB-U1 | Same stub-removal as PL-QM043-1. | | yes / yes |
| 121 | OB-BORN | Same stub-removal as PL-QM043-1. | | yes / yes |
| 121 | ~~PL-QM038-1~~ | ~~Mechanize `diag_density_psd`, `diag_density_trace_one`, `purity_le_one`, `purity_one_iff_pure` (`DiagonalDensity.lean`)~~ | Low | LEAN4 |
| 121 | ~~PL-QM041-1~~ | ~~Mechanize `stochastic_preserves_simplex`, `stochastic_compose`, `kraus_diagonal_stochastic` (`StochasticChannel.lean`)~~ | Low–Medium | LEAN4 |
| 121 | ~~PL-QM042-1~~ | ~~Mechanize `pathSum_eq_matpow`, `matpow_compose`~~ | Low | LEAN4 |
| 121 | PL-QM043-1 | Optional superposition-fiber Lean (re-packages pub-010) | Low | LEAN4 |
| 121 | OB-U1 | Derive the $\mathbb{C}/U(1)$ phase carrier instead of importing (the $U(1)$-selector) | Hard / research | Prose then LEAN4 |
| 121 | OB-BORN | Derive Born-quadratic uniqueness from $\ell^1$ additivity without Gleason-type imports | Hard / research | Prose then LEAN4 |
| 200 | QM_200-C0 | Nothing at its stated strength — the ledger honestly labels it a stub definition. To advance beyond a slot reservation, the packet needs a declared carrier, a real inner-product admission statement, a | | yes / yes |
| 200 | QM_200-hdr-status-released | Delete or correct the RELEASED/v1.0 header block so it matches the binding status box (internal draft stub v0.1). | | no / no |
| 200 | QM_200-hdr-mechanism-inventory | Either empty the first table to match the OPEN table, or supply actual definitions (carrier, delta maps, quotient, ZeroRel preservation proof) with Lean/test backing for each filled slot. | | no / no |
| 200 | QM_200-hdr-witnesses | Remove the Witnesses entry, or ship an actual lib with a certifier and a test that can fail. | | no / no |
| 200 | QM_200-mutation-audit | Replace the file with an honest statement that no mutation audit has run (no code, no killable tests), or run a real audit once code exists. | | no / no |
| 200 | QM_200-claim-code-map-C1 | Delete the map entry or rewrite it to bind the real ledger id QM_200-C0 to code that actually exists. | | no / no |
| 201 | QM_201-C0 | The ledger entry itself is honest (typed [DEFINITION], status stub). To be fully honest the Lean decl should either be deleted or carry the reservation as a definition rather than a theorem named afte | | yes / yes |
| 201 | qm201-header-released-v1.0 | Remove the RELEASED/v1.0 header block or reconcile it with the body's internal-stub status box. One document, one status. | | no / no |
| 201 | qm201-header-mechanism-inventory | Delete the filled header inventory (it is generic boilerplate shared with other packets) or downgrade every slot to OPEN to match the body. 'Finite Cochain Completion' uses the restricted word 'comple | | no / no |
| 201 | qm201-header-witnesses-certifiers | Delete the row or write the certifiers. A witness slot naming artifacts that do not exist is a semantic lie regardless of AuthorityEffect: None. | | no / no |
| 201 | qm201-mutation-audit-100pct | Delete the audit file or replace it with an honest 'no code, no mutation testing performed' note until a real library and killable tests exist. | | no / no |
| 201 | qm201-claim-code-map-binding | Rewrite the map to reference only ledger claim ids and only modules that exist, or empty it. Fix or delete the notebook, run scripts, and pyproject packaging that all dangle on the same phantom module | | no / no |
| 201 | qm201-fig1-readout | Remove the figure from public_export or add the generating script and a test that reproduces it. A provenance-free figure in a public_export dir of a stub packet invites over-reading. | | no / no |
| 202 | QM_202-C0 | The ledger row itself is honest (DEFINITION/stub). No repair needed for the claim as stated, but the Lean stub QM_202_C0 : True adds nothing and should not be cited as evidence. | | yes / yes |
| 202 | QM_202-INV-cochain | Either delete the filled inventory values and leave the OPEN table (matching the body's own 'Internal Stub' status), or construct the finite cochain complex in code/Lean and cite it. | | no / no |
| 202 | QM_202-INV-zerorel | State as an open obligation, or supply a finite computation or Lean lemma showing the preservation on a declared carrier. | | no / no |
| 202 | QM_202-INV-witnesses | Remove the Witnesses inventory value or add the actual certifiers; as written it asserts artifacts that are absent from the packet. | | no / no |
| 202 | QM_202-INV-completionlaw | Mark OPEN (as the body's second inventory already does) or define the completion and evidence it. | | no / no |
| 202 | QM_202-DOC-mutation-audit | Replace with 'no mutation audit performed — no code exists' or run a real mutation audit against a real library with tests that can fail. | | no / no |
| 203 | QM_203-C0 | Honest at its stated strength (a stub slot reservation, nothing promoted). To advance it, the OPEN slots must be populated and the Lean statement replaced with an actual definitional statement instead | | yes / yes |
| 203 | QM_203-HDR-RELEASED | Delete the RELEASED v1.0 header and populated inventory, or downgrade them to match the stub body. One document cannot carry both RELEASED v1.0 and INTERNAL_STUB v0.1. | | no / no |
| 203 | QM_203-HDR-WITNESS | Remove the witness claim, or supply an actual certifier module that the notebook and test can import and that can fail. | | no / no |
| 203 | QM_203-MUTAUDIT | Delete the audit file or replace it with a real mutation run over real code with a killable test suite, including mutant counts. | | no / no |
| 203 | QM_203-CODEMAP | Rewrite the map to use only ledger ids and only modules that exist, or empty it. As it stands it is a broken pointer, not a claim-to-code binding, let alone a bijection. | | no / no |
| 204 | QM_204-C0 | The ledger row itself is honest as a slot reservation (it would sit at the H013/H017 seam once populated). But the ledger's 'Paper:' pointer names qm_204_born_uniqueness_import_boundary.md while the a | | yes / yes |
| 204 | QM204-HDR-STATUS-RELEASED | Delete the RELEASED/v1.0 header or demote it to match the body's READY_AS_INTERNAL_DRAFT_v0.1; one document cannot carry both statuses. | | no / no |
| 204 | QM204-HDR-WITNESS-CERTIFIERS | Either ship actual certifier code with failing-capable tests, or set the Witnesses slot to OPEN as the body's second inventory already does. | | no / no |
| 204 | QM204-HDR-MECHANISM-FILLED | Remove the filled header inventory (it appears to be generated boilerplate) or supply the actual constructions; the document currently asserts both 'filled' and 'OPEN' for every slot. | | no / no |
| 204 | QM204-MUTATION-AUDIT-100 | Replace the audit with 'not run — no code under test', or ship code plus killing-capable tests and a real mutation report. | | no / no |
| 204 | QM204-CLAIM-CODE-MAP-C1 \* | Delete or repoint the claim-to-code map row; register the claim id in the ledger only if real code lands | | no / no |
| 205 | QM_205-C0 | The claim as ledgered (a stub slot reservation) is honest. What is not honest is the surrounding packaging asserting more (see the header rows below); repair is to keep C0 as-is and strip the RELEASED | | yes / yes |
| 205 | QM205-HDR-MECH | Delete the filled inventory table (it is boilerplate pasted onto a stub) or actually declare the carrier, cochain complex, and quotient in the paper body with matching code/Lean objects, and reconcile | | no / no |
| 205 | QM205-HDR-WITNESS | Change the Witnesses slot to 'None' (matching the body's OPEN table) or ship the certifiers: a real library module, a test that can fail, and the Rust certifier the header names. | | no / no |
| 205 | QM205-STATUS-RELEASED | Demote the header to the stub status the binding status box already declares (v0.1, INTERNAL DRAFT), and align pyproject.toml's version string. | | no / no |
| 205 | QM205-MAP-C1 | Either delete the map (nothing to map for a stub) or make both ends real: add C1 to the ledger with an actual statement and create the named module with fallible behavior. | | no / no |
| 205 | QM205-MUT-AUDIT | Delete the file or replace it with an honest 'NOT RUN — no code under test' record; a 100% figure may only appear attached to a named tool, target, and replayable log. | | no / no |
| 206 | QM206-C1 | Define the four cochain groups and both differentials concretely on a named finite carrier, prove exactness at each node (im d^0 = ker d^1, Obs = coker d^1), and exhibit the claimed factorization for | | yes / yes |
| 206 | QM206-C2 | Either re-type as IMPORTED-from-QM-063 in the ledger (currently [PROVEN, CONDITIONAL]) or reproduce the lift construction locally with a checkable finite instance; the SU(2) extension needs its own ev | | yes / yes |
| 206 | QM206-C3 | State the invariance claim in the paper body with the boundary action defined, then verify it on a finite channel fixture (a computation that could fail) or mechanize; otherwise re-type as imported fr | | yes / yes |
| 206 | QM206-C4 | Exhibit the isomorphism: define both sides on a concrete finite carrier, give the map, prove bijectivity/structure-preservation (Lean or finite computation). Downgrade 'isomorphic'/'corresponds exactl | | yes / yes |
| 206 | QM206-C5 | Drop 'universal cofiber obstruction' wording or supply the cofiber construction; as a bare import fence the claim is already honest. | | yes / yes |
| 206 | QM206-C6 | Re-type as IMPORTED-from-QM-120 (ledger says [PROVEN, CONDITIONAL]) or reproduce the F2 parity computation locally as a test that could fail. | | yes / yes |
| 206 | QM206-C7 | Define GTOC and F_Descent precisely (objects, morphisms, composition), then prove non-faithfulness by exhibiting one finite pair of distinct morphisms with equal image (a 3-line computation) and non-f | | yes / yes |
| 207 | QM207-C1 | Replace the stub 'QM207_C1 : True := by trivial' with the actual statement (diag(p) fixed under conjugation by diag(e^{i phi}) on a finite carrier — a short Mathlib exercise); until then the ledger's | | yes / yes |
| 207 | QM207-C2 | Weaken 'requires importing a continuous U(1) phase fiber' to 'we import a U(1) phase fiber; L1 data cannot supply one (Thm 1.1), and the selection of continuous U(1) among admissible phase groups is n | | yes / yes |
| 207 | QM207-C3 | Either cite the specific QM-063 evidence (QCS-C2/C3) as the basis and mark the claim IMPORTED-FROM-QM063, or mechanize the two-path holonomy identity locally. Replace the restricted word 'equivalent' | | yes / yes |
| 207 | QM207-C4 | The fence itself is honest. Remove or annotate the stub theorem QM207_C4 — scaffolding a non-claim as a Lean 'theorem : True' manufactures the appearance of mechanization for a statement that is by de | | yes / yes |
| 207 | QM207-MC-obsphase (coined; main-claim he | Either construct Obs_Phase explicitly (flat U(1) connections modulo vertex gauge on a finite graph ~ H^1(G;U(1)), citing QM-063 QCS-C5/C7) and add it as a ledger row, or strike the H^1 assertion from | | no / no |
| 208 | QM208-C1 | Ledger types this [PROVEN]; it is definitional. Either reclassify as imported/definitional, or replace the True-stub with a real Lean lemma (additivity of the 1-norm on nonnegative pairs) so [PROVEN] | | yes / yes |
| 208 | QM208-C2 | Split the claim: (a) 'ℓ2 is imported' is honest as an import declaration; (b) 'requires importing' is a non-descent/impossibility claim needing a theorem — reuse QM-061/pub-010 Theorem 7 (identical L1 | | yes / yes |
| 208 | QM208-C3 | Two defects. (1) The stated iff fails at zero amplitude: c1=0, c2=1 gives I=0 for any phase convention, so the biconditional needs hypothesis w1,w2>0. (2) The ledger phrasing 'non-zero iff l2 norm is | | yes / yes |
| 208 | QM208-A1-no-interference-in-l1-without-l | Downgrade 'we prove' to an explicit import citing QM-061/pub-010 Theorem 7 (identical-L1-data (1,1)/(1,-1) witness), or state a precise class of L1 readout maps and prove non-descent over it locally. | | no / no |
| 208 | QM208-M1-ledger-canonicality (coined; le | Either add the inline claim ids/ledger to the paper body or change the canonicality line to state the ledger is the sole registry; fix the paper filename reference. By the ledger's own control rule th | | no / no |
| 209 | QM209-C1 | The commutativity of diagonal matrices is elementary and standard — write the two-line proof body (the paper states Theorem 1.1 with a QED box but no proof) or replace the Lean stub with the actual fi | | yes / yes |
| 209 | QM209-C2 | Split the claim: (a) the import declaration itself is honest as [IMPORTED] — state it that way; (b) the necessity half ('must be imported', 'cannot be represented ... without') is a non-derivability t | | yes / yes |
| 209 | QM209-C3 | Two fixes: (1) cite the actual QM-120 theorem names rather than asserting 'derive the exact contextuality obstruction class'; (2) fix the cohomological degree — QM-120's mechanized statement is s ∉ im | | yes / yes |
| 209 | QM209-PKG-WITNESS (coined) | Either ship the qm209_lib module with a real commutator computation (e.g. verify [Mf,Mg]=0 for random diagonal pairs and [sigma_x,sigma_z]=-2i*sigma_y as a can-fail numeric check, plus the 6-context p | | no / no |
| 210 | QM210-C1 | Either reuse the existing mechanization of this rung (pub-010/QM-020 Thm 1, PaperQF002.L010_01_BornRedundancy, per QM-121's mechanization line) with an explicit reuse pointer, or state and prove the t | | yes / yes |
| 210 | QM210-C2 | Keep as an import registration; for the non-derivability half, cite/reuse lean4/original_lean_20260809/qm_born_quadratic_countermodel.lean (QM.BornQuadraticCountermodel.born_not_forced_by_normalizatio | | yes / yes |
| 210 | QM210-C3 | Split the iff: (a) prove L_p validity locally or reuse QM.BornQuadraticCountermodel with an explicit scope note (ℚ/ℕ vs ℂ/real p); (b) state the Gleason direction as IMPORTED with the real citation, n | | yes / yes |
| 210 | QM210-WITNESS-CERTIFIERS | Delete the witness row or ship the actual library plus runnable certifiers; fix the launcher and notebook paths. | | no / no |
| 210 | QM210-MUTATION-AUDIT | Remove the mutation-audit document or replace it with a real suite over a real qm210_lib where at least one mutation demonstrably fails the test. | | no / no |
| 211 | QM211-C1 | State precisely which reading is claimed. The typing reading (a one-parameter R-indexed group requires R, which discrete data does not carry) is near-tautological and could be formalized honestly as a | | yes / yes |
| 211 | QM211-C2 | Retype from [PROVEN] to expository/organizational. A diagram is not a theorem; 'PROVEN Synthesis Diagram' in the §4 import ledger is a category error. If kept as a claim, it can only ever be a present | | yes / yes |
| 211 | QM211-C3 | Independence of five imports requires, for each import, a model carrying the other four that fails to be QM; non-derivability requires a per-import no-go proof; 'blocks full quantum mechanics' require | | yes / yes |
| 211 | QM211-C4 | The fence is honest in the paper but inverted in four packaging files: README.md ('Non-Claim'), docs/quick_start.md, docs/descriptions.md (Secondary Description), and docs/qm_211..._nonclaims.md all r | | yes / yes |
| 211 | QM211-W1-replayable-certifiers | Either ship the certifier library the inventory promises (with tests that can fail) or delete the Witnesses row. As it stands the row asserts evidence that does not exist. | | no / no |
| 211 | QM211-D1-mutation-audit | Remove the audit claim or run actual mutation testing against a real library with falsifiable assertions. | | no / no |

## Claims by source

### SRC-000 -- Primitive difference for quantum carriers

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/000_primitive_difference_for_quantum_carriers`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 000:QMC-T1 | Positive weighted L1 cochain quotient has exact circulation dual. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::quotient_mass_of_a_unit_circulation_is_attained_and_dual_certified`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::raw_mass_depends_on_the_representative_but_quotient_mass_does_not`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::quotient_mass_vanishes_on_forests_and_on_the_edgeless_graph`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::a_tampered_quotient_certificate_is_refused_by_the_functional_verifier` -- Phi1 proposed by omega_solvers, replayed primal and dual by omega_functional | PROVED . §1 LP proof; primal/dual tests |
| 000:QMC-T2 | Declared U(1) covariant difference is gauge covariant. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::covariant_difference_is_gauge_covariant_edgewise`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::the_swapped_gauge_convention_breaks_covariance` -- exact over unit Gaussian rationals | PROVED . §2 algebra; random-gauge tests |
| 000:QMC-T3 | Closed-loop holonomy is gauge invariant. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::closed_holonomy_is_gauge_invariant_and_open_transport_is_endpoint_covariant`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::walks_are_validated_against_the_declared_graph` | PROVED . §2 telescoping proof; loop tests |
| 000:QMC-T4 | Connection Laplacian is Hermitian PSD and gauge equivalent. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::connection_laplacian_is_hermitian_psd_and_reproduces_the_dirichlet_energy`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gauge_related_connections_have_unitarily_equivalent_laplacians`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::omega_holonomy_laplacian_is_the_entrywise_conjugate`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::the_psd_decision_rejects_indefinite_and_non_hermitian_matrices` -- PSD decided by exact LDL^T in omega_linear_algebra | PROVED . §3 adjoint proof; spectral tests |
| 000:QMC-T5 | Fixed-scale cochain exponential descends to U(1) gauge classes. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::exponentials_of_repair_related_cochains_are_gauge_equivalent`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::a_periodic_scale_loses_values_and_an_aperiodic_scale_does_not`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::the_exponential_refuses_non_integer_cochains_and_non_unit_scales`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::self_normalizing_by_raw_mass_is_scale_invariant_and_not_additive` -- integer cochains, declared unit u = exp(i alpha) in Q(i) | PROVED . §4 algebra; exact-repair tests |
| 000:QMC-T6 | Generalized Gell-Mann family is an orthonormal traceless-Hermitian basis. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_lie_theory/src/su_n.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_family_counts_gram_identity_and_real_independence`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_structure_constants_are_antisymmetric_close_and_satisfy_jacobi`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::su2_and_su3_structure_constants_match_the_standard_tables`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_expansion_reconstructs_traceless_hermitian_matrices_exactly` -- Gram and independence for N = 2..6, Jacobi and closure for N = 2..4 | PROVED . §5 proof; Gram tests |
| 000:QMC-P1 | Declared mass/phase embedding has unit L2 norm and explicit losses. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::mass_phase_embedding_is_unit_norm_and_many_to_one`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::exact_amplitudes_exist_only_for_square_probabilities`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::the_embedding_refuses_implicit_phases_and_invalid_masses` | PROVED / LOSSY . §6; tests |
| 000:QMC-NC1 | No quantum dynamics, Born-rule, carrier-emergence, or authority claim. | SCOPE FENCE | n/a -- a fence, not an empirical claim | SCOPE FENCE . §§3,6,8 |

### SRC-001 -- Tower walk / registry-relative interface lift

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/001_tower_walk_registry_relative_interface_lift`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 001:QM-001-C1 | Controlling implication: $\mathsf{Open}_{\mathrm{comm}}(w)\wedge\Lambda_Q\in\mathsf{LiftProtocol}\wedge\mathsf{ValidTransport}\wedge\mathsf{Resolve}\wedge\mathsf{MinimalInterface}\Rightarrow\mathsf{ForcedLift}_{R_{O022}}(\mathcal F_Q\mid K_{\mathrm{comm}},w)$ | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_canonical_walk_emits_a_registry_relative_ledger`; `native/tests/tower_walk_registry.rs::the_ledger_is_refused_when_any_antecedent_is_absent` -- registry-relative; lift protocol, admissibility and transport are declared inputs | [PROVEN, CONDITIONAL + the five named antecedents; registry-relative — NOT unconditional uniqueness] MECHANIZED ENC-1075 |
| 001:QM-001-C2 | The firewall: $\Phi_1(q)>0\not\Rightarrow\mathsf{LicensedLift}$; $[\mathsf{Hol}_\gamma,\mathsf{Hol}_{\gamma'}]\ne0\not\Rightarrow\mathsf{CPTP}$; $\mathsf{StructureDerived}(\mathcal F,c)\not\Rightarrow\mathsf{IsAuth}(t)$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] MECHANIZED ENC-1063, ENC-1076 |
| 001:QM-001-C3 | Status discipline: every transition is one of Derived / Imported / Conditional / Refused | DEFINITION | n/a -- definitional | [DEFINITION — claim discipline] |
| 001:QM-001-C4 | $D(x,y):=y-x$ primitive; $x=y\Leftrightarrow D(x,y)=0$ | DEFINITION | n/a -- definitional | [DEFINITION — primitive difference] |
| 001:QM-001-C5 | First finite cochain packet $C^0\to C^1\to C^2$, $d_1d_0=0$; $B^1,Q^1,Z^1,H^1$ and the weighted norm / functionals $\Phi_1,\Gamma_2$ | DEFINITION | n/a -- definitional | [DEFINITION — derived from the declared packet and norm] |
| 001:QM-001-C6 | Exact trichotomy: $\Phi_1=0\Rightarrow\mathsf{Exact}$; $\Phi_1>0,\Gamma_2=0\Rightarrow\mathsf{Survivor}$; $\Phi_1>0,\Gamma_2>0\Rightarrow\mathsf{Open}$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `native/src/m2_quantum_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::cochain_dimensions_and_the_exact_trichotomy`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals` -- classes decided by omega_functional | [PROVEN — general finite trichotomy] MECHANIZED ENC-1068 |
| 001:QM-001-C7 | Lift trigger: $\mathsf{LiftTrigger}(p,\rho)\Leftrightarrow\exists x,y,c:\,p(x)=p(y)\wedge p(\rho(c)x)\ne p(\rho(c)y)$; and $\mathsf{LiftTrigger}\not\Rightarrow\mathsf{LicensedLift}$ (yields $\mathsf{LiftRequired}$ only) | DEFINITION | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::a_context_that_separates_merged_points_is_a_lift_trigger`; `native/tests/tower_walk_registry.rs::lift_trigger_inputs_are_validated` | [PROVEN — lift trigger does not license; DEFINITION for the trigger predicate] MECHANIZED ENC-1076 |
| 001:QM-001-C8 | Omega-tower ascent over six roles (CODA-FOC / CODA-FDA / CODA-MUR / CODA-OR / CODA-CS / CODA-A); none of the upper layers mints authority; authority is gated only by finite descent | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE — role declarations + firewall] firewall ENC-1063 |
| 001:QM-001-C9 | CODA-FDA descent terminalizer $\Pi^\sharp:\mathsf{ClaimPacket}\to\mathbb T_{\mathsf{auth}}\cup\mathbb T_{\mathsf{scoped\_neg}}\cup\mathbb T_{\mathsf{refused}}$; infinite-looking semantics may propose a carrier but do not authorize without finite terminal replay | DEFINITION | n/a -- definitional | [DEFINITION — descent gate] firewall ENC-1063 |
| 001:QM-001-C10 | CODA-MUR transport certificate $\chi:F\circ G\Rightarrow G'\circ F'$; an uncertified translation is refused | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE — transport requirement] |
| 001:QM-001-C11 | CODA-CS continuum shadows: a continuum claim needs separately declared convergence / cofinality / error budget; else terminalize $\mathsf{OracleNeeded}(\mathsf{Convergence})$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — continuum non-promotion] MECHANIZED ENC-1078 |
| 001:QM-001-C12 | CODA-A typed residual closure $\mathsf{Res}_{\Lambda\Omega}(w):=\operatorname{cofib}(\mathsf{Absorb})(w)$ with five terminal types | DEFINITION | n/a -- definitional | [DEFINITION — residual closure typing] |
| 001:QM-001-C13 | Scalar edge branch: edge-decomposability + replica additivity select $J_{\mathrm{scalar}}(x)=\sum_e\omega_e\|x_e\|$ | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_rotational_branch_is_an_exact_surd_sum_and_rotation_invariant` | [PROVEN, CONDITIONAL + declared additivity axioms] |
| 001:QM-001-C14 | Internal $SO(k)$ branch: imported rotational symmetry + homogeneous scaling + convexity + edge aggregation give $j(x_e)=c\lVert x_e\rVert_2$, $J_{SO(k)}=\ell^1(E;\ell^2)$; arbitrary scalar failure does not derive an $SO(k)$ carrier | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_rotational_branch_is_an_exact_surd_sum_and_rotation_invariant` -- exact surd sums; SO(k) symmetry is a declared import | [PROVEN, CONDITIONAL / IMPORTED + the four declared hypotheses] |
| 001:QM-001-C15 | Quantum trace branch: with declared trace-distance axioms + CPTP compatibility + edge additivity, $j_Q(X_e)=\tfrac12\lVert X_e\rVert_1$, $J_{\mathrm{tr}}=\sum_e\tfrac12\omega_e\lVert X_e\rVert_1$; and $\mathsf{CPTPMonotone}(j)\not\Rightarrow j(X)=\tfrac12\lVert X\rVert_1$ | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::half_trace_norm_of_hermitian_2x2_matrices_is_exact`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization` | [PROVEN, CONDITIONAL / IMPORTED; object-type non-implication PROVEN] MECHANIZED ENC-1077 |
| 001:QM-001-C16 | Quantum pivot: a commutative packet cannot absorb the witness, $\mathsf{Open}_{\mathrm{comm}}(w)$; operator-order pressure $[\mathsf{Hol}_\gamma,\mathsf{Hol}_{\gamma'}]\ne0$ is pressure on the representation boundary, not a CPTP map / Born rule / Hilbert derivation | SCOPE FENCE | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::noncommuting_holonomies_are_detected_exactly`; `native/tests/tower_walk_registry.rs::the_declared_registry_has_exactly_one_resolver` -- non-absorption by exhaustive Mermin-Peres search; commutator is pressure only | [PROVEN — packet non-absorption; SCOPE FENCE on the commutator] firewall ENC-1076 |
| 001:QM-001-C17 | The canonical `ForcedLift` schema ($\Leftrightarrow$ form): $\mathsf{ForcedLift}_{R_{O022}}\Leftrightarrow\mathsf{Open}_{\mathrm{comm}}\wedge\exists(\Lambda_Q,\chi):\Lambda_Q\in\mathsf{LiftProtocol}\wedge\Lambda_Q\in\mathsf{Adm}_Q\wedge\mathsf{ValidTransport}\wedge\mathsf{Resolve}\wedge\mathsf{MinimalInterface}$; $\mathsf{MinimalInterface}$ is minimal only over the declared sub-interface registry, up to certified transport | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_canonical_walk_emits_a_registry_relative_ledger`; `native/tests/tower_walk_registry.rs::open_minimality_remains_an_explicit_condition_but_failed_minimality_is_refused` | [PROVEN, CONDITIONAL — registry-relative; explicitly not "every weaker formalism fails"] MECHANIZED ENC-1075 |
| 001:QM-001-C18 | Terminal distinction $\mathsf{LiftRequired}\ne\mathsf{StructureDerived}\ne\mathsf{IsAuth}$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] ENC-1063 |
| 001:QM-001-C19 | Finite quantum representation packet $\mathcal F_Q:\mathcal C_{\mathrm{fin}}^{op}\to\mathbf{Herm}^{fd}$; $\rho_U\succeq0,\operatorname{Tr}\rho_U=1$; POVM $\{E_{i,U}\}$; $p(i\mid U)=\operatorname{Tr}(E_{i,U}\rho_U)$; finite CPTP Kraus packet; quantum complex $C_Q^0\to C_Q^1\to C_Q^2$, $d_Q^1 d_Q^0=0$ | DEFINITION | n/a -- definitional | [DEFINITION / IMPORTED — declared finite quantum interface] |
| 001:QM-001-C20 | Linearized Born comparison $d_Q^1(\delta p,\delta E,\delta\rho)=\delta p-\operatorname{Tr}(E\,\delta\rho)-\operatorname{Tr}(\delta E\,\rho)$ | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_worked_example_is_accepted_and_d1_d0_vanishes`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals` | [PROVEN — packet-specific matrix identity] MECHANIZED ENC-1073 (full proof QM_005) |
| 001:QM-001-C21 | Per-role quantum realization table (CODA-FOC-Q…CODA-A-Q); CODA-FDA-Q checks exact/scoped terminal-evidence routes, all with AuthorityEffect::None | DEFINITION | n/a -- definitional | [DEFINITION] firewall ENC-1063; historical class disjointness ENC-1064 |
| 001:QM-001-C22 | Result O020 (Tower Walk Validator) separates obstruction / lift pressure / registry-relative lift / terminal authority; emits a transition ledger; refuses the ledger if a forced-lift prerequisite (e.g. valid transport) is absent | DEFINITION | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_canonical_walk_emits_a_registry_relative_ledger`; `native/tests/tower_walk_registry.rs::the_ledger_is_refused_when_any_antecedent_is_absent` | [DEFINITION / OPERATIONAL RULE — validator record schema + prototype surface] |
| 001:QM-001-C23 | "GTLA is not an origin theory; GTLA is a descent-authority theory" | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / INTERPRETIVE — core doctrine] |
| 001:QM-001-C24 | Survival-doctrine target: $\mathsf{SurvivesDescent}(\mathcal F\mid P)$ defined by declared-interface + finite-replay + quotient-repair + certified-transport + metric-subordination + $\exists t\in\mathbb T_{\mathsf{auth}}\cup\mathbb T_{\mathsf{scoped\_neg}}$ | DEFINITION | n/a -- definitional | [DEFINITION + OPEN — next theorem target] |
| 001:QM-001-C25 | $\mathsf{Imported}(\mathcal F_Q)\wedge\mathsf{VerifiedFiniteReplay}(P_Q)\Rightarrow\mathsf{SurvivesDescent}(\mathcal F_Q\mid P_Q)$; target is not $\mathsf{OriginDerived}(\mathcal F_Q)$; prototype O021 preserves `origin_derived=false`, `full_survives_descent_claim=false`, `external_sealed_pi_sharp_supplied=false` | OPEN | none | [OPEN — full survival theorem; prototype PROVEN import-preserving] cf. PL-QM005-2 (external sealed $\Pi^\sharp$) |
| 001:QM-001-C26 | The stronger comparative sentence (QM is one of only a few known surviving systems) requires a declared multi-interface survival ledger and sealed CODA-FDA authority replay | OPEN | none | [OPEN — comparative census fenced] cf. QM-081-C30 / PL-QM005-2 |
| 001:QM-001-C27 | Strict non-claims box (does not derive QM, does not explain why the universe is quantum, $\Phi_1>0$ alone does not select complex Hilbert QM, commutator does not derive CPTP, CPTP-monotone does not select trace distance, interface/Born/CPTP/tensor rule are imported, finite-shadow replay is not a universal continuum reduction, structure terminal $\ne$ authority terminal, registry-relative minimality $\ne$ universal uniqueness, prototype is not a comparative census) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] ENC-1063, ENC-1078 |
| 001:QM-001-C28 | Audited endpoint: classical representation failure can require a declared quantum realization-interface lift **only relative to an explicit registry and replay protocol** | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — the conditional thesis] MECHANIZED ENC-1075 |
| 001:QM-001-C29 | O022 registry audit: seven declared candidates — six fail/refuse, `complex_hilbert_cptp_packet` resolves; $\mathsf{MinimalInterface}(\mathcal F_Q,w)$ proved **relative to the declared seven-row registry only**; does not promote into universal uniqueness | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_declared_registry_has_exactly_one_resolver`; `native/tests/tower_walk_registry.rs::a_failed_m2_replay_removes_the_only_resolver`; `native/tests/tower_walk_registry.rs::minimality_is_relative_to_the_rows_declared` -- minimality relative to the declared rows only | [PROVEN, CONDITIONAL — registry-relative; not universal, not origin] MECHANIZED ENC-1075 |
| 001:QM-001-C30 | `real_hilbert_rebit_packet` fails on the exact local-tomography discriminator $9\ne10$ | EXACT FINITE ALGEBRA | `native/src/tower_walk_validator.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `native/tests/tower_walk_registry.rs::the_declared_registry_has_exactly_one_resolver` -- 3 * 3 = 9 != 10 | [WORKED EXAMPLE — STANDARD local-tomography dimension count] |
| 001:QM-001-C31 | O022a cofiber-to-Banach bridge: $R_\Lambda(X):=\operatorname{Cofib}(c_{\Lambda,X})$ distinguished from $Q^1_{\mathrm{sep}}:=C^1/\overline{\operatorname{im}(d_0)}$; for the declared finite-repair specialization $\Phi_1([x])=\lVert[x]\rVert_{\mathsf{BanachShadow}(R_\Lambda^{\mathsf{repair}}),\mathsf{quot}}$; refuse $\Phi_1=R_\Lambda$ (ill-typed); refuse the unrestricted CODA-A bridge until a realization functor is supplied | SCOPE FENCE | n/a -- a fence, not an empirical claim | [PROVEN, CONDITIONAL — declared finite-repair specialization only; SCOPE FENCE on the refusals] cf. ENC-1077 (Φ₁ scalar vs R-Λ object separation), QM_001 |

### SRC-002 -- Cofiber to Banach quotient bridge

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/002_cofiber_to_banach_quotient_bridge`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 002:QM-002-C1 | Two distinct residual constructions exist: $R_\Lambda(X):=\operatorname{Cofib}(c_{\Lambda,X})$ at CODA-A vs $Q^1_{\mathrm{sep}}:=C^1/\overline{\operatorname{im}(d_0)}$ at the CODA-FOC Banach boundary; they are **not** identified by notation alone; a bridge requires a declared realization functor + closure-unit specialization | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — non-identification by notation] firewall ENC-1063 |
| 002:QM-002-C2 | Ambient categories: unrestricted $R_\Lambda$ lives in an $(\infty,1)$-category $\mathcal C$ with finite pushouts; the finite repair specialization is $\operatorname{Arr}(\mathsf{FinBan}_{\mathbb R})$ (finite-dim real Banach spaces, bounded linear maps), repair packet supplies $d_0:C^0\to C^1$ | DEFINITION | n/a -- definitional | [DEFINITION — ambient categories + repair packet] |
| 002:QM-002-C3 | Specialized closure map $c_{\Lambda,X}:=d_0$, repair residual $R_\Lambda^{\mathsf{repair}}:=\operatorname{Cofib}(d_0)=\operatorname{coker}(d_0)$ (in $\mathsf{FinBan}_{\mathbb R}$ the cofiber is the cokernel) | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_quotient_norm_vanishes_exactly_on_repairs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::equal_quotient_norms_do_not_determine_the_cofiber_object` | [DEFINITION — closure-unit specialization] |
| 002:QM-002-C4 | Banach realization $\mathsf{BanachShadow}(R_\Lambda^{\mathsf{repair}}):=C^1/\overline{\operatorname{im}(d_0)}$ with quotient norm $\|[x]\|_{\mathsf{quot}}:=\inf_{\alpha\in C^0}\|x-d_0\alpha\|_{1,\omega}$ | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_certified_value_is_the_infimum_over_the_image` | [DEFINITION — finite repair realization + quotient norm] |
| 002:QM-002-C5 | Finite-dimensional linear images are closed: $\overline{\operatorname{im}(d_0)}=\operatorname{im}(d_0)$, hence $\mathsf{BanachShadow}(R_\Lambda^{\mathsf{repair}})\cong C^1/\operatorname{im}(d_0)$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_quotient_norm_vanishes_exactly_on_repairs` -- membership decided by omega_linear_algebra row reduction | [STANDARD — finite-dim subspaces are closed (functional analysis)] |
| 002:QM-002-C6 | **Theorem O022a (scalar bridge):** for a declared finite weighted-$\ell^1$ repair packet and every $[x]\in C^1/\operatorname{im}(d_0)$, $\Phi_1([x])=\|[x]\|_{\mathsf{BanachShadow}(R_\Lambda^{\mathsf{repair}}),\mathsf{quot}}$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_certified_value_is_the_infimum_over_the_image`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_quotient_norm_is_a_norm_on_classes`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::a_graph_packet_is_a_repair_packet_with_the_same_quotient_norm` -- source Lean only stored a supplied equality | **[PROVEN — prose, CONDITIONAL + H1: finite-dim repair packet, $c_{\Lambda,X}:=d_0$]** — the analytic identity is the standard finite-dim quotient-norm fact (prose). **NOT mechanized**: `phi1_eq_banachShadow` is a definitional `rfl` store/read ($\Phi_1 x =$ the cofiber object's scalar field), not the inf/$\ell^1$ identity; mechanizing it is OPEN. (2026-06-18 triage: prior MECHANIZED tag was RED.) Tower twin ENC-0056 (gttc, CONDITIONAL) |
| 002:QM-002-C7 | **Required refusal (type separation):** $\Phi_1=R_\Lambda$ is refused as ill-typed — left side is a scalar quotient-norm functional, right side a categorical cofiber object; the cofiber object is strictly richer than its scalar shadow | SCOPE FENCE | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::equal_quotient_norms_do_not_determine_the_cofiber_object` | [SCOPE FENCE / PROVEN type-separation] MECHANIZED ENC-1077 (`cofiber_richer_than_scalar`, axiom-free — two distinct cofiber objects share a Banach-shadow norm) |
| 002:QM-002-C8 | **Required refusal (unrestricted CODA-A bridge):** the unrestricted $\Phi_1([x])=\|[x]\|_{\mathsf{BanachShadow}(\operatorname{Cofib}(c_{\Lambda,X})),\mathsf{quot}}$ remains refused until a realization functor is declared on the relevant CODA-A residual subcategory and a category-level comparison identifies the realized closure unit with the CODA-FOC repair arrow | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / OPEN — unrestricted CODA-A bridge not proven, not claimed] |
| 002:QM-002-C9 | Executable witness: $d_0=(1,-1,0)$, $\omega=(1,1,1)$, $x=(0,0,1)$ give $\Phi_1([x])=\inf_\alpha(2\|\alpha\|+1)=1$ and independently $\|[x]\|_{\mathsf{BanachShadow},\mathsf{quot}}=1$ | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_papers_executable_witness_has_quotient_norm_one` | [WORKED EXAMPLE — hand-checkable instance of C6; both sides $=1$] |
| 002:QM-002-C10 | Status: `proved_for_declared_finite_repair_specialization`; this is a bridge theorem, not an origin theorem and not an authority mint | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — no authority minted] firewall ENC-1063 |

### SRC-003 -- Residual density calculus (L1/L2 boundary) -- redirect stub

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/003_residual_density_calculus_l1_l2_boundary`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 003:QM-003-C1 (RDB-1) | Finite nonnegative residual masses, total `M>0`, normalize to sector weights `p(s)=mu(s)/M` (a probability distribution). | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density`; `native/tests/residual_density_boundary.rs::ledgers_refuse_empty_negative_and_zero_mass` | `[PROVEN]` . MECHANIZED — `QM.RDB01.normalizedResidualWeights_probability` (ENC-1111) |
| 003:QM-003-C2 (RDB-2) | Normalized weights embed as a finite diagonal density `rho_diag`: diagonal-PSD, trace one, sector-basis measurement returns `p`. | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density` | `[PROVEN]` . MECHANIZED — `QM.RDB02.residualDensityRepresentation_certificate` (ENC-1111) |
| 003:QM-003-C3 (RDB-3) | Sector probabilities do not determine phase/sign data; coherence-sensitive mixing distinguishes phase witnesses that weights identify. | EXACT FINITE ALGEBRA | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::sector_weights_do_not_determine_phase` | `[PROVEN]` . MECHANIZED — `QM.RDB03.sectorProbabilities_do_not_determine_phase_sign`; `QM.RDB03.sameWeights_but_mixing_changes_descended_weights` (reuses pub-010 witness) |
| 003:QM-003-C4 (RDB-3b) | The diagonal residual-density report is **orientation-blind / nonfaithful**: it records absolute residual mass and identifies distinct signed residual orientations. | EXACT FINITE ALGEBRA | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_report_is_orientation_blind` | `[PROVEN]` . MECHANIZED — `QM.RDB13.orientationBlindResidualDensity_nonfaithful`; `QM.RDB13.not_orientationBlindResidualWeights_injective` (ENC-1111) |
| 003:QM-003-C5 (RDB-4) | A density diagnostic may factor through the residual quotient while the joint `(density, authority)` readout does **not** factor — local density green ⇏ authority green. | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::an_observer_that_merges_states_a_hidden_readout_separates_is_nonfaithful`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` -- the authority coordinate is a hidden readout the density does not determine | `[PROVEN]` . MECHANIZED — `QM.RDB04.densityDiagnostics_no_authority_promotion`; `QM.ResidualDensityBridge.density_diagnostic_not_authority_certificate` |
| 003:QM-003-C6 (RDB-5) | A clean local marginal (partial trace / observer forgetting) can coexist with a global quotient obstruction. | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::equal_edge_masses_can_hide_different_quotient_classes` | `[PROVEN]` . MECHANIZED — `QM.RDB05.localGreen_globalRed_marginal_density`; `QM.ResidualDensityBridge.marginal_factor_not_joint_factor_of_hidden_witness` |
| 003:QM-003-C7 (RDB-5b) | Coarse-grained local diagnostics can merge sectors while a hidden/global coordinate still separates states; local greenness ⇏ global obstruction absence. | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::an_observer_that_merges_states_a_hidden_readout_separates_is_nonfaithful`; `native/tests/obstruction_management_firewall.rs::locally_green_fragments_compose_while_a_hidden_glue_stays_red` | `[PROVEN]` . MECHANIZED — `QM.RDB10.coarseObserver_local_green_global_red_witness`; `QM.RDB10.not_localDiagnosticGreen_implies_not_globalRed` |
| 003:QM-003-C8 (RDB-6) | Off-diagonal/coherent terms are admissible only under a five-field coherence license; a phase declaration alone does not construct licensed coherence. | SCOPE FENCE | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::coherence_is_admitted_only_under_a_complete_license` | `[PROVEN]` (firewall) + `[SCOPE FENCE]` (a license is not asserted to exist) . MECHANIZED — `QM.RDB06.licensedCoherence_iff_all_fields_true`; `QM.RDB06.not_phaseRelation_implies_licensedCoherence` |
| 003:QM-003-C9 (RDB-7) | A valid diagnostic channel report is `authorityEffectNone` by construction; channel validity does not imply an authority terminal. | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . MECHANIZED — `QM.RDB07.report_authorityEffectNone`; `QM.RDB07.not_channelDiagnosticValid_implies_authority` |
| 003:QM-003-C10 (RDB-12) | A finite row-stochastic residual channel preserves total mass and sends nonnegative source mass to nonnegative output mass; it remains a learning/update diagnostic only. | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::a_row_stochastic_channel_preserves_mass_and_nonnegativity` | `[PROVEN]` . MECHANIZED — `QM.RDB12.pushforward_totalMass_eq`; `QM.RDB12.pushforward_nonnegative`; `QM.RDB12.channelPushforwardDiagnostic_not_authority` |
| 003:QM-003-C11 (RDB-8) | Branch proposal weights normalize while branch representation does not promote ontology (branches are candidate repairs/lifts, not worlds). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::branch_search_ranks_strict_descent_lexicographically`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . MECHANIZED — `QM.RDB08.branchProposalWeights_probability`; `QM.RDB08.branchSearch_probability_and_no_ontology_promotion` |
| 003:QM-003-C12 (RDB-11) | A branch-ranking diagnostic can exist with no branch accepted and does not promote authority — search ordering is not the descent gate. | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::branch_search_ranks_strict_descent_lexicographically`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . MECHANIZED — `QM.RDB11.branchRankingDiagnostic_no_authority_promotion`; `QM.RDB11.not_branchRankingDiagnostic_implies_acceptance` |
| 003:QM-003-C13 (RDB-9) | Even a complete local coherence license does not construct a primitive licensed lift without independent source-obstruction/new-carrier/replay/residual-reduction/closure fields. | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/src/campaigns/residual_density_calculus.rs`; `native/tests/obstruction_management_firewall.rs::a_complete_coherence_license_does_not_license_a_lift` | `[PROVEN]` . MECHANIZED — `QM.RDB09.licensedCoherenceLift_iff`; `QM.RDB09.not_licensedCoherence_implies_primitive_lift` |
| 003:QM-003-C14 | Residual Density Representation Theorem: any finite quotient-residual sector system with nonnegative mass and `M>0` has a trace-one diagonal-PSD density whose sector-basis measurement recovers the normalized weights. | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density`; `native/tests/residual_density_boundary.rs::a_diagonal_density_reads_back_as_a_ledger_and_normalised_ledgers_are_fixed` | `[PROVEN]` (= RDB-1 + RDB-2) . MECHANIZED — `QM.RDB01.*`, `QM.RDB02.*` (ENC-1111) |
| 003:QM-003-C15 | Worked example: `mu=(3,1,0)` → `p=(3/4,1/4,0)`, `rho=diag(3/4,1/4,0)`, trace 1, purity `Tr(rho^2)=5/8` (mixed); `(2,-3)`/`(-2,3)` share weights `(2/5,3/5)` (orientation-blind). | EXACT FINITE ALGEBRA | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density`; `native/tests/residual_density_boundary.rs::the_report_is_orientation_blind` | `[WORKED EXAMPLE]` . computed (finite, hand-checkable) |
| 003:QM-003-C16 | Plan002 Rust surface (`residual_density_bridge`, `QuantumDensityEngine`, `omega_id_run`) emits weights/trace/purity/entropy/concentration as diagnostics with `AuthorityEffect::None`; the exact verifier does not consume them. | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[DEFINITION / OPERATIONAL]` + `[SCOPE FENCE]` (hard invariant: no density diagnostic changes terminal authority) . implemented 2026-06-16 (criteria 1–8); not a theorem |
| 003:QM-003-C17 | The "stronger future target" (any admissible reversible/composable residual-sector representation factors through a density carrier up to licensed coherence) is **not** claimed. | OPEN | none | `[OPEN]` (explicitly deferred) . needs a separate representation theorem + coherence-license hypotheses |
| 003:QM-003-C18 | Does not derive QM, Born uniqueness, Everett ontology, or quantum authority; does not identify residuals/LLM-traces/H1 with physical quantum systems; no diagnostic accepts/rewards/certifies/terminalizes. | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE]` (Refused) . requires imported empirical + representation assumptions |

### SRC-004 -- General obstruction management calculus

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/004_general_obstruction_management_calculus`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 004:QM-004-C1 | QM-like density structure appears when finite additive obstruction mass is lifted from an L1 residual account into an L2 representation layer (Abstract thesis). | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | `[INTERPRETIVE]` . Framing thesis; the *firewall* parts are mechanized (QM-004-C5–QM-004-C20). The thesis itself is the paper's reading of those facts, explicitly *not* a derivation of physical QM. |
| 004:QM-004-C2 | "Local Green != Global Red absence" (governing slogan, §0/§4). | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::equal_edge_masses_can_hide_different_quotient_classes`; `native/tests/obstruction_management_firewall.rs::locally_green_fragments_compose_while_a_hidden_glue_stays_red` -- the slogan's finite content: LGGR witnesses exist | `[PROVEN]` (as a finite obstruction pattern) . GOMC-04/GOMC-07 + RDB-05/RDB-10; `QM.GOMC07.composedLocalGreen_globalRed`, `QM.GOMC04.joint_not_factor_of_hidden_separation`. Authority-fenced (no authority claim). |
| 004:QM-004-C3 | The native GOMC pipeline (PrimitiveDifference → … → authority/refusal) (§1). | DEFINITION | n/a -- definitional | `[DEFINITION]` . Pipeline definition, not a theorem. |
| 004:QM-004-C4 | A finite GOMC instance = (primitive differences, residual quotient, obstruction mass, observer quotient, representation carrier, update/search rule, descent gate) (§2 table). | DEFINITION | n/a -- definitional | `[DEFINITION]` . Component table; "carrier is not itself authority" is the typed C8/C11 result, not this row. |
| 004:QM-004-C5 | Finite residual mass normalizes to sector weights (§3). | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density` | `[PROVEN]` . `QM.RDB01.normalizedResidualWeights_probability` (ENC-1111). |
| 004:QM-004-C6 | Normalized residual weights embed as diagonal density diagnostics (§3). | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density` | `[PROVEN]` . `QM.RDB02.residualDensityRepresentation_certificate` (ENC-1111). Diagonal only. |
| 004:QM-004-C7 | Sector weights do not determine phase/sign/coherence (§3). | EXACT FINITE ALGEBRA | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::sector_weights_do_not_determine_phase` | `[PROVEN]` . `QM.RDB03.*`, `QM.RDB13.*` (ENC-1111). |
| 004:QM-004-C8 | The general representation layer does not imply descent authority (§3, §7, GOMC-03). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . `QM.GOMC03.not_gomcDiagnostic_implies_descentAuthority`; `representationLayerReport_no_authority_promotion`. Import-free, axiom-free witness. |
| 004:QM-004-C9 | Observer quotients can be locally green and nonfaithful on a hidden/global coordinate (§3, §8, GOMC-04). | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::an_observer_that_merges_states_a_hidden_readout_separates_is_nonfaithful` | `[PROVEN]` . `QM.GOMC04.joint_not_factor_of_hidden_separation`, `observerQuotient_nonfaithful_witness`. Import-free. |
| 004:QM-004-C10 | Finite channel/search update traces remain non-authorizing unless descent closes separately (§3, §9, GOMC-05). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . `QM.GOMC05.traceDiagnosticOnly_no_descentAuthority`, `not_traceDiagnosticOnly_implies_descentAuthority`. Import-free. |
| 004:QM-004-C11 | Well-formed residual ledgers and finite diagonal densities are two faces of the same diagonal bookkeeping boundary (§3, §10, GOMC-06). | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::a_diagonal_density_reads_back_as_a_ledger_and_normalised_ledgers_are_fixed` | `[PROVEN]` . `QM.GOMC06.diagonalResidualDensity_boundary`, `diagonalDensity_normalization_fixed`; universality `universality_trace_one`/`universality_psd_diag` (Mathlib import, sorry-free). |
| 004:QM-004-C12 | Locally green observer fragments compose into a locally green pair while a hidden glue coordinate stays red (§3, §11, GOMC-07). | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::locally_green_fragments_compose_while_a_hidden_glue_stays_red` | `[PROVEN]` . `QM.GOMC07.composedLocalGreen_globalRed`, `locallyGreenFragments_globallyRed_witness`. Import-free. |
| 004:QM-004-C13 | L1/simplex readout data does not uniquely select a Born pairing without imported effects (§3, GOMC-08). | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::simplex_readouts_do_not_select_the_born_pairing` | `[PROVEN]` . `QM.GOMC08.born_pairing_requires_import` (axiom-free), `QM.GOMC08A.l1_does_not_uniquely_select_born` (Mathlib companion). |
| 004:QM-004-C14 | Amplitude coordinates do not supply licensed coherence without declared phase/interference (§3, GOMC-09). | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/src/campaigns/residual_density_calculus.rs`; `native/tests/obstruction_management_firewall.rs::amplitude_coordinates_do_not_fix_coherence`; `native/tests/residual_density_boundary.rs::coherence_is_admitted_only_under_a_complete_license` | `[PROVEN]` . `QM.GOMC09.amplitude_not_implies_licensed_coherence`, `coherence_license_boundary` (axiom-free); `GOMC09A.amplitude_presentation_is_non_unique` (Mathlib). |
| 004:QM-004-C15 | Finite diagnostic channel/search closure cannot mint authority while the descent gate is closed (§3, GOMC-10). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . `QM.GOMC10.closure_firewall_sequence`, `permanent_firewall_blocks_authority` (Mathlib, sorry-free). |
| 004:QM-004-C16 | Hosted finite Hilbert/Born/CPTP structure stays authority-null under the firewall (§3, GOMC-11). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` -- hosted structure reaches only diagnostic reports whose authority tag is fixed at None | `[PROVEN]` . `QM.GOMC11.qm_structures_are_authority_null` (axiom-free witness), `GOMC11A.*` (Mathlib). |
| 004:QM-004-C17 | Missing reconstruction imports terminalize as packet-relative obstruction, not a universal impossibility theorem (§3, GOMC-12). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::missing_imports_terminalize_as_packet_relative_obstruction` | `[PROVEN]` . `QM.GOMC12.s4_reconstruction_is_obstructed`, `GOMC12A.missing_field_is_packet_relative_obstruction`, `GOMC12A.primitive_core_is_obstructed_not_impossible` (Mathlib). Explicitly *not* an impossibility theorem. |
| 004:QM-004-C18 | Obstruction branch search ranks strict descent proposals by positive improvement mass while the terminal gate stays separately closed (§3, §12, GOMC-13). | FINITE COMPUTATION | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::branch_search_ranks_strict_descent_lexicographically` | `[PROVEN]` . `QM.GOMC13.searchDiagnosticOnly_no_descentAuthority`, `strictDescentProposal_not_authority`, `strictBranchSearchWitness_no_authority`; Rust `omega_engines::obstruction_branch_search`. Import-free. |
| 004:QM-004-C19 | The composed GOMC diagnostics report (global density, observer quotient, channel pushforward, branch density, LGGR) is one executable diagnostics slice (§3, §6). | SCOPE FENCE | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[DEFINITION / OPERATIONAL]` + `[SCOPE FENCE]` . Rust `omega_engines::quantum::gomc_diagnostics`; `omega_id_run` `evidence/gomc_diagnostics.json`. Hard invariant: every report `AuthorityEffect::None`; not loaded by the verifier. Code slice, not a theorem. |
| 004:QM-004-C20 | Channels are admissible diagnostic updates that preserve declared validity while minting no authority (§6). | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/src/obstruction_management_calculus.rs`; `native/tests/residual_density_boundary.rs::a_row_stochastic_channel_preserves_mass_and_nonnegativity`; `native/tests/obstruction_management_firewall.rs::the_composed_report_is_authority_null_on_every_path` | `[PROVEN]` . `QM.RDB12.*` (finite row-stochastic residual channel: mass preserved, output nonnegative, diagnostic-only). |
| 004:QM-004-C21 | The branch ensemble may *look* Everett-like; it is not a claim about worlds (§5). | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[INTERPRETIVE]` + `[SCOPE FENCE]` . Reading; the math (RDB-08/RDB-11, GOMC-13) only ranks proposals, never accepts a branch. |
| 004:QM-004-C22 | GOMC supersedes the assumption that quantum formalism is the most basic language for the Omega program (but not QM as a predictive empirical theory) (§13). | UNTYPED | none | `[INTERPRETIVE]` . Program-ordering claim, explicitly scoped; carries no formal content. |
| 004:QM-004-C23 | Physical QM follows from GOMC. | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE — REFUSED]` . §3 last row, §14 Nonclaims. Requires imported empirical + representation assumptions. **Refused.** |
| 004:QM-004-C24 | Next theorem targets: noncommuting repair constraints; coherence-license criteria; MCTS↔descent interface (§15). | DEFINITION | n/a -- definitional | `[OPEN]` . Frontier definitions; not yet mechanized. |

### SRC-005 -- Finite quantum packet theorem for M2

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/005_finite_quantum_packet_theorem_m2`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 005:QM-005-C1 | Lead result: a well-formed finite $M_2$ packet has $d_Q^1 d_Q^0 = 0$ and a decidable diagnostic/refusal classification into ExactClass / ClosedResidual / ActiveClosureFailure / Refusal | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_worked_example_is_accepted_and_d1_d0_vanishes`; `native/tests/finite_m2_packet.rs::a_gauge_displacement_classifies_as_exact_repair_with_a_replayable_witness`; `native/tests/finite_m2_packet.rs::a_closed_residual_outside_the_gauge_image_carries_a_separator`; `native/tests/finite_m2_packet.rs::a_declared_born_mismatch_lands_in_c2_as_active_closure_failure`; `native/tests/finite_m2_packet.rs::the_verifier_refuses_in_its_declared_order` | [PROVEN — assembled in PO-D19e from PO-D19a–d; historical constructor receipt MECHANIZED ENC-1073 + ENC-1071] |
| 005:QM-005-C2 | Complex Hilbert space, the Born rule, and CPTP dynamics are **IMPORTED** as declared packet fields, not derived | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — IMPORTED, never derived] |
| 005:QM-005-C3 | The classifier mints no authority (CODA-FOC-Q diagnostic; landing in diagnostic classes / typed refusals; no terminal, `CertifiedAuthority`, or sealed $\Pi_Q^\sharp$) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — $\mathsf{StructureDerived} \nRightarrow \mathsf{IsAuth}$; firewall ENC-1063] |
| 005:QM-005-C4 | $M_2$ packet schema: the record $\mathsf{M2Pkt}$ of required fields (coefficient domain, carrier, states, effects, POVMs, channels, Born table, complex, norms, verifier, refusals) | DEFINITION | n/a -- definitional | [DEFINITION — packet schema] |
| 005:QM-005-C5 | Typed refusal constructors (ParseFailure, MissingField, …, NumericUndecidable); no refusal constructor is an authority constructor | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION + SCOPE FENCE — typed refusals; none is an authority constructor] |
| 005:QM-005-C6 | PO-D19a Schema Completeness: $V_Q(P)=\mathsf{Accept} \Rightarrow \mathsf{WF}_{M_2}(P)$ — every required field is present, typed, replayable | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_verifier_refuses_in_its_declared_order`; `native/tests/finite_m2_packet.rs::a_rational_amplitude_damping_channel_is_accepted_and_applied_exactly` -- VerifiedM2Packet has no constructor besides verify | [PROVEN — verifier-soundness; near-tautological (field-presence is one of the ordered Accept checks); MECHANIZED ENC-1067] |
| 005:QM-005-C7 | PO-D19a non-claim: schema completeness does not prove the schema is the **only** possible $M_2$ packet schema | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — completeness, not uniqueness] |
| 005:QM-005-C8 | PO-D19b cochain identity: $d_Q^1 d_Q^0 = 0$ on declared $M_2$ gauge-repair coordinates, and every Born-pairing violation lands in $C_Q^2$ (Born **invariance** under gauge repair, not selection) | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_worked_example_is_accepted_and_d1_d0_vanishes`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals`; `native/tests/finite_m2_packet.rs::a_declared_born_mismatch_lands_in_c2_as_active_closure_failure` -- Born invariance under gauge repair, not selection | [PROVEN — MECHANIZED ENC-1073; Lean `BornDefectCancellation.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`] |
| 005:QM-005-C9 | PO-D19c computability: $\Phi_Q$ and $\Gamma_Q$ are computable by the declared finite verifier; the zero/nonzero decision is unconditional finite exact linear algebra | CONDITIONAL | `native/src/m2_quantum_packet.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `native/tests/finite_m2_packet.rs::a_gauge_displacement_classifies_as_exact_repair_with_a_replayable_witness`; `native/tests/finite_m2_packet.rs::a_closed_residual_outside_the_gauge_image_carries_a_separator` -- declared polyhedral l1 norm; Phi_Q replayed by omega_functional | [PROVEN, CONDITIONAL + H1] — H1: a declared admitted exact norm routine ($\ell^1$ polyhedral with primal/dual certificate, or $M_2$ Hermitian trace-norm) or a replayable oracle; else `UndeclaredNorm` / `NumericUndecidable`, not `Accept` |
| 005:QM-005-C10 | PO-D19d trichotomy: $\operatorname{Tri}_Q$ is total, decidable, mutually exclusive, and witness-producing on accepted finite $M_2$ packets; non-accepted packets receive exactly one typed refusal | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::a_gauge_displacement_classifies_as_exact_repair_with_a_replayable_witness`; `native/tests/finite_m2_packet.rs::a_closed_residual_outside_the_gauge_image_carries_a_separator`; `native/tests/finite_m2_packet.rs::a_declared_born_mismatch_lands_in_c2_as_active_closure_failure`; `native/tests/finite_m2_packet.rs::residuals_must_live_in_c1` -- source row mis-typed REFUSAL; it is the classifier's totality claim | [PROVEN — MECHANIZED ENC-1071; Lean `M2PacketClassifier.lean` `triQ_unique` / `triQ_never_refusal` / `triQ_exact_closed`; reuses ENC-1064, ENC-1068] |
| 005:QM-005-C11 | PO-D19e Full Finite Quantum Packet Theorem: for every finite exact $M_2$ packet (declared fields + exact norm routines + replayable evidence), $d_Q^1 d_Q^0 = 0$ and every declared residual admits a decidable, witness-producing classification; the classifier does not mint authority | DEFINITION | n/a -- definitional | [PROVEN — genuine assembled implication of PO-D19a–d; conjuncts MECHANIZED ENC-1073 + ENC-1071; **NOT** the packet definition relabeled] |
| 005:QM-005-C12 | Worked example over $\mathbb Q(i)$: $\rho=\mathrm{diag}(1,0)$, $E$ the equal-superposition effect, $p=\tfrac12$, gauge generator $A$ → $d_Q^1 d_Q^0(A)=0$ and $\mathsf{ExactClass}$; a contrasting $p=\tfrac34$ residual → $\mathsf{ActiveClosureFailure}$ in $C_Q^2$ | EXACT FINITE ALGEBRA | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_worked_example_is_accepted_and_d1_d0_vanishes`; `native/tests/finite_m2_packet.rs::a_declared_born_mismatch_lands_in_c2_as_active_closure_failure` | [WORKED EXAMPLE — exact in $\mathbb Q(i)$, hand-replayable] |
| 005:QM-005-C13 | Falsifiability: package fails if an accepted $M_2$ packet shows $d_Q^1 d_Q^0 \ne 0$, or $\operatorname{Tri}_Q$ fails to terminate / produce a witness / assign exactly one diagnostic/refusal result | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals`; `native/tests/finite_m2_packet.rs::the_verifier_refuses_in_its_declared_order` | [FALSIFIABILITY] |
| 005:QM-005-C14 | Implementation binding: the current Python witness checks only the linearized Born-defect slice (`d_Q_1_d_Q_0_zero`); it is supporting evidence, not the full PO-D19a–e implementation | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — partial witness, not full implementation] |

### SRC-006 -- Quantum realization requires finite descent

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/006_quantum_realization_requires_finite_descent`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 006:QM-006-C1 | GTLA is a descent-authority theory, not an origin theory; it audits authority promotion, not QM as a formal system | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / INTERPRETIVE — core doctrine] |
| 006:QM-006-C2 | The four-tier discipline (definitional / conditional-engineering / open conjecture / comparative census) | DEFINITION | n/a -- definitional | [DEFINITION — claim discipline] |
| 006:QM-006-C3 | The authoritative quantum object is a bounded `QuantumPacket` $(\mathcal H,\rho,\mathsf{Obs},\mathsf{Chan},M,C_Q^\bullet,d_Q,\Phi_Q,\Gamma_Q,\Pi_Q^\sharp)$ | DEFINITION | n/a -- definitional | [DEFINITION] |
| 006:QM-006-C4 | The CODA-FOC-Q diagnostic layer is a 3-term finite cochain complex $C_Q^0\to C_Q^1\to C_Q^2$ with $d_Q^1 d_Q^0=0$; $B_Q^1,Q_Q^1,H_Q^1,\Phi_Q,\Gamma_Q$ defined | DEFINITION | n/a -- definitional | [DEFINITION] |
| 006:QM-006-C5 | The native quantum trichotomy $\operatorname{Tri}_Q$ classifies every residual as `Exact / Survivor / Open` | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals`; `native/tests/finite_m2_packet.rs::a_closed_residual_outside_the_gauge_image_carries_a_separator` | [PROVEN — general finite trichotomy] MECHANIZED ENC-1068 |
| 006:QM-006-C6 | The Čech contextuality embedding $\iota:\check H^1\to Q_Q^1$ is one-way only; the Čech invariant misses probabilistic contextuality | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — declared loss, not an equivalence theorem] |
| 006:QM-006-C7 | The $M_2$ Born defect lands in $C_Q^2$ via $d_Q^1(\delta p,\delta E,\delta\rho)=\delta p-\operatorname{Tr}(E\,\delta\rho)-\operatorname{Tr}(\delta E\,\rho)$ | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::a_declared_born_mismatch_lands_in_c2_as_active_closure_failure` | [PROVEN — packet-specific matrix identity] |
| 006:QM-006-C8 | $d_Q^1 d_Q^0 = 0$ for the $M_2$ packet (Born/trace invariance under exact unitary/gauge repair) | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_worked_example_is_accepted_and_d1_d0_vanishes` | [PROVEN] MECHANIZED ENC-1073 (Born Defect Cancellation) |
| 006:QM-006-C9 | Finite Quantum Packet Theorem (Tier 2): finite-dim CODA-FOC-Q, computable $\Phi_Q$ (LP in $\ell^1$-polyhedral cases), computable $\Gamma_Q$, **decidable** trichotomy, constructive witnesses | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals`; `native/tests/finite_m2_packet.rs::a_closed_residual_outside_the_gauge_image_carries_a_separator`; `native/tests/finite_m2_packet.rs::the_verifier_refuses_in_its_declared_order` | [PROVEN — finite/constructive] classifier core MECHANIZED ENC-1064 / ENC-1068 / ENC-1071 |
| 006:QM-006-C10 | Theorem 1 (GTQ Bounded Evidence Eligibility): checked evidence only via replayable descent plus terminal-policy receipts under $\Pi_Q^\sharp$; exact case $\Phi_Q=\Gamma_Q=0$, scoped case tolerance envelope; neither route mints authority | CONDITIONAL | `native/src/descent_evidence_routes.rs`; `native/tests/finite_descent_interface.rs::evidence_routes_partition_into_exact_and_scoped_classes`; `native/tests/finite_descent_interface.rs::certified_m2_values_route_to_exactly_one_class` | [PROVEN, CONDITIONAL + declared packet/verifier/gauge/tolerance] disjoint terminals MECHANIZED ENC-1064; firewall ENC-1063 |
| 006:QM-006-C11 | The historical evidence-route sets are disjoint: $\mathbb T_{\mathsf{auth},Q}=\{\mathsf{ExactQuantumReplay},\mathsf{UniqueOutput}\}$ vs $\mathbb T_{\mathsf{scoped\_neg},Q}=\{\mathsf{ApproxQuantumReplay}(\varepsilon),\mathsf{QuantumSurvivor}\}$ | EXACT FINITE ALGEBRA | `native/src/descent_evidence_routes.rs`; `native/tests/finite_descent_interface.rs::evidence_routes_partition_into_exact_and_scoped_classes`; `native/tests/finite_descent_interface.rs::certified_m2_values_route_to_exactly_one_class` -- UniqueOutput has no finite definition and is not implemented | [PROVEN — terminal disjointness] MECHANIZED ENC-1064 |
| 006:QM-006-C12 | Checked QM evidence requires a declared interface, finite descent, and policy receipts; none of these constructs authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] ENC-1063 |
| 006:QM-006-C13 | Empirical packets remain bounded-tolerance evidence; exact and scoped routes both have AuthorityEffect::None | SCOPE FENCE | `native/src/descent_evidence_routes.rs`; `native/tests/finite_descent_interface.rs::evidence_routes_partition_into_exact_and_scoped_classes` | [SCOPE FENCE / DEFINITION] |
| 006:QM-006-C14 | GTQ is not a seventh tower layer; it is a typed realization of the six Omega roles; each role instantiated, none added | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] |
| 006:QM-006-C15 | Per-role realization table (CODA-FOC-Q…CODA-A-Q); CODA-FDA-Q checks terminal-policy receipts, while every role retains AuthorityEffect::None | DEFINITION | n/a -- definitional | [DEFINITION] firewall ENC-1063 |
| 006:QM-006-C16 | Continuum-approximation (CODA-CS-Q) is CONDITIONAL on H1–H5; H4=($\dagger$) is expected to fail for most physical carriers; no general continuum reduction claimed | CONDITIONAL | none | [PROVEN, CONDITIONAL + H1–H5] continuum non-promotion MECHANIZED ENC-1078 |
| 006:QM-006-C17 | $\Phi_1(q)>0\not\Rightarrow\mathsf{LicensedLift}$ and $[\mathsf{Hol}_\gamma,\mathsf{Hol}_{\gamma'}]\ne0\not\Rightarrow\mathsf{CPTP}$; the lift is forceable only relative to an explicit registry (CONDITIONAL-SCHEMA) | FINITE COMPUTATION | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::noncommuting_holonomies_are_detected_exactly`; `native/tests/tower_walk_registry.rs::minimality_is_relative_to_the_rows_declared` | [PROVEN — lift trigger does not license] MECHANIZED ENC-1076 |
| 006:QM-006-C18 | $\mathsf{CPTPMonotone}(j)\not\Rightarrow j(X)=\tfrac12\lVert X\rVert_1$; trace geometry admitted only after axioms/CPTP/additivity declared | FINITE COMPUTATION | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization` | [PROVEN — object-type separation] MECHANIZED ENC-1077 |
| 006:QM-006-C19 | Survival-theorem target: $\mathsf{Imported}(\mathcal F_Q)\wedge\mathsf{VerifiedFiniteReplay}(P_Q)\Rightarrow\mathsf{SurvivesDescent}(\mathcal F_Q\mid P_Q)$; explicitly not $\mathsf{OriginDerived}$ | OPEN | none | [OPEN — next theorem target] |
| 006:QM-006-C20 | Prototype O021 emits a packet-relative survival replay preserving `origin_derived=false`, `full_survives_descent_claim=false`, `external_sealed_pi_sharp_supplied=false` | OPEN | none | [PROVEN — prototype, import-preserving] cf. PL-QM001-4 (external sealed $\Pi^\sharp$ open) |
| 006:QM-006-C21 | O022 registry audit: six declared weaker candidates fail/refuse, complex-Hilbert-CPTP resolves; $\mathsf{MinimalInterface}$ holds **relative to the declared registry only** | CONDITIONAL | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::the_declared_registry_has_exactly_one_resolver` | [PROVEN, CONDITIONAL — registry-relative; not universal, not origin] MECHANIZED ENC-1075 |
| 006:QM-006-C22 | Part IV: scalable physical QC requires a repair-capacity packet; threshold theorems satisfy (not eliminate) it under explicit hypotheses | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `native/tests/finite_descent_interface.rs::a_persistent_positive_gap_forces_the_residual_past_any_threshold`; `native/tests/finite_descent_interface.rs::a_nonpositive_gap_implies_nothing` -- source row untyped; its finite content is the conditional recurrence | [INTERPRETIVE — reframing of STANDARD threshold results] |
| 006:QM-006-C23 | §16 Architecture obstruction complex $C^0_A\to C^1_A\to C^2_A$, $d_{1,A}d_{0,A}=0$; $B^1_A,Q^1_A,L^\ast_A$ | DEFINITION | n/a -- definitional | [DEFINITION] |
| 006:QM-006-C24 | §17 Projection Obstruction Quotient Theorem: $[\omega_t^A]\ne0\in Q^1_A\Rightarrow$ not erased by admissible repair; nontrivial pairing $\Rightarrow$ computationally visible | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `native/tests/finite_descent_interface.rs::a_nonzero_class_stays_visible_to_its_dual_pairing_under_repair` | [DEFINITION / QUOTIENT IDENTITY — true by construction of $Q^1_A$, not a substantive theorem; cf. QM_100 sign-off] MECHANIZED ENC-1065 |
| 006:QM-006-C25 | §18 Repair-capacity recurrence $\rho_{\mathsf{res}}(t+\Delta t)\ge\rho_{\mathsf{res}}(t)+\lambda_{\mathsf{proj}}-\mu_{\mathsf{repair}}-\epsilon_{\mathsf{mix}}$ | DEFINITION | `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `native/tests/finite_descent_interface.rs::a_persistent_positive_gap_forces_the_residual_past_any_threshold` | [DEFINITION / CONSTRAINT — packet obligation to justify, not derived] repair side ENC-1066 |
| 006:QM-006-C26 | §19 Conditional physical no-go: persistent gap + pairing $\Rightarrow$ scalable physical QC fails for the declared architecture/workload | OPEN | `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `native/tests/finite_descent_interface.rs::a_persistent_positive_gap_forces_the_residual_past_any_threshold` -- the arithmetic of the conditional is exact; the physical premise stays open | [PROVEN, CONDITIONAL] antecedent (gap + pairing floor) is the OPEN Tier-3 burden |
| 006:QM-006-C27 | Architecture-class no-go (every architecture in a broad class eventually outruns repair) | OPEN | none | [CONJECTURE — Tier 3, stated never assumed] |
| 006:QM-006-C28 | Below-threshold surface-code experiments constrain but do not settle asymptotic human-significant scaling | SCOPE FENCE | n/a -- a fence, not an empirical claim | [STANDARD + Google Quantum AI 2025] [SCOPE FENCE] |
| 006:QM-006-C29 | §24 non-claims: does not refute QM, threshold theorems, assert an unconditional no-go, grant GTQ authority by declaration, derive quantum origin, or equate representation abundance with descent survival | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] ENC-1063 |
| 006:QM-006-C30 | Tier-4 comparative census: QM is one of only a few known surviving interfaces | OPEN | none | [OPEN — research target until a multi-interface survival ledger is declared and replayed] |
| 006:QM-030 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |

### SRC-007 -- Quantum realization spine -- redirect stub

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/007_quantum_realization_spine`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 007:QM-007-C1 | GTLA is a descent-authority theory, not an origin theory; GTQ realizes the six roles for an imported QM interface, mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / INTERPRETIVE — core doctrine] |
| 007:QM-007-C2 | Hilbert / Born / CPTP / trace-distance are imported, never derived by GTLA | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — imported-not-derived] ENC-1063 |
| 007:QM-007-C3 | Empirical quantum experiments land in $\mathbb T_{\mathsf{scoped\_neg},Q}$, not $\mathbb T_{\mathsf{auth},Q}$; engineering pipeline out of scope (PO-Q-Engineering R7) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 007:QM-007-C4 | Tower-walk dependency (QM_006) is a CONDITIONAL-SCHEMA, not an unconditional derivation of physical QM | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / PROVEN, CONDITIONAL — schema] |
| 007:QM-007-C5 | Authority firewall: $\Phi_1(q)>0\not\Rightarrow\mathsf{LicensedLift}$; $[\mathsf{Hol}_\gamma,\mathsf{Hol}_{\gamma'}]\ne0\not\Rightarrow\mathsf{CPTP}$; $\mathsf{StructureDerived}(\mathcal F,c)\not\Rightarrow\mathsf{IsAuth}(t)$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / PROVEN — authority firewall] MECHANIZED ENC-1063/1076 |
| 007:QM-007-C6 | Forced lift is registry-relative under declared antecedents ($\mathsf{Open}_{\mathrm{comm}}\wedge\Lambda_Q\in\mathsf{LiftProtocol}\wedge\mathsf{ValidTransport}\wedge\mathsf{Resolve}\wedge\mathsf{MinimalInterface}\Rightarrow\mathsf{ForcedLift}_{R_{O022}}$); not universal presentation uniqueness | CONDITIONAL | none | [PROVEN, CONDITIONAL — registry-relative; not universal] MECHANIZED ENC-1075/1076 |
| 007:QM-007-C7 | The six §2 subsections are a typed realization of the six existing Omega roles ($\Omega_\bullet^Q$); none added, none mints authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] |
| 007:QM-007-C8 | CODA-A-Q quantum cosmos object $\mathcal A:\mathcal C_{\mathrm{cosmos}}^{op}\to\mathbf{Alg}_*$; Tannakian/DHR organizers CONDITIONAL on H2,H3, non-authority-bearing | DEFINITION | n/a -- definitional | [DEFINITION; sub-claim PROVEN, CONDITIONAL + H2,H3] |
| 007:QM-007-C9 | CODA-CS-Q pro-system of finite-dim shadows $\{K_\lambda\}$ with replayable refinement maps | DEFINITION | n/a -- definitional | [DEFINITION] |
| 007:QM-007-C10 | Continuum-approximation (CODA-CS-Q): under H1–H5 (H4=$\dagger$), continuum approximation + $\mathrm{III}_\Omega=0$; H4 expected to fail for most physical carriers; narrow carrier class | CONDITIONAL | none | [PROVEN, CONDITIONAL + H1–H5] continuum non-promotion MECHANIZED ENC-1078 |
| 007:QM-007-C11 | CODA-OR-Q ten representation indices; comparison via transfer functors with loss-ledger entries | DEFINITION | n/a -- definitional | [DEFINITION] |
| 007:QM-007-C12 | CODA-MUR-Q: $\chi$-certificate is a sheaf on the $(E,\rho)$ simplicial set; pentagon identity = sheaf-gluing; certificates preserve $\langle E,\rho\rangle=\operatorname{Tr}(E\rho)$ | DEFINITION | n/a -- definitional | [DEFINITION] |
| 007:QM-007-C13 | KCS transport pentagon (O025a): $\chi_Q^{KCS}:F_{AP}F_{SA}F_{CS}F_{KC}\Rightarrow F_{KP}$ — declared Kraus/Choi/Stinespring presentations of one imported channel agree on the pairing; not a Born/CPTP/dynamics/uniqueness derivation | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `native/tests/finite_descent_interface.rs::kraus_choi_and_stinespring_presentations_agree_on_outputs_and_pairings` -- pairing agreement on three declared channels; the Lean transport-pentagon obligation is not discharged | [PROVEN — representation coherence on an Imported channel; proved-prose + executable fixture; Lean open] |
| 007:QM-007-C14 | Missing convention / factorization / pairing / coherence / loss-ledger evidence ⇒ typed quantum transport refusal; hidden truncation/discard ⇒ `DiagonalTransportRefusal` | REFUSAL | `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `native/tests/finite_descent_interface.rs::the_transpose_map_is_positive_and_trace_preserving_but_not_completely_positive` | [DEFINITION / OPERATIONAL RULE — typed refusal] |
| 007:QM-007-C15 | CODA-FDA-Q checks exact/scoped terminal-evidence routes; historical class disjointness is preserved, and every route has AuthorityEffect::None | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE — historical class disjointness] MECHANIZED ENC-1064 |
| 007:QM-007-C16 | CODA-FOC-Q finite complex $C_Q^0\to C_Q^1\to C_Q^2$ with locality-typed $C_Q^2$ generators; $\Phi_Q,\Gamma_Q$ carrier-relative norms | DEFINITION | n/a -- definitional | [DEFINITION] |
| 007:QM-007-C17 | Contextuality embedding $\iota:\check H^1\to Q_Q^1$ is one-way only; Čech invariant misses probabilistic contextuality (PO-D17) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — declared loss, not an equivalence] |
| 007:QM-007-C18 | Norm-selection firewall: three conditional geometry branches (scalar $\ell^1$ / rotational $\ell^1(E;\ell^2)$ / quantum trace) each require explicit declarations; $\mathsf{CPTPMonotone}(j)\not\Rightarrow j(X)=\tfrac12\lVert X\rVert_1$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / PROVEN — object-type separation] MECHANIZED ENC-1077 |
| 007:QM-007-C19 | Finite Quantum Packet Theorem (Thm 18): finite-dim CODA-FOC-Q with $d_Q^1 d_Q^0=0$, computable $\Phi_Q$ (LP in $\ell^1$-polyhedral cases), computable $\Gamma_Q$, decidable trichotomy, constructive witnesses, Born violations at $C_Q^2$; classifier mints no authority | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::classification_agrees_with_the_functional_trichotomy_on_mixed_residuals`; `native/tests/finite_m2_packet.rs::a_closed_residual_outside_the_gauge_image_carries_a_separator` | [PROVEN — finite/constructive, $M_2$-carrier-local] MECHANIZED ENC-1064/1068/1071; full proof QM_005 PO-D19a–e |
| 007:QM-007-C20 | $M_2$ qubit packet schema: $\mathcal H=\mathbb C^2$, explicit $C_Q^0/C_Q^1/C_Q^2$, $d_Q^1(\delta p,\delta E,\delta\rho)=\delta p-\operatorname{Tr}(E\,\delta\rho)-\operatorname{Tr}(\delta E\,\rho)$ | DEFINITION | n/a -- definitional | [DEFINITION / WORKED EXAMPLE — $M_2$ carrier-local] |
| 007:QM-007-C21 | $d_Q^1 d_Q^0=0$ for the $M_2$ packet (Born/trace invariance under exact unitary/gauge repair) | FINITE COMPUTATION | `native/src/m2_quantum_packet.rs`; `native/tests/finite_m2_packet.rs::the_worked_example_is_accepted_and_d1_d0_vanishes` | [PROVEN — packet-specific matrix identity] MECHANIZED ENC-1073 (Born Defect Cancellation); full proof QM_005 PO-D19b |
| 007:QM-007-C22 | Result O020 Tower-Walk Validator separates obstruction, lift pressure, registry-relative interface checks, and non-authoritative terminal routing; it refuses unlicensed continuum promotion | DEFINITION | n/a -- definitional | [DEFINITION / PROVEN — replayable prototype] |
| 007:QM-007-C23 | Result O021 survival-theorem target: $\mathsf{Imported}(\mathcal F_Q)\wedge\mathsf{VerifiedFiniteReplay}(P_Q)\Rightarrow\mathsf{SurvivesDescent}(\mathcal F_Q\mid P_Q)$; explicitly **not** $\mathsf{OriginDerived}$; prototype preserves `origin_derived=false`, `full_survives_descent_claim=false`, `external_sealed_pi_sharp_supplied=false` | OPEN | none | [OPEN — next theorem target; import-preserving prototype] |
| 007:QM-007-C24 | Comparative claim "QM is one of only a few known surviving interfaces" requires a declared multi-interface survival ledger; full theorem requires sealed CODA-FDA $\Pi^\sharp$ replay | OPEN | none | [OPEN — research target] |
| 007:QM-007-C25 | Result O022 registry audit: six declared weaker candidates fail/refuse, `complex_hilbert_cptp_packet` resolves; $\mathsf{MinimalInterface}(\mathcal F_Q,w)$ holds **relative to the declared seven-row registry only**; not universal uniqueness, not origin, does not exclude undeclared interfaces | CONDITIONAL | none | [PROVEN, CONDITIONAL — registry-relative] MECHANIZED ENC-1075 |
| 007:QM-007-C26 | Result O022a: $\Phi_1\ne R_\Lambda$ as a literal identification; finite-repair specialization gives $\Phi_1([x])=\lVert[x]\rVert_{\mathsf{BanachShadow}}$; unrestricted CODA-A bridge refused until a realization functor + category-level map are declared | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::the_certified_value_is_the_infimum_over_the_image`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs::equal_quotient_norms_do_not_determine_the_cofiber_object` | [PROVEN — object-type separation; finite-repair specialization] cf. ENC-1077 |

### SRC-008 -- Finite descent to GTFOC projection

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/008_finite_descent_to_gtfoc_projection`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 008:QM-008-C1 | This document is a census, not a result; it maps current descent depths only (header; §1; "what this does not claim" box) | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE]` . operator ruling 2026-06-13; self-describing |
| 008:QM-008-C2 | The document mints **no** authority; only a sealed CODA-FDA-Q `Pi_sharp` does (header; §1 ¶"Full descent"; §6 shared firewall) | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE]` . panepistimion-math-prof Authority Firewall universal #1–#13; `993` ledger §17 |
| 008:QM-008-C3 | QM is a realization spine audited by the tower, not a tower layer (§6) | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE]` . series-standard firewall; inherited from `QM_081`/`QM_030` |
| 008:QM-008-C4 | CODA-FOC obstruction data — zero or nonzero — confers no authority by itself (§1) | SCOPE FENCE | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::the_descent_bar_is_a_total_disjoint_classification` -- the classifier returns only diagnostic classes; source row untyped | `[STANDARD + 993 ledger §17]` . cites `993_GTFOC` ledger §17 |
| 008:QM-008-C5 | Definition: a QM ingredient "descends to CODA-FOC" iff on a finitely-realized carrier it reduces to a finite cochain obstruction `(Q¹, (Φ₁,Γ₂,R_cl), GTFOC-20 trichotomy)` (§1, three-point list) | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::the_descent_bar_is_a_total_disjoint_classification` | `[DEFINITION]` . the bar; not a theorem. Refs GTFOC-1/2/15/20/L20A |
| 008:QM-008-C6 | Definition: "full descent" = a finite packet at every layer `GTLA→…→Ω∂`, terminalized at CODA-FDA (§1 "Full descent") | DEFINITION | n/a -- definitional | `[DEFINITION]` . definitional chain; firewall held at each step |
| 008:QM-008-C7 | The classifier core (`FiniteObstructionTrichotomy.lean`, `TerminalDisjointness.lean`, `ProjectionObstructionQuotient.lean`) is machine-checked (§1) | ASSERTED | none -- FiniteObstructionTrichotomy.lean, TerminalDisjointness.lean and ProjectionObstructionQuotient.lean are not in this repository; the Rust classifier (see QM-008-C5) is not a Lean check | `[PROVEN]` (imported, not native) . owned by `993`/OmegaCore; verified in QM_100 sign-off (ENC-1065 MECHANIZED). Census *cites* it |
| 008:QM-008-C8 | State carrier / Hilbert selection bottoms at Ω∂ (gauge selection), carrier *imported*, complex-vs-real-vs-quaternionic registry-relative (§2 row 1) | CONDITIONAL | `native/src/campaigns/operational_axiom_selection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::local_tomography_selects_the_complex_carrier_only_when_declared` | `[INTERPRETIVE]` + `[CONDITIONAL]` . depth record; substance owned by `QM_081`, `000a`, `TraceZeroDuality.lean` |
| 008:QM-008-C9 | Born normalization **Derived** (finite, Lean-hardened); Born *uniqueness* Imported/Conditional (Gleason); no-Born-without-pairing **Lean-checked** (§2 row 2) | FINITE COMPUTATION | `native/tests/born_normalization_lift.rs::direct_normalization_is_a_unit_sum_ray_invariant_and_idempotent`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::probability_is_effect_relative`; `native/src/campaigns/born_gleason.rs::born_gleason_accepts_matching_frame_dim3` -- normalization and the pairing firewall compute; Born uniqueness stays conditional on Gleason's imported hypotheses | `[INTERPRETIVE]` pointer to: normalization `[PROVEN]` (QM_081 ENC), uniqueness `[STANDARD + Gleason]`, pairing `[PROVEN]`/Lean . owned by `QM_081` (`PaperQF002.lean`, `L010_01_BornRedundancy.lean`, `PairingNonSelection.lean`); depths summarized here |
| 008:QM-008-C10 | Measurement pairing does **not** select Born; pairing non-selection **Lean-checked** (§2 row 3) | EXACT FINITE ALGEBRA | `native/src/obstruction_management_calculus.rs`; `native/tests/obstruction_management_firewall.rs::simplex_readouts_do_not_select_the_born_pairing` -- no PairingNonSelection Lean file exists in this repository | `[INTERPRETIVE]` pointer to `[PROVEN]` . `PairingNonSelection.lean` (LT-K); owned by `QM_101` |
| 008:QM-008-C11 | CPTP-monotone ⊬ trace-norm-select; dual-ball core Lean-checked; LT-L/LT-M Open (§2 row 4) | OPEN | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization` -- the finite non-selection computes; LT-L/LT-M stay open | `[INTERPRETIVE]` + `[OPEN]` (LT-L/LT-M) . owned by `QM_081`; LT-L/LT-M are open Lean targets (§5.B) |
| 008:QM-008-C12 | Bell/CHSH = exact CODA-FOC obstruction (**Derived**); KS refused-pending-packet; Gleason imported (§2 row 6) | OPEN | `omega_engine/crates_rs/omega_quantum_physics/src/finite_chsh_correlations.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::every_joint_assignment_has_chsh_value_two_or_minus_two`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::the_pr_box_reaches_four_and_has_no_joint_table` -- the CHSH obstruction computes exactly; the Kochen-Specker packet and the Gleason import stay open | Bell `[PROVEN]` (Derived, owned by `QM_081` 006–009; LT-C Rust-tested, Lean Open); KS `[OPEN]`; Gleason `[STANDARD + Gleason]` . depth record; KS finite packet (P-KS) is `[OPEN]` (§5.C) |
| 008:QM-008-C13 | Finite graded path-sum Derived/Lean-core-checked; ungraded **overcounts 3:1**; `exp(tH)`/continuum generator **OracleNeeded** → Track 2 (§2 row 7) | OPEN | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_ungraded_decomposition_counts_a_two_step_path_three_times`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_ungraded_split_sum_weights_each_path_by_its_split_points` -- the graded path-sum and the 3:1 overcount compute; in general the ungraded split sum is sum (\ | graded core `[PROVEN]` (Lean-core, `lsum_mul_right`/`LT-P` done), full `[OPEN]` (LT-N/LT-O); continuum `[OPEN]` → §4 . owned by `QM_110`/`QM_010`; overcount 3:1 is a `QM_110` FWTE result |
| 008:QM-008-C14 | Today only **complex Hilbert QM** reaches the CODA-FDA gate (and only to local replay; sealed replay open); every rival stalls at a named finite layer with a named finite witness; **none is refuted** (§3 table + reading ¶) | OPEN | `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `native/src/campaigns/operational_axiom_selection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::the_rebit_stall_is_a_pair_of_states_no_product_effect_separates`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::no_real_or_quaternionic_carrier_holds_the_product_dimension_of_two_qubits`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::local_tomography_selects_the_complex_carrier_only_when_declared` -- the named stall witnesses compute; which formalism reaches the authority gate is not a finite statement | `[INTERPRETIVE]` (depth record) + `[OPEN]` (sealed replay `O021`) . per-row witnesses owned by `QM_005`/`QM_081`/`QM_010`-adjacent; sealed `Pi_sharp` replay is `[OPEN]` (§5.C) |
| 008:QM-008-C15 | **Uniqueness / "complex-Hilbert is the unique full-descent survivor, no other way"** (§1 box; §3 reading; §5.E) | OPEN | none | `[OPEN]` (conjecture, deferred) . the central deferred conjecture; explicitly NOT asserted (operator ruling 2026-06-13). Stronger ≠ more sweeping |
| 008:QM-008-C16 | Each rival (real/quaternionic/GPT/Spekkens/threshold) stall is a **descent-depth statement, not an impossibility / refutation** (§3; "does not claim" box) | SCOPE FENCE | `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `native/src/campaigns/operational_axiom_selection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::the_rebit_stall_is_a_pair_of_states_no_product_effect_separates`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::no_real_or_quaternionic_carrier_holds_the_product_dimension_of_two_qubits`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs::local_tomography_selects_the_complex_carrier_only_when_declared` | `[SCOPE FENCE]` . firewall-bound; "what would move it" column lists declared-package routes, not refutations |
| 008:QM-008-C17 | The finite/continuum cut = the CODA-CS (Ω_κ) → layer-Q boundary; Q quarantines (a) continuum-math + (b) ontology surplus; Q mints no authority (§4, §4a, §4b) | SCOPE FENCE | `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_qm_finite_shadow_membrane_admission.rs::membrane_qheld_with_complete_debt_records_no_authority_mint`; `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_qm_finite_shadow_membrane_admission.rs::membrane_cannot_self_declare_terminal_within_scope` | `[INTERPRETIVE]` + `[SCOPE FENCE]` . owned by `9999_Q` v1.0.1, `QM_090`; firewall universal #4 |
| 008:QM-008-C18 | Membrane contract: a continuum monster earns finite authority **only** by supplying all four CODA-CS ingredients (cofinal shadows, certified refinement, declared topology, convergence certificate) then descending to a CODA-FDA terminal (§4a) | DEFINITION | `omega_engine/crates_rs/omega_wdp/src/coda/q/continuum.rs`; `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_qm_finite_shadow_membrane_admission.rs::membrane_refuses_continuum_without_finite_shadow`; `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_qm_finite_shadow_membrane_admission.rs::membrane_oracle_needed_without_convergence_certificate_route`; `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_qm_finite_shadow_membrane_admission.rs::membrane_full_debt_conditional_support_not_self_terminal` -- omega_q checks that the four ingredients are declared, not that the refinement or convergence certificate holds | `[DEFINITION]` (intake contract) . the operational rule, not a theorem |
| 008:QM-008-C19 | CODA-CS→Q membrane is Lean-checked: `LT-S` (`ContinuumNonPromotion.lean`: shadows ⊬ continuum kernel without convergence certificate) + P-Continuum paper (`QM_090`) (§4b) | ASSERTED | none -- ContinuumNonPromotion.lean is not in this repository; the membrane intake is computed in omega_q (see QM-008-C18), which is not a Lean check | `[PROVEN]` (imported Lean target) . owned by `QM_090` + `QM/ContinuumNonPromotion.lean` (LeanChecked, per §4 table); census cites it |
| 008:QM-008-C20 | A Hilbert vector is **not thereby identical** with the system it represents; "being" = repeatable descent + terminalization under a declared mode; local operational shadows may be green while the ontological target stays red (§4b) | UNTYPED | none | `[INTERPRETIVE]` . owned by `9999_Q` §8 (`PrimitiveDescent`/`ModeBeing`/`FiniteDescentPermission`); ontology, math does not force it |
| 008:QM-008-C21 | Standard fence ("Level Q boundary" block) routes ontology/interpretation surplus to Q; no QM paper may cite Q as proving/disproving any interpretation (§4b) | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE]` . the canonical paragraph; red-line discipline |
| 008:QM-008-C22 | Finite Lean targets advanced with formal completions for LT-A (RotationGroups.lean), LT-U1 (RotationGroups.lean, H011Circle.lean), and LT-NS (NoSignalling.lean); remaining targets LT-C/I/N/O/L/M/J/K/Q tracked as open obligations (§5.B) | PARTIAL | `lean4/quantum_mechanics/RotationGroups.lean`; `lean4/quantum_mechanics/H011Circle.lean`; `lean4/quantum_mechanics/NoSignalling.lean`; `omega_engine/crates_rs/omega_wdp/src/joint_support_recovery.rs::verify_no_signalling` -- verified Lean 4 compilation with 0 custom axioms [propext, Quot.sound] under leanprover/lean4:v4.34.0, plus exact rational tests in omega_wdp | `[PARTIAL]` (formal completions for LT-A, LT-U1, LT-NS verified; remaining targets open) . verified by Lean 4 compiler and omega_wdp tests |
| 008:QM-008-C23 | Missing finite prototypes: P-KS, purification contract harness, sealed CODA-FDA-Q `Pi_sharp` replay (`O021`), multi-interface census (`O026`) (§5.C) | OPEN | none | `[OPEN]` . enumerated gaps |
| 008:QM-008-C24 | Sweep cross-check (omega_sweeper 01–15): structural skeleton clean (P0/P4); the survivor/killed census is **NOT computed** (offline run, obstruction passes skipped) — empty reports are an artifact, not a clean bill of health (§5.F) | UNTYPED | none | `[INTERPRETIVE]` (honest non-result) . exemplary honesty; the empty `obstruction_report.yaml` is explicitly disclaimed |
| 008:QM-008-C25 | Track-C physical-QC no-go cluster (paper `03_` Thm 2–6 etc.) is firewall-bound (conditional on architecture, never "QC impossible") and owned by the Track-C plan, not this finite plan (§5.F) | SCOPE FENCE | `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `native/tests/finite_descent_interface.rs::a_nonpositive_gap_implies_nothing`; `native/tests/finite_descent_interface.rs::a_persistent_positive_gap_forces_the_residual_past_any_threshold` | `[SCOPE FENCE]` . cluster carried by `QM_100`/`qm_100_projection_obstruction_technical_appendix`/`QM_101` (former `26_` archived; `QM_021` absorbed into `QM_100`) |
| 008:QM-008-C26 | Two-track hand-off: Track 1 (finish finite descent) + Track 2 (QM→Q via CODA-CS); both under the shared firewall (§6) | UNTYPED | none | `[INTERPRETIVE]` (roadmap) . guardrails restated; no authority minted |

### SRC-010 -- Hilbert space cochains / QM cohomology

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/010_hilbert_space_cochains_qm_cohomology`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 010:QM-010-C1 | `CODAQMBridge` four-side adapter definition | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::the_four_worked_cases_classify_with_replayable_certificates` -- the cochain and evidence sides compute; the CODA and imported quantum sides enter only through the residual | DEFINITION . draft locked |
| 010:QM-010-C2 | $\operatorname{im}(d_0)\subseteq\ker(d_1)$ under complex law | FINITE COMPUTATION | `omega_engine/crates_rs/omega_functional/src/gamma2.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::a_declaration_violating_the_complex_law_is_refused_and_exact_residuals_are_closed` -- Lean target QM032.im_d0_subset_ker_d1 not mechanized | PROVEN, CONDITIONAL . prose proof present; Lean OPEN |
| 010:QM-010-C3 | Exact / ClosedNonexact / ActiveClosure / IllFormed admission | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::the_four_worked_cases_classify_with_replayable_certificates`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::tampered_certificates_are_rejected`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::the_algebraic_admission_agrees_with_the_certified_trichotomy` | DEFINITION / OPERATIONAL RULE . draft locked |
| 010:QM-010-C4 | $d_1=0\Rightarrow H^1\cong C^1/\operatorname{im}(d_0)$ | CONDITIONAL | `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::without_two_cells_h1_is_the_quotient_and_with_them_it_is_smaller` | PROVEN, CONDITIONAL . prose; aligns FOC003 |
| 010:QM-010-C5 | Classical+quantum realizations on shared skeleton ⇒ non-selection | CONDITIONAL | `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::classical_and_quantum_realizations_share_every_diagnostic_class` | PROVEN, CONDITIONAL . prose sketch; classical models via WD-7 concession |
| 010:QM-010-C6 | QM_120 $s\notin\operatorname{im}(d_0)$ is quotient obstruction; $H^1$ needs $d_1(s)=0$ | CONDITIONAL | `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs::a_quotient_obstruction_is_an_h1_class_only_when_closed` -- checked over Q; the QM_120 parity target is a mod-2 cochain | PROVEN, CONDITIONAL . prose |
| 010:QM-010-C7 | Architecture is imported interpretive interface | UNTYPED | none | INTERPRETIVE . draft locked |
| 010:QM-010-C8 | Nonclaims + AuthorityEffect::None | SCOPE FENCE | n/a -- a fence, not an empirical claim | SCOPE FENCE . draft locked |

### SRC-011 -- State-effect pairing audit

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/011_state_effect_pairing_audit`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 011:QM-011-C1 | The local→global gluing layer (finite local packets + certified transport + terminal agreement + coherent cone/projection replay → lawful global terminal) rests on GTOR-21 (Coherent Limit Authority Gluing, sufficiency) and GTTC-7 (Cofinal Shadow Introduction); these **read** a declared terminalizer and do **not** manufacture authority; GTOR-21 is proved-prose, not mechanized | SCOPE FENCE | n/a -- a fence, not an empirical claim | [STANDARD / SCOPE FENCE — imported foundations; firewall ENC-1063] |
| 011:QM-011-C2 | O024 target: "terminal-compatible pairings are constrained by positivity, normalization, transport, gluing" — this **constraint statement is definitional** (compatibility *is* passing the seven checks). The genuinely proven content is the non-selection firewall (C13); each row's verdict is a registry-relative finite replay | DEFINITION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::a_wrongly_declared_dual_transport_fails_only_the_transport_check`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::malformed_packets_are_refused` | [DEFINITION / OPERATIONAL RULE — the constraint = the audit contract]; the per-row replays are [PROVEN, CONDITIONAL — registry-relative; conditional on scoped $\Pi_\sharp$]; the non-selection theorem is [PROVEN] (C13, ENC-1070) |
| 011:QM-011-C3 | O024 does **not** derive the Born rule or select complex Hilbert QM | SCOPE FENCE | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_classical_packet`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_born_packet` | [SCOPE FENCE — Born / complex Hilbert are IMPORTED, never derived/selected] |
| 011:QM-011-C4 | Packet schema: each row declares $(S, E, \langle\cdot,\cdot\rangle, T, \Pi_\sharp)$ and is checked for (1) normalization, (2) positivity, (3) no-signalling / marginal consistency where composition is declared, (4) transport coherence, (5) local-to-global terminal agreement, (6) quotient non-promotion, (7) finite replay | DEFINITION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions` -- quotient non-promotion and finite replay are not separate computations; Pi_sharp is not modelled | [DEFINITION — packet schema + seven per-row checks] |
| 011:QM-011-C5 | `classical_simplex_dot_pairing` → `passes_classical_packet`: exact-rational classical gluing witness; passing is **not** quantum selection | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions` | [PROVEN, CONDITIONAL — registry row; exact-rational classical packet] |
| 011:QM-011-C6 | `square_bit_effect_pairing` → `conditional_gpt_pairing_composite_undeclared`: single-system affine pairing replays; no composite tensor / marginal rule declared | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions` | [PROVEN, CONDITIONAL — single-system replay only; composite undeclared] |
| 011:QM-011-C7 | `spekkens_epistemic_pairing` → `passes_scoped_spekkens_classical_packet`: elementary overlap pairing + one two-system table replay; **not** a full composition theorem | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions` -- one declared two-system table, not a composition theorem | [PROVEN, CONDITIONAL — scoped; not a composition theorem] |
| 011:QM-011-C8 | `real_hilbert_trace_pairing` → `conditional_imported_rebit_pairing_local_tomography_issue`: imported real trace pairing replays locally; composite marginal tier undeclared; local tomography fails exactly ($9 \neq 10$) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions` | [PROVEN, CONDITIONAL — imported, local replay; tomography boundary explicit] |
| 011:QM-011-C9 | `complex_hilbert_born_pairing` → `conditional_imported_complex_born_pairing_local_replay`: imported Born trace pairing + normalized POVMs + Hadamard transport replay locally; external sealed CODA-FDA $\Pi_\sharp$ remains open | OPEN | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_born_packet` -- the local replay passes; no sealed terminal exists in the crate | [PROVEN, CONDITIONAL — IMPORTED Born pairing, local replay; sealed $\Pi_\sharp$ OPEN] |
| 011:QM-011-C10 | `quaternionic_guarded_pairing` → `refused_quaternionic_pairing_until_composition_contract`: single-system $D_1=6$ replays; no canonical composite silently imported | SCOPE FENCE | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::quaternionic_positivity_is_decided_through_the_complex_representation` | [SCOPE FENCE / REFUSED — refusal pending composition contract, not a refutation] |
| 011:QM-011-C11 | `nonlinear_ad_hoc_pairing` → `fails_pairing_audit_transport_and_normalization`: deliberate nonlinear control fails normalization, positivity, transport, and coherent gluing | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions` | [PROVEN, CONDITIONAL — single declared negative control; not "all nonlinear pairings fail"] |
| 011:QM-011-C12 | Result boundary: O024 establishes a registry-relative selector audit (declared pairing → finite normalization/positivity → transport replay → local/global agreement where admitted → typed terminal status), and explicitly does **not** establish any of the 7 listed stronger claims (unique Born selection, GTLA-derives-Born, complex-Hilbert selection over every carrier, sealed-CODA-FDA from local M2, GTOR-21/GTTC-7 mechanization, all-nonlinear-fail, quaternionic-refutation) | SCOPE FENCE | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_carriers_have_their_declared_single_system_dimensions`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_classical_packet`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_born_packet` | [SCOPE FENCE — registry-relative audit; 7 explicit non-results] |
| 011:QM-011-C13 | **Non-selection firewall (LT-K + LT-Q):** the declared finite compatibility skeleton admits ≥2 distinct pairings (does not single out Born), and probability is effect-relative (no state-only probability map) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_classical_packet`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_born_packet`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::probability_is_effect_relative` -- the Lean module QM.PairingNonSelection is not in this repository | [PROVEN — Lean-mechanized] MECHANIZED ENC-1070 (`compatible_not_unique`, `born_not_selected` axiom-free; `probability_is_pairing_relative`, `no_probability_without_pairing` with `propext`, `Quot.sound`) |
| 011:QM-011-C14 | Worked example: $(1,1)$ and $(2,0)$ are both `Compatible₂` ($w_0+w_1=2$) yet distinct, so the skeleton does not select uniform $(1,1)$; and $\langle 1,1\rangle=1\neq2=\langle 2,1\rangle$ shows effect-relativity | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::probability_is_effect_relative` -- source row untyped | [WORKED EXAMPLE — hand-checkable instances of ENC-1070's `compatible_not_unique` / `no_probability_without_pairing`] |
| 011:QM-011-C15 | O025 non-smuggling: O024 prepares but does not smuggle the trace-norm/CPTP audit — trace norm not selected by CPTP monotonicity alone; CPTP not from noncommutativity alone; trace distance needs declared quantum-interface + distinguishability; interface-import ≠ representation structure. These are entry conditions O024 carries forward, not O024 results | SCOPE FENCE | `native/src/tower_walk_validator.rs`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization` | [OPEN / SCOPE FENCE — obligations carried to O025, not established here] |

### SRC-012 -- Density matrices as diagonal residual weights

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/012_density_matrices_as_diagonal_residual_weights`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 012:QM-012-C1 | Carrier = finite residual sector weights $w$, $W>0$; $p_\gamma=w_\gamma/W$ | DEFINITION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/diagonal_residual_density.rs::the_worked_example_gives_a_mixed_and_a_pure_diagonal_density` | [DEFINITION] |
| 012:QM-012-C2 | Descent: sector populations → weights | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] |
| 012:QM-012-C3 | Diagonal density $\rho_{\gamma\gamma'}=[\gamma=\gamma']p_\gamma$ | DEFINITION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/diagonal_residual_density.rs::the_worked_example_gives_a_mixed_and_a_pure_diagonal_density` | [DEFINITION] |
| 012:QM-012-C4 | ZeroRel: same diagonal density iff same normalized $p$ (scalar-ray) | DEFINITION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/diagonal_residual_density.rs::scalar_multiples_give_one_density_and_other_distributions_do_not` | [DEFINITION] |
| 012:QM-012-C5 | **Theorem:** $\rho$ PSD + trace-1 (valid state); purity $\operatorname{tr}(\rho^2)=\sum p_\gamma^2\in(0,1]$, $=1$ iff pure | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/diagonal_residual_density.rs::every_small_ledger_is_a_state_whose_purity_is_one_exactly_on_one_sector`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density` -- all 81 ledgers with masses 0..3 on up to three sectors; the universal statement stays prose-proved; the Lean QM.DiagonalDensity is not in this repository | [PROVEN, MECHANIZED] — ENC-1126 (MECHANIZED); [index:index:DiagonalDensity.lean](publication_sources.md#historical-lean-index) |
| 012:QM-012-C6 | Worked example $w=(3,1)$: $\rho=\operatorname{diag}(3/4,1/4)$, purity $5/8$ (mixed); $(4,0)$→purity 1 (pure) | EXACT FINITE ALGEBRA | `native/tests/diagonal_residual_density.rs::the_worked_example_gives_a_mixed_and_a_pure_diagonal_density` -- source row untyped | [WORKED EXAMPLE] |
| 012:QM-012-C7 | Mixedness $=1-\sum p_\gamma^2$ | DEFINITION | `native/tests/diagonal_residual_density.rs::the_worked_example_gives_a_mixed_and_a_pure_diagonal_density` | [DEFINITION] |
| 012:QM-012-C8 | **Coherence (off-diagonal) is the non-forced lift** — not a function of $w$ (cf. pub-010 redundant lift) | SCOPE FENCE | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::sector_weights_do_not_determine_phase`; `native/tests/residual_density_boundary.rs::coherence_is_admitted_only_under_a_complete_license` | [SCOPE FENCE] |
| 012:QM-012-C9 | Diagonal density is basis/sector-relative | EXACT FINITE ALGEBRA | `native/tests/diagonal_residual_density.rs::the_diagonal_is_relative_to_the_declared_sector_basis` -- source row untyped; one rational rotation changes the populations and the diagonal purity, not tr(rho^2) | [INTERPRETIVE] |
| 012:QM-012-C10 | NOT a density-formalism-as-ontology derivation; coherence not forced; no CPTP dynamics (rung 4) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 012:QM-012-C11 | Green/red firewall; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 012:QM-012-C12 | Comparison: probability vector = diagonal density; purity = $\sum p_i^2$; pub-009 / QM_002 | FINITE COMPUTATION | `native/tests/diagonal_residual_density.rs::every_small_ledger_is_a_state_whose_purity_is_one_exactly_on_one_sector` -- tr(rho^2) = sum p^2 on every ledger checked; the literature comparison is interpretive; source row untyped | [INTERPRETIVE] |

### SRC-020 -- Conditional Hilbert lifts of l1 sector weights and Born normalization redundancy

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/020_born_normalization_and_conditional_hilbert_lift`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 020:C1 | For a finite nonnegative weight vector with positive total W, direct normalization w_i/W is a unit-sum profile, invariant under positive rescaling; the probability interpretation is an added adapter. | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/born_normalization_lift.rs::direct_normalization_is_a_unit_sum_ray_invariant_and_idempotent` -- the paper's BornRedundancy.lean now lives in lean4/quantum_mechanics and built in a Mathlib-free staging project on v4.33.1; that build is not a receipted replay | [PROVEN] |
| 020:C2 | Theorem 2 (strict $\ell^p$ subadditivity, disjoint supports, $p>1$) | FINITE COMPUTATION | `native/tests/born_normalization_lift.rs::the_crate_l1_quotient_mass_adds_over_disjoint_blocks`; `native/tests/born_normalization_lift.rs::l1_adds_on_disjoint_supports_and_l2_does_not`; `native/tests/born_normalization_lift.rs::the_coordinate_additivity_defect_vanishes_exactly_on_same_sign_pairs` -- the crate's l1 quotient mass adds over disjoint blocks; p = 1 and p = 2 on declared rational blocks; strict subadditivity for real p > 1 stays the imported Minkowski fact | [PROVEN] |
| 020:C3 | For the declared coordinatewise squared-modulus equivalence, a complex linear map preserves that equivalence exactly when every row has at most one nonzero entry. A unitary with this property is monomial. For normalized readouts, the general descent classification requires the zero output as a separate quotient point. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `native/tests/born_normalization_lift.rs::descent_compatible_maps_have_one_entry_per_row_and_unitary_ones_are_monomial`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::maps_with_one_entry_per_row_descend_to_an_explicit_simplex_map`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::mixing_maps_are_refused_with_a_separating_phase_equivalent_pair` -- the zero vector must be kept as a point of the quotient | [PROVEN] |
| 020:C4 | Given w_i >= 0 with positive total and a supplied lift with \|c_i\|^2 = w_i, normalized squared amplitudes reproduce w_i/sum_j w_j. Such a lift need not exist over the chosen rational coefficient field. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_born_square_returns_the_l1_law_for_every_declared_phase`; `native/tests/born_normalization_lift.rs::the_phase_averaged_readout_of_a_lift_is_the_weighted_l1_readout` | [PROVEN] |
| 020:C5 | On a supplied complex Hilbert carrier and sector basis, independent Haar phase averaging removes off-diagonal terms. The finite implementation averages over a declared nontrivial phase group; no physical ensemble or measurement rule is derived. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/phase_averaged_shadow.rs`; `native/tests/born_normalization_lift.rs::averaging_over_a_nontrivial_phase_group_is_dephasing_on_every_matrix`; `native/tests/born_normalization_lift.rs::the_phase_averaged_readout_of_a_lift_is_the_weighted_l1_readout` -- a declared finite phase group stands in for the Haar measure and gives the same dephasing; decided on matrix units for n <= 3 | [PROVEN, CONDITIONAL + chosen lift + independent Haar phases] |
| 020:C6 | Theorem 6 Part 1 ($\ell^1$ weights don't force Hilbert structure) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::every_registry_row_receives_its_declared_terminal`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_born_packet` -- the classical simplex passes the same finite checks; the cited Lean declaration was a True stub | [PROVEN / SCOPE FENCE] |
| 020:C7 | Born-form representation is imported under a complete applicable Gleason or effect-frame hypothesis package. Normalization of one weight vector does not establish those hypotheses; ordinary projective Gleason does not cover dimension two. | CONDITIONAL | `native/src/campaigns/born_gleason.rs::born_gleason_accepts_matching_frame_dim3`; `native/src/campaigns/born_gleason.rs::born_gleason_refuses_dim2`; `native/src/campaigns/born_gleason.rs::born_gleason_refuses_real_scalars` -- Gleason's theorem stays imported | [STANDARD + citation [1,2], CONDITIONAL on assumptions 1–7] |
| 020:C8 | Theorem 7 (lift is probability-redundant, dynamics-capable) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::the_canonical_pair_shares_diagonal_weights_and_differs_in_interference` -- equal weights, different phase-sensitive dynamics | [PROVEN — representation-capacity observation] |
| 020:C9 | Worked replay (w=(2,1,1); $\sqrt2<2$; shadow 2.3125) | EXACT FINITE ALGEBRA | `native/tests/born_normalization_lift.rs::direct_normalization_is_a_unit_sum_ray_invariant_and_idempotent`; `native/tests/born_normalization_lift.rs::l1_adds_on_disjoint_supports_and_l2_does_not`; `native/tests/born_normalization_lift.rs::the_phase_averaged_readout_of_a_lift_is_the_weighted_l1_readout` -- the Monte Carlo estimate 2.313 is replaced by the exact value 37/16 | [WORKED EXAMPLE] |
| 020:C10 | Branch-localization / many-worlds remarks | OPEN | none | [CONJECTURE — self-quarantined] |
| 020:GTOC-8 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 020:audit:QM-020-C2b | PaperQF002.PL010_1_Theorem2_strict_disjoint_power_subadditivity (natural p>=2 proxy only) | DECLARED | Lean source only, no replayed build: `PaperQF002.PL010_1_Theorem2_strict_disjoint_power_subadditivity (natural p>=2 proxy only)` (QM_122 PAPER_CLAIM_MAP; no lake config covers lean4/original_lean_20260809) | audit: imported |

### SRC-021 -- Selective measurement update as idempotent conditioning

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/021_measurement_update_as_idempotent_conditioning`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 021:QM-021-C1 | Carrier = finite outcome weights + a DECLARED outcome-sector indicator $S$ ($Z_S>0$) | DEFINITION | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::the_worked_example_collapses_repeats_and_reads_its_born_share` | [DEFINITION] |
| 021:QM-021-C2 | Descent: measured outcome distribution (diagonal in the measurement basis) → weights | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] |
| 021:QM-021-C3 | Selective update = condition on $S$ + renormalize | DEFINITION | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::conditioning_collapses_is_idempotent_repeatable_and_reads_the_sector_weight` | [DEFINITION] |
| 021:QM-021-C4 | ZeroRel: fixed points = in-sector normalized weights (the projection's image) | DEFINITION | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::conditioning_collapses_is_idempotent_repeatable_and_reads_the_sector_weight` | [DEFINITION] |
| 021:QM-021-C5 | **Theorem:** update is (i) support-collapsing, (ii) idempotent (a projection), (iii) repeatable ($p_S=1$ after), (iv) $p_S=$ sector L1 weight (Born) | FINITE COMPUTATION | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::conditioning_collapses_is_idempotent_repeatable_and_reads_the_sector_weight`; `native/tests/measurement_conditioning.rs::the_worked_example_collapses_repeats_and_reads_its_born_share` -- every ledger with masses 0..3 on three outcomes against every nonempty sector; the universal statement stays prose-proved | [PROVEN — prose] — secured ENC-1125 (PROVED-PROSE); Lean TARGETED (PL-QM037-1) |
| 021:QM-021-C6 | Worked example $w=(3,1)$, $S=\{1\}$: $p_S=1/4$, collapse to $(0,1)$, idempotent, recurrence $1$ | EXACT FINITE ALGEBRA | `native/tests/measurement_conditioning.rs::the_worked_example_collapses_repeats_and_reads_its_born_share` -- source row untyped | [WORKED EXAMPLE] |
| 021:QM-021-C7 | $\Phi_1$ = off-sector mass removed by the update | DEFINITION | `native/tests/measurement_conditioning.rs::the_worked_example_collapses_repeats_and_reads_its_born_share` | [DEFINITION] |
| 021:QM-021-C8 | Measurement = observer-declared sector partition (observer-relative) | EXACT FINITE ALGEBRA | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::refining_sectors_compose_and_different_partitions_give_different_updates` -- source row untyped; two declared partitions update the same weights differently | [INTERPRETIVE] |
| 021:QM-021-C9 | Incompatible (non-commuting) measurements out of scope | SCOPE FENCE | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::incompatible_projectors_do_not_commute_and_malformed_updates_are_refused` | [SCOPE FENCE] |
| 021:QM-021-C10 | NOT the measurement problem; NOT the projection postulate as ontology; no preferred-basis selection | SCOPE FENCE | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::the_luders_rule_keeps_coherence_inside_the_sector_that_weights_cannot_carry` | [SCOPE FENCE] |
| 021:QM-021-C11 | Green/red firewall; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 021:QM-021-C12 | Comparison: Lüders / von Neumann projective update = finite Bayesian conditioning | FINITE COMPUTATION | `native/src/campaigns/sector_conditioning.rs`; `native/tests/measurement_conditioning.rs::on_diagonal_densities_conditioning_is_the_luders_rule`; `native/tests/measurement_conditioning.rs::the_luders_rule_keeps_coherence_inside_the_sector_that_weights_cannot_carry` -- source row untyped; the agreement holds on diagonal densities, and within-sector coherence is outside conditioning | [INTERPRETIVE] |

### SRC-028 -- The U(1) selector -- dual-alias stub

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/028_the_u1_selector`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 028:DUAL-QM_028-C0 | This path is a dual-alias stub; all load-bearing claims live under `qm_062_the_u1_selector` | DEFINITION | n/a -- definitional | DEFINITION . dual-alias |

### SRC-030 -- Finite weighted transport calculus

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/030_finite_weighted_transport_calculus`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 030:QM-030-C1 | Lead result: a finite GTLA calculus (FWTE) "above" QM exists as a *representation-organizing* calculus, not a derivation of quantum ontology; the quantum formalisms are representation spines (functors out of the base), each with its own status | CONDITIONAL | none | [SYNTHESIS / CONDITIONAL with mechanized finite kernels; finite parts MECHANIZED via `semiring_transport_kernel` + cited kernels] |
| 030:QM-030-C2 | FWTE base object = the tuple $(\mathcal T, R, w, C^\bullet, a, \chi, O, \Pi^\sharp)$; "Equipment" names this tuple only, **not** formal double-categorical (proarrow) equipment (deferred, §C.2) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION + SCOPE FENCE — informal label, not a categorical-equipment claim] |
| 030:QM-030-C3 | T1 — Finite Weighted Transport Representation Theorem: on a **graded / time-sliced** $\mathcal T$ with commutative semiring $R$ + multiplicative $w$, $Z(b\mid a)=\sum_\gamma w(\gamma)$ is the canonical free $R$-linear path-sum, functorial across a fixed slice | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::sliced_path_sums_compose_across_every_slice_in_five_semirings` | [PROVEN, CONDITIONAL-DERIVED + H1] — H1: graded category + commutative semiring + multiplicative weight + finite fibers; finite path-sum MECHANIZED (`semiring_transport_kernel` `lsum_mul_right`, Rust transfer-matrix test) |
| 030:QM-030-C4 | T1 caution: on the **ungraded** free category the fiber decomposition is non-injective — the $a\to b\to c$ tree over-counts $3{:}1$; a **gradedness** defect, distinct from + invisible to $\Phi_1,\Gamma_2$ ($H^1=0$ there) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_ungraded_decomposition_counts_a_two_step_path_three_times`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_ungraded_split_sum_weights_each_path_by_its_split_points`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_overcount_is_invisible_to_the_obstruction_layer` -- a -> b -> c has three split points (45 against 15), with h1 = 0 and Phi1 = Gamma2 = 0; in general the ungraded split sum is sum (\ | [PROVEN — exact finite computation; MECHANIZED (Rust $3{:}1$ over-count witness)] |
| 030:QM-030-C5 | T1 status split: finite path-sum = CONDITIONAL-DERIVED; QM-matching normalization $Z_\lambda$ = IMPORTED; continuum limit = CONDITIONAL ($\mathsf{OracleNeeded(Convergence)}$). **Path integral is NOT claimed forced** — only relative to declared $(\mathcal T,R,w,\sum)$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — not forced; declarations required] |
| 030:QM-030-C6 | T2 (finite shadow) — for $R$ a commutative **ring** and free module $M=R^X$, each generator acts as transfer operator $T_e\in\operatorname{End}_R(M)$ and $Z(b\mid a)=(\prod_e T_e)_{ba}$ is the matrix entry (finite product of finite matrices) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_transfer_identity_needs_no_subtraction_but_a_generator_does` -- the transfer identity needs no ring; a generator does | [PROVEN, CONDITIONAL-DERIVED + H2] — H2: $R$ a ring (subtraction for generators); finite transfer-matrix identity = internal Fubini; MECHANIZED (`semiring_transport_kernel`) |
| 030:QM-030-C7 | T2 (flow) — the $1$-parameter family $T(t)=\exp(tH)$ and generator $H=\log T$ (the Hamiltonian) are **continuum** objects (real $t$, convergent $\exp$ series, $\log$ branch), **none supplied by ring-only hypotheses** | REFUSAL | n/a -- a typed refusal | [CONDITIONAL — $\mathsf{OracleNeeded(Convergence)}$; gated by CODA-CS §4.2.3; **REFUSED** as finite] |
| 030:QM-030-C8 | The dual-basis functional $\langle b\mid = e_b^\ast\in M^\ast$ used in T2 **carries no metric**; it is **not** the inner product $\langle\cdot,\cdot\rangle$ (which needs involution + positivity and is kept out of the base) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — dual basis ≠ inner product] |
| 030:QM-030-C9 | T3 — phase as conditional gauge-triviality obstruction: $w=\exp(a)$ is gauge-trivial $\iff a=d^0\varphi$ ($\iff \oint_\gamma a=0$ on all loops); nontrivial residue is $[a]\in H^1(\mathcal T;\mathfrak u(1))$ (assuming the cocycle condition $d^1a=0$) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/u1_gauge_triviality.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::gauge_triviality_is_decided_with_a_gauge_or_a_closed_walk`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::a_periodic_scale_makes_a_non_coboundary_pure_gauge` -- the iff holds for integer cochains under a unit of infinite order; a periodic scale makes a non-coboundary pure gauge | [PROVEN, CONDITIONAL] — coboundary-trivial-holonomy MECHANIZED (`coboundary_trivial_holonomy` via `holonomy_telescope`); $H^1$ class conditional on $w$ a non-coboundary + cocycle |
| 030:QM-030-C10 | T3 split: **dynamical** phase ($a=d^0S$, global $S$) is a coboundary, $[a]=0$ — a REPRESENTATION CHOICE, *not* an obstruction; **gauge/geometric** phase ($[a]\ne0$) is a CONDITIONAL DERIVED obstruction (AB/Berry) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [PROVEN / SCOPE FENCE — telescoping for dynamical; conditional obstruction for gauge] |
| 030:QM-030-C11 | T3 caveat: the Čech embedding $\iota:\check H^1\to Q_Q^1$ is **one-way and partial** (PO-D17 — misses probabilistic contextuality); the identification is **never an equivalence**, so even the obstruction branch does not capture all quantum phase | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — one-way, partial; never an equivalence] |
| 030:QM-030-C12 | T4 — Born-like terminalization: probability-like outputs arise **only after** observer-packet comparison (CODA-OR) + a declared pairing $p$ + $\Pi^\sharp$, **never from amplitudes alone**; an amplitude carries no probabilistic content without an imported involution+modulus | CONDITIONAL | none | [PROVEN, CONDITIONAL — pairing + normalization IMPORTED; not forced] |
| 030:QM-030-C13 | T4 non-uniqueness: O024 audits seven pairings under normalization, positivity, no-signalling, transport, gluing, non-promotion, and finite replay; **none is uniquely forced** (Born selection REFUSED); O022 minimality is registry-relative | REFUSAL | n/a -- a typed refusal | [PROVEN — non-selection firewall; MECHANIZED ENC-1070; REFUSED unique Born] |
| 030:QM-030-C14 | T5 — Density / trace-norm: distinguishability metrics are observer-comparison functionals; the half-trace-norm is admitted **only after** the quantum interface + trace-distance axioms + CPTP + edge additivity; $\mathsf{CPTPMonotone}(j)\not\Rightarrow j=\tfrac12\lVert\cdot\rVert_1$ | CONDITIONAL | none | [PROVEN, CONDITIONAL — CONDITIONAL, not forced; MECHANIZED-PARTIAL ENC-0247] |
| 030:QM-030-C15 | T6 — Measurement-as-descent: measurement is the finite descent $\Pi^\sharp$ (quotient-by-repair $Q^1=C^1/B^1$ then terminalization), replayable, **not** collapse, **not** forced physics | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN — DERIVED structure; MECHANIZED (`GTFDA_OB2_OB8_kernel.lean`)] |
| 030:QM-030-C16 | T6 boundary: the projection postulate (idempotent $E^2=E$ + spectral structure) is **IMPORTED** with the pairing, **not** derived by descent — must not slip in under the DERIVED label | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — projection postulate IMPORTED, not descent-derived] |
| 030:QM-030-C17 | T7 — No-authority theorem: $\mathsf{StructureDerived}(F,c)\not\Rightarrow\mathsf{IsAuth}(t)$; no representation mints authority without CODA-FDA finite descent $\Pi^\sharp$ | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN — DERIVED doctrine; MECHANIZED (`GTLA_T49_T52_O023_kernel.lean`); firewall ENC-1063] |
| 030:QM-030-C18 | §C adequacy: an $R$-linear free transport category on a finite difference graph + a 3-term obstruction cochain ($d^2=0$) + connection + terminalizer is an **adequate** base for the spine set | CONDITIONAL | none | [PROVEN, CONDITIONAL — one-sided sufficiency sketches only] |
| 030:QM-030-C19 | §C scope discipline: FWTE is **NOT** claimed *weakest / unique-minimal*; necessity of the full structure for the whole spine set is **OPEN** (some spines never touch $C^2$); "weakest adequate" is not claimed | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / OPEN — no uniqueness; necessity open] |
| 030:QM-030-C20 | §C.1/§F rows 2,3 are **target-conditional** (bite only for an interference/cancellation-exhibiting spine, not the base); rows 1,4 are base-adequacy sketches | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — target-conditional vs base-adequacy] |
| 030:QM-030-C21 | §C.2 incomparability: FWTE and a dagger-compact category are **incomparable**; FWTE's only directional claim is that it omits the inner-product pairing a dagger-compact category smuggles in; the trace pairing enters only at the Born spine, IMPORTED | SCOPE FENCE | n/a -- a fence, not an empirical claim | [PROVEN / SCOPE FENCE — incomparability + one directional omission] |
| 030:QM-030-C22 | Per-claim counterexamples refuting "QM is forced": amplitude not forced (Spekkens $\mathbb R_{\ge0}$, Results 013/014); Hilbert not forced (rebit $\mathbb R$ / quaternionic, Results 010/012; complex registry-minimal O022); Born not unique (O024) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN — small finite counterexamples; registry-relative minimality only] |
| 030:QM-030-C23 | Headline ceiling: the failure of weaker *representations* is **local obstruction**, not a **global** impossibility theorem for every non-quantum calculus; the honest ceiling is registry-relative minimality (O022); the complex-Hilbert/Born/CPTP spine being *forced* (uniqueness) is **OPEN** | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / OPEN — no global impossibility; uniqueness open] |
| 030:QM-030-C24 | The exact claims that must NOT be made: GTLA establishes complex Hilbert / Born / CPTP / quantum authority from nothing; registry-relative minimality = universal uniqueness; local failure = global impossibility; the calculus explains why the universe is quantum | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — explicit non-claim box] |
| 030:QM-030-C25 | Worked example (hand-replayable): $a\to b\to c$ $3{:}1$ ungraded over-count; signed $+1/-1$ cancellation over $R\supseteq\mathbb Z$ vs none over $\mathbb R_{\ge0}$; coboundary ($\oint=0$) vs flux ($\oint=\theta\ne0$) phase split — each replayed by `semiring_transport_kernel` | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_ungraded_decomposition_counts_a_two_step_path_three_times`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::positive_semirings_cannot_cancel_and_signed_weights_can`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs::the_two_edge_loop_separates_coboundary_phase_from_flux` -- source row untyped | [WORKED EXAMPLE — exact integer/rational; kernel-replayable] |
| 030:QM-030-C26 | Falsifiability: fails if (1) sliced path-sum fails on a graded category, (2) $\mathbb C$/Born/continuum is derived from the base alone without an import, (3) a strictly weaker finite calculus hosts the full spine set, or (4) a representation mints authority without $\Pi^\sharp$ | UNTYPED | none | [FALSIFIABILITY] |
| 030:QM-030-C27 | Mechanization: the load-bearing finite parts (T1 core / T2 finite / T3a / CODA-FOC inclusion) are mechanized by the **Mathlib-free Lean** `SemiringTransportKernel.lean` (typechecks clean / sorry-free; secured ENC-1069) — `lsum_mul_right`, `holonomy_telescope`, `coboundary_trivial_holonomy`, `im_d0_subset_ker_d1`. The Rust executable companion (path-sum=transfer-matrix over $\mathbb Q(i)$, $3{:}1$ witness, $d^1d^0=0$, trichotomy, coboundary-vs-gauge, Born-refused) is **described but not yet vendored** in the published tree (PL-QM011-4) — it is not a proof dependency | ASSERTED | none -- SemiringTransportKernel.lean (ENC-1069) is not in this repository; graded_path_sum and u1_gauge_triviality compute the finite parts but are not a Lean check | [PROVEN — Lean certificate (ENC-1069); Rust = tracked reproducibility, PL-QM011-4] |

### SRC-031 -- Finite path-sum as graded transport

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/031_finite_path_sum_as_graded_transport`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 031:QM-031-C1 | Carrier = finite weighted transition matrix $M$ over a commutative semiring (commutativity a simplifying convenience) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 031:QM-031-C2 | Primitive difference = direct vs composite multi-step weight; resolved by Chapman–Kolmogorov | DEFINITION | n/a -- definitional | [DEFINITION] |
| 031:QM-031-C3 | ZeroRel: equal path-sums identify accounts (Omega bookkeeping, NOT theorem payload) | DEFINITION | n/a -- definitional | [DEFINITION / OMEGA BOOKKEEPING] |
| 031:QM-031-C4 | $n$-step propagator = $M^n$; path-sum = its length-$n$ path expansion | DEFINITION | n/a -- definitional | [DEFINITION] |
| 031:QM-031-C5 | **Theorem (§5):** (i) $(M^n)(b\mid a)=\sum_{\text{len-}n}\prod M$; (ii) $M^{m+n}=M^m M^n$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::matrix_powers_are_length_n_path_sums_in_every_semiring`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::chapman_kolmogorov_composes_matrix_powers` -- declared 3-state matrix over Boolean, nonnegative, integer, Q(i) and formal-phase weights, n <= 4 and m + n <= 6; the cited Lean module QM.FinitePathSum is not in the tree | [index:PROVEN, MECHANIZED — ENC-1128, [index:FinitePathSum.lean](publication_sources.md#historical-lean-index): `pathSum_eq_matpow` + `matpow_compose`, axiom-clean on the standard Mathlib set]; graded finite-shadow realization also MECHANIZED (ENC-1072, `Classical.choice`-free) |
| 031:QM-031-C6 | Worked example: swap $M$, $M^2=I$, $M^3=M$ (weighted-walk counts) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_swap_squares_to_the_identity_and_counts_walks` -- source row untyped | [WORKED EXAMPLE] |
| 031:QM-031-C7 | §5 is the finite **shadow** of "sum over histories," NOT the Feynman integral (which needs layers 2–3) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 031:QM-031-C8 | **Three-layer decomposition thesis:** Feynman path integral = graded skeleton + phase lift + imported continuum | UNTYPED | none | [INTERPRETIVE] |
| 031:QM-031-C9 | **Phase lift = the only non-classical step:** superposed phase is the quotient fiber (QM_060); interference (cross term) is the non-L1 resource | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::interference_is_not_a_function_of_the_diagonal_weights`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::two_path_interference_is_twice_the_real_part_of_the_loop_holonomy`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_born_square_returns_the_l1_law_for_every_declared_phase` -- phases are invisible to the diagonal weights, equal diagonal weights allow coherent intensities 4, 0 and 2, and the two-path cross term is 2 Re Hol; 'the only non-classical step' is interpretation | [reuse — QM_060; pub-010 Thm 7 / QM_061, MECHANIZED] |
| 031:QM-031-C10 | $\mathbb C$/$U(1)$ phase carrier is imported (open $U(1)$-selector), not derived | DECLARED | n/a -- declared/imported input | [IMPORTED] |
| 031:QM-031-C11 | **STAND clause 1:** probability = L1 normalization $P=w/\sum w$ (no Hilbert needed) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::a_stochastic_path_sum_is_already_a_probability_law` -- columns of a stochastic path-sum sum to 1 for n <= 5; nonnegative history weights normalize by w / sum w | [STANDARD / reuse — pub-010 Thm 1, PROVEN+MECHANIZED] |
| 031:QM-031-C12 | **STAND clause 2:** Born square is redundant re-encoding ($\|c\|^2/\sum\|c\|^2 = w/\sum w$) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_born_square_returns_the_l1_law_for_every_declared_phase` -- two declared phase choices; amplitudes exact only when the probabilities are rational squares | [PROVEN, MECHANIZED — reuse pub-010 Thm 4] |
| 031:QM-031-C13 | **STAND clause 3:** quantum surplus = phase/interference (dynamics), not the probability rule | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::interference_is_not_a_function_of_the_diagonal_weights`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::two_path_interference_is_twice_the_real_part_of_the_loop_holonomy`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_born_square_returns_the_l1_law_for_every_declared_phase` -- the probability rule is phase-blind while the coherent intensity is not fixed by the diagonal weights; the framing as the quantum surplus stays interpretive | [PROVEN, MECHANIZED — reuse pub-010 Thm 7 / QM_061] |
| 031:QM-031-C14 | **STAND clause 4 (the firewall):** Born-*quadratic* uniqueness is IMPORTED (Gleason), not derived | DECLARED | n/a -- declared/imported input | [IMPORTED — pub-010 Thm 6; Gleason 1957] |
| 031:QM-031-C15 | **The stand (framing):** QM probability is classical L1 normalization; Born square redundant; quantum surplus is phase, not probability — a *position* over C11–C14, NOT an origin/derivation claim | UNTYPED | none | [INTERPRETIVE] |
| 031:QM-031-C16 | Continuum path integral is the imported analytic lift (measure + convergence, `OracleNeeded`) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / IMPORTED] |
| 031:QM-031-C17 | Readout: CPTP induces a column-stochastic **population shadow** after basis choice + diagonal read (does NOT determine the full channel) | UNTYPED | none | [reuse — QM_082] |
| 031:QM-031-C18 | NOT the continuum integral; complex/unitary amplitudes not forced; Born not derived & its uniqueness imported; stand is NOT "probability explained away / non-fundamental"; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |

### SRC-032 -- GTTA Feynman finite shadow histories

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/032_gtta_feynman_finite_shadow_histories`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 032:QM-032-C1 | Lead result: a Feynman path integral is reconstructed only as the limit of **finite, replayable** sum-over-histories shadows; the continuum kernel is authorized only under a declared topology + convergence certificate, otherwise a typed residual | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE + PROVEN, CONDITIONAL — finite shadow MECHANIZED ENC-1072; continuum import gated ENC-1078] |
| 032:QM-032-C2 | Status Packet "Not claiming" block (QED / Standard Model / physics-from-CODA-CS / continuum authority without finite shadows) is the load-bearing fence | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 032:QM-032-C3 | CODA-A-Feynman-1 **(i)**: given finite partition λ, finite carrier $X_\lambda$, endpoints, declared discrete Lagrangian $L_\lambda$, normalization $Z_\lambda$, numeric policy, the finite shadow propagator $K_\lambda$ is replayable by finite enumeration | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/time_sliced_action_shadow.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs::the_two_slice_free_particle_shadow_is_one_plus_two_phases`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs::a_three_step_shadow_replays_nine_histories_and_matches_its_transfer_matrices`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs::refining_the_carrier_or_the_step_changes_the_finite_shadow`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs::the_kernel_is_evaluated_only_at_a_declared_commensurate_unit`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs::shadow_declarations_are_refused_before_any_replay` -- free-particle Lagrangian; phases kept as exact formal sums in `Q(i)[Q]`, numbers only at a declared commensurate unit; the cited Lean module QM.FiniteFeynmanShadow is not in the tree | [PROVEN — finite, elementary; MECHANIZED ENC-1072 (FEYNMAN-001 / LT-R)] |
| 032:QM-032-C4 | CODA-A-Feynman-1 **(ii)**: if $\{K_\lambda\}$ is compatible under declared refinement maps $\chi_{\lambda\lambda'}$ and converges under declared topology Τ, the limit $K$ is authorized as a CODA-CS finite-shadow continuum object — **imported** under the certificate, not constructed; absent it, `OracleNeeded(Convergence)` | CONDITIONAL | none | [PROVEN, CONDITIONAL + convergence oracle — non-promotion direction MECHANIZED ENC-1078 (CONTINUUM-001 / LT-S)] |
| 032:QM-032-C5 | CODA-A-Feynman-1 **(iii)**: CODA-A closure $\Lambda_F$ disposes of the residual as `ClosureAbsorbed`/`Certificate(K)` or a typed residual — the *output rule* of the terminalizer, not a separately proven theorem | DEFINITION | n/a -- definitional | [DEFINITION / OPERATIONAL RULE] |
| 032:QM-032-C6 | CODA-CS finite-shadow evidence rule: a continuum claim enters this bounded check only through declared finite shadows and refinement compatibility; shadows are required evidence carriers, not an authority substrate | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — firewall; MECHANIZED ENC-1078, ENC-1063] |
| 032:QM-032-C7 | The **infinity path category** $\mathrm{Path}_\infty^L(a,b)$ is **not primitive**: it exists only when the refinement system, coarse-graining functors $\rho_{\lambda\lambda'}$, cofinality certificate, and limit construction are declared; otherwise CODA-A returns the finite shadow ledger $\mathrm{NAbs}(\mathrm{Path}_\infty^L)$ with status `BudgetUnknown` until cofinality is proven | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE — declared limit, never a primitive] |
| 032:QM-032-C8 | Finite history set $\mathrm{Hist}_\lambda(a,b)=\{\gamma\in X_\lambda^{n+1}:\gamma_0=a,\gamma_n=b\}$ is finite, so every sum is replayable by enumeration; finite-shadow action $S_\lambda(\gamma)=\sum_k L_\lambda\,\Delta t_k$, phase $A_\lambda=\exp(iS_\lambda/\hbar)$, propagator $K_\lambda=Z_\lambda^{-1}\sum_\gamma A_\lambda$ | DEFINITION | n/a -- definitional | [DEFINITION] |
| 032:QM-032-C9 | Replayable Packet `gttc<…>` + the 9-step host-validator replay (endpoints, carrier membership, slice validity, Lagrangian eval, action eval, phase eval, history enumeration once-each, normalization, kernel assembly) — $K_\lambda$ certified by finite replay, not explanation | DEFINITION | n/a -- definitional | [DEFINITION / OPERATIONAL RULE] |
| 032:QM-032-C10 | Worked example (hand-replayable): two-slice free particle, $m=\hbar=Z_\lambda=1$, $a=b=0$, midpoint carrier $\{-1,0,1\}$ ⇒ three histories, $K_\lambda(0,0)=1+2e^{i}=(1+2\cos1)+2i\sin1\approx 2.0806+1.6829\,i$, replayed over a 3-element set with no continuum/measure/limit | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/time_sliced_action_shadow.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs::the_two_slice_free_particle_shadow_is_one_plus_two_phases` -- the kernel is the formal phase sum 1 + 2e^i; the decimal value is not reproduced | [WORKED EXAMPLE — exact finite enumeration] |
| 032:QM-032-C11 | Free-particle discrete Lagrangian $L_\lambda=(m/2)((x_{k+1}-x_k)/\Delta t_k)^2$ is the first concrete CODA-A-Feynman bridge; all finite-shadow ingredients are locally replayable | DEFINITION | n/a -- definitional | [DEFINITION + WORKED EXAMPLE — declared discretization, not derived from the continuum] |
| 032:QM-032-C12 | Terminalization tables (`Certificate(K_lambda)` / `Repair` / `Refusal` / `OracleNeeded` / `Certificate(K)` / `OpenResidual(RefinementTear)` / `BudgetUnknown` / `RefusedClosure`) | DEFINITION | n/a -- definitional | [DEFINITION / OPERATIONAL RULE] |
| 032:QM-032-C13 | Falsifiability: fails if (1) a finite shadow cannot be replayed over the declared finite carrier, (2) a refined shadow does not coarse-grain to the declared coarse kernel (`RefinementTear`), or (3) someone constructs a continuum path-integral object from a finite-shadow family **without** a declared topology + convergence certificate (refuting ENC-1078); **not** falsified by the absence of a continuum limit (that is the typed `OracleNeeded` terminal) | UNTYPED | none | [FALSIFIABILITY] |
| 032:QM-032-C14 | Non-claim box: does **not** prove QED, the Standard Model, physical correctness of a chosen Lagrangian, existence of every continuum path integral, continuum authority without finite shadows, convergence without a declared topology, or compatibility without declared refinement maps; **"finite shadow ⇒ continuum" is not claimed**; no authority minted ($\mathsf{StructureDerived}\not\Rightarrow\mathsf{IsAuth}$, ENC-1063) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] |
| 032:QM-032-C15 | Implementation Sketch (Rust type signatures): `FeynmanShadowPacket`, `FinitePropagator`, `InfinityPathCategory`, `FeynmanResidual`, validator outline — type signatures only, not a proof dependency | DEFINITION | n/a -- definitional | [DEFINITION / OPERATIONAL RULE — illustrative, not load-bearing] |

### SRC-034 -- Unitary finite shadow

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/034_unitary_finite_shadow`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 034:QM_034-C0 | Band slot reserved | DEFINITION | n/a -- definitional | [DEFINITION] . stub |

### SRC-035 -- Hamiltonian generator admission

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/035_hamiltonian_generator_admission`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 035:QM_035-C0 | Band slot reserved | DEFINITION | n/a -- definitional | [DEFINITION] . stub |

### SRC-041 -- Heisenberg picture shadow

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/041_heisenberg_picture_shadow`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 041:QM_041-C1 | Gell-Mann--Hartle decoherence matrix $D(\gamma_j, \gamma_k) = \text{Tr}(C_j \rho C_k^\dagger)$ has non-negative diagonal $D(\gamma_j, \gamma_j) = P(\gamma_j) \ge 0$. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/decoherence_functional.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/heisenberg_picture.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs::diagonal_entries_are_the_classical_path_weights_and_off_diagonals_the_interference`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs::a_state_that_is_not_positive_gives_a_negative_diagonal_entry`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/gell_mann_hartle_decoherence.rs::a_positive_state_gives_a_positive_functional_through_the_conjugated_quadratic_form` -- exact over Q(i) on declared chain histories; needs rho >= 0 (an indefinite rho gives -8/25), and then D is positive semidefinite; the diagonal is the unistochastic path weight only for fine-grained histories starting in the eigenbasis of a diagonal rho | [DERIVED] . PROVED |
| 041:QM_041-C2 | Off-diagonal vanishing $D(\gamma_j, \gamma_k) = 0$ ($j \neq k$) certifies exact probability additivity across alternative histories. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/decoherence_functional.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs::an_environment_record_decoheres_the_histories_and_every_sum_rule_holds`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs::every_sum_rule_can_hold_while_an_off_diagonal_entry_is_nonzero`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/gell_mann_hartle_decoherence.rs::the_two_history_residual_is_twice_the_real_part_of_the_off_diagonal_entry` -- sufficient, not necessary: the sum rules hold exactly when Re D_jk = 0; checked on all 15 coarse-grainings of declared four-history families | [DERIVED] . PROVED |
| 041:QM_041-C3 | Discrete Heisenberg evolution $A(t) = U^\dagger(t) A U(t)$ satisfies commutator dynamics $\frac{d}{dt}A(t) = i[H, A(t)]$ on finite block projections. | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/heisenberg_picture.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs::the_papers_sign_is_reversed_for_u_equal_to_exp_of_plus_i_t_h`; `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs::away_from_zero_the_cayley_tangent_uses_the_rate_generator` -- with the paper's U(t) = exp(itH) the law is dA/dt = -i[H, A(t)] (H = Z, A = X: the derivative is 2Y, the claimed i[H, A] is -2Y), and finite Cayley steps fail the equation away from t = 0 under every time rescaling; with U(t) = exp(-itH) the stated law holds at t = 0 to first order along the rational Cayley path (heisenberg_picture_shadow.rs, the_cayley_path_has_the_heisenberg_tangent_two_i_commutator_at_zero) | [DERIVED] . PROVED |
| 041:QM_041-C4 | Infinite history spaces and continuous master equations are quarantined as optional observer coordinate lifts. | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] . PROVED |

### SRC-050 -- Dirac equation admission

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/050_dirac_equation_admission`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 050:QM_050-C0 | Slot reserved for foundation-first primitive | DEFINITION | n/a -- definitional | [DEFINITION] . stub |

### SRC-051 -- Spinor structure admission

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/051_spinor_structure_admission`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 051:QM_051-C0 | Band slot reserved | DEFINITION | n/a -- definitional | [DEFINITION] . stub |

### SRC-060 -- Superposition as the quotient fiber

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/060_superposition_as_the_quotient_fiber`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 060:QM-060-C1 | The declared complex lift c_i = sqrt(w_i) exp(i theta_i) is representation data. On the exact Q(i) carrier only weight rays admitting Gaussian-rational lifts occur. | DEFINITION | n/a -- definitional | [DEFINITION] |
| 060:QM-060-C2 | Phase-blind $\delta(c,c')_\gamma=\|c_\gamma\|^2-\|c'_\gamma\|^2$; ZeroRel identifies equal-modulus lifts (any phase) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 060:QM-060-C3 | The normalized phase-blind quotient consists of attainable weight rays. Over Q(i) it is a proper subset of the rational simplex; a finite phase fiber is enumerated from an admitted representative and a declared unit group. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::fiber_point_reports_support_total_weight_and_relative_phase_dimension`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::discrete_fibers_hold_one_configuration_per_relative_phase_class`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::phase_equivalence_ignores_global_scale_and_relative_phase_but_not_moduli`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::only_some_rational_simplex_points_have_gaussian_preimages`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::real_preimages_need_square_ratios` -- projection, support-dependent relative phase dimension \ | [DEFINITION] |
| 060:QM-060-C4 | Equal diagonal weights can be separated after declared mixing: (1,1) and (1,-1) give the same normalized diagonal profile and opposite Hadamard output profiles. Row-sparse maps descend through the zero-extended normalized quotient; no physical superposition or tensor structure is derived. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::phase_equivalence_ignores_global_scale_and_relative_phase_but_not_moduli`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::hadamard_mixing_separates_the_canonical_fiber_pair`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::maps_with_one_entry_per_row_descend_to_an_explicit_simplex_map`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::mixing_maps_are_refused_with_a_separating_phase_equivalent_pair`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::every_generated_mixing_matrix_is_refused_and_invertible_ones_keep_both_images`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::annihilation_is_a_point_of_the_extended_quotient`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::across_a_discrete_fiber_the_projection_is_constant_and_the_cross_term_is_not` -- descent iff at most one nonzero entry per row holds for the projection extended by 0 -> point, with an explicit separating pair for every other map; without the extension [[1,1],[1,1]] descends to a constant | [PROVEN — prose, reuse of pub-010] — ENC-1129; constituents MECHANIZED in pub-010 |
| 060:QM-060-C5 | Worked example: $(1,1)$ vs $(1,-1)$ — same law/quotient point, different fiber, distinguished only under mixing | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::hadamard_mixing_separates_the_canonical_fiber_pair` | [WORKED EXAMPLE] |
| 060:QM-060-C6 | Changing phase along one declared fiber leaves its diagonal profile unchanged; a phase-sensitive mixed readout may distinguish fiber points. This is a restriction of the chosen readout, not absence of probability on a state space. | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 060:QM-060-C7 | Superposition observer-relative (phase-blind base vs mixing observer) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::hadamard_mixing_separates_the_canonical_fiber_pair`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::maps_with_one_entry_per_row_descend_to_an_explicit_simplex_map`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::mixing_maps_are_refused_with_a_separating_phase_equivalent_pair` -- a readout is a declared matrix followed by the phase-blind projection; only the descent classification is computed, the reading stays interpretive | [INTERPRETIVE] |
| 060:QM-060-C8 | NOT a derivation of Hilbert/unitarity/Born-as-ontology (pub-010 T6 imports those); phase not "physical" beyond packet-distinguishable effects | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 060:QM-060-C9 | Green/red firewall; reuse not new machinery; mints no authority | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [SCOPE FENCE] |
| 060:audit:QM-060-MECH | PaperQF002.L010_01_BornRedundancy — Verifier: exists=false is correct only at declaration granularity — 'L010_01_BornRedundancy' is a module/file name occurring solely in doc-comments, never as a declaration — but the re | DECLARED | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: imported |

### SRC-061 -- Interference as the non l1 resource

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/061_interference_as_the_non_l1_resource`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 061:QM-061-C1 | Carrier = sector amplitudes; L1 = diagonal Born weights $\|c_s\|^2$ (QM_007) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 061:QM-061-C2 | Primitive difference phase-blind on diagonal weights (pub-010); ZeroRel = L1-equivalence | DEFINITION | n/a -- definitional | [DEFINITION] |
| 061:QM-061-C3 | Interfered weight $\mathcal I(c)=\|\sum c_s\|^2$; deviation = cross term $\sum_{i\neq j}c_i^*c_j$ (pub-010 T7) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 061:QM-061-C4 | On the declared amplitude carrier, no function of diagonal squared weights alone reproduces I(c)=\|sum_s c_s\|^2: (1,1) and (1,-1) have identical diagonal data and interfered weights 4 and 0. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::the_canonical_pair_shares_diagonal_weights_and_differs_in_interference`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::every_fiber_with_two_nonzero_coordinates_has_a_diagonal_twin` -- decided by one explicit pair; on all 125 configurations in {0, +-1, +-i}^3 the interfered weight is constant on a diagonal fiber exactly when the support has one point | **[PROVEN, MECHANIZED — REUSE of pub-010 Thm 7]**; re-packaged zero-import as `L1_cannot_compute_interference` (same `(1,1)`/`(1,−1)` witness; pub-010's `twoRowMix*` is the fuller mechanization) — not novel |
| 061:QM-061-C5 | Worked example $(1,1)$ vs $(1,-1)$: same L1, interfered 4 vs 0; cross $+2$ vs $-2$ | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::the_canonical_pair_shares_diagonal_weights_and_differs_in_interference` | [WORKED EXAMPLE — `cPlus_cMinus_*`, decided] |
| 061:QM-061-C6 | A1 is the finite form of RDB-03 (diagonal layer cannot carry interference) and is *compatible with* the Holevo lesson — but is **not** a derivation/finite-version of Holevo's theorem (A1 = non-identifiability; Holevo bounds accessible information) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::the_cross_term_is_twice_the_real_pairwise_sum`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::every_fiber_with_two_nonzero_coordinates_has_a_diagonal_twin` -- the cross-term identity and diagonal non-identifiability are computed; the relation to Holevo's bound is not | [STANDARD — RDB-03; Holevo-*compatible*, not Holevo] |
| 061:QM-061-C7 | **Theorem A2:** a coboundary (gauge) phase has zero holonomy around any closed walk | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::primitive_differences_telescope_along_walks_and_vanish_on_loops`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::a_nonzero_loop_integral_obstructs_a_coboundary_and_phi1_agrees` -- d0 f integrates to f(end) - f(start) on declared walks; a nonzero loop integral gives Phi1 > 0, replayed by omega_functional | [PROVEN, MECHANIZED — `coboundary_loop_zero_holonomy` (LT-P)] |
| 061:QM-061-C8 | The proposed identification of interference with a nonzero H^1 class is not admitted: zero loop holonomy can still give a nonzero coherent cross term. Coboundary telescoping and diagonal non-identifiability are separate results. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [INTERPRETIVE] |
| 061:QM-061-C9 | The $\mathbb C$/$U(1)$ phase carrier is imported (open $U(1)$-selector), not derived | DECLARED | n/a -- declared/imported input | [IMPORTED] |
| 061:QM-061-C10 | UsefulQC is a declared architecture predicate. No theorem identifies its holonomy condition with computational advantage or establishes classical simulability when that condition fails. | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / DEFINITION] |
| 061:QM-061-C11 | The model defines S as race step <= 0, positive logical floor, declared reachability, and non-gauge-trivial declared connection. The name advantage for the fourth condition is not a complexity-theoretic conclusion. | DEFINITION | n/a -- definitional | [DEFINITION] |
| 061:QM-061-C12 | For the declared affine residual rho(n)=rho0+n*step, rho(n)<=rho0 for every natural n iff step<=0. UsefulQC is defined as the conjunction of this race test with the other three declared conditions; no physical device-existence theorem follows. | FINITE COMPUTATION | `native/src/campaigns/buildability_criterion.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `native/tests/buildability_criterion_hosts.rs::the_residual_stays_bounded_exactly_when_the_step_is_not_positive`; `native/tests/buildability_criterion_hosts.rs::set_s_over_all_sixteen_assignments_is_the_conjunction` -- Bounded iff step <= 0 follows from rho(n) = rho0 + n step, checked on declared rates; the rest of B1 is the definition of the conjunction; S3 is declared and S4 is gauge non-triviality of a declared connection | [PROVEN, MECHANIZED — `useful_qc_iff_setS`, `bounded_iff_step_nonpos`] |
| 061:QM-061-C13 | Within the declared four-condition model, explicit drop-one assignments satisfy the other three conditions while failing the conjunction; this is independence of those predicates, not necessity for every physical quantum computer. | EXACT FINITE ALGEBRA | `native/src/campaigns/buildability_criterion.rs`; `native/tests/buildability_criterion_hosts.rs::each_member_of_s_is_necessary_and_s_is_satisfiable`; `native/tests/buildability_criterion_hosts.rs::set_s_over_all_sixteen_assignments_is_the_conjunction` -- four drop-one declarations exhibited; all 16 assignments of S1..S4 checked | [PROVEN, MECHANIZED — `S1_necessary`…`S4_necessary`] |
| 061:QM-061-C14 | The declared four-condition predicate has a satisfying finite model. This is logical non-vacuity, not construction of a physically advantageous quantum computer. | EXACT FINITE ALGEBRA | `native/src/campaigns/buildability_criterion.rs`; `native/tests/buildability_criterion_hosts.rs::each_member_of_s_is_necessary_and_s_is_satisfiable` -- satisfiability of the declared predicate, witnessed; no device is claimed | [PROVEN, MECHANIZED — `setS_satisfiable`] |
| 061:QM-061-C15 | $S$ members are declared conditions; B1 is a finite criterion, not a proof any device satisfies $S$; race uses imported λ_gen (PAPER001) + LR cone | SCOPE FENCE | n/a -- a fence, not an empirical claim | [CONDITIONAL / SCOPE FENCE] |
| 061:QM-061-C16 | Threshold theorems can be *read as* architecture-specific $S$-witnesses under their own hypotheses (NOT "=" the $S$-regime; $S$ is a unifying audit schema); $S$ is a two-sided finite criterion *corresponding to* the QM_061 Track-C stub (not a completion of the threshold literature); make-or-break read as $S_1\cap S_4$ | OPEN | Lean source only, no replayed build: `QM.InterferenceBuildability.H1_not_in_cone_repairable (+ H1_repair_invariant)` (QM_122 PAPER_CLAIM_MAP; no lake config covers lean4/original_lean_20260809) | [INTERPRETIVE] |
| 061:QM-061-C17 | NOT BQP⊆P, NOT efficient classical sim, NOT QC-impossible, NOT interpretation-deciding; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 061:audit:QM-061-LEDGER-MECH-HEADER \* | 15 `#print axioms` targets in lean4/original_lean_20260809/qm_interference_buildability.lean | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-062 -- The u1 selector

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/062_the_u1_selector`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 062:QM-062-C1 | The ladder forces signedness only ($\mathbb{Z}/2$), not ℂ — OB-U1 is genuinely open at the interference layer | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 062:QM-062-C2 | **Layer 1 (T-FORCE-★):** a nontrivial invariant phase forces a conjugation $\ast$ (the ℂ-shape); a symmetric/bilinear modulus admits only the trivial signs $\pm1$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::conjugate_pairing_cross_terms_are_invariant_under_every_unit_phase`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::bilinear_pairing_cross_terms_are_invariant_only_under_the_two_signs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::identity_and_conjugation_are_automorphisms_and_only_plus_or_minus_i_squares_to_minus_one` -- decided over Q(i), where both field automorphisms and every unit phase are checked; the source's Lean exists only as text | [PROVEN, MECHANIZED — `ForceComplexCarrier`: `conjugation_forced`, `realSigned_phaseInvariant_only_signs`] |
| 062:QM-062-C3 | The finite group comparisons establish that {+1,-1} has exponent two, Q8 is nonabelian, and the declared cyclotomic fields supply roots of unity at the tested orders. Quaternions also contain abelian circle subgroups. Selecting C within a Frobenius R/C/H comparison additionally requires the Frobenius hypotheses and identification of the phase fiber with the entire unit-norm group; the finite comparisons alone do not select the scalar field. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::the_sign_group_has_exponent_two`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::the_quaternion_group_over_q_i_is_non_abelian`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::each_cyclotomic_field_holds_roots_of_unity_of_its_own_orders_only` -- {+-1} has exponent 2 and the quaternion group has 40 of 64 commuting pairs, decided exhaustively; C admits Z/n only order by order (n = 3, 4, 5, 6, 8, 10, 12, 24 in exact cyclotomic fields); no exact field is order-unbounded | [PROVEN, MECHANIZED — `Z2_not_FCAI`, `Qua_not_FCAI`, `ProdCyc_FCAI`] |
| 062:QM-062-C4 | **Honest gap:** the abstract phase-group shadow does NOT separate $U(1)$ from the torsion shadow $\mathbb{Q}/\mathbb{Z}$ (uniqueness-among-FCAI not established by Layer 2) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::each_cyclotomic_field_holds_roots_of_unity_of_its_own_orders_only` | [SCOPE FENCE] |
| 062:QM-062-C5 | **Layer 3 (new): complex structure.** $J^2=-I$ (rotation generator), $S^2=+I$ (sign), $J^2\neq S^2$ (continuous vs discrete) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs`; `omega_engine/crates_rs/tests/omega_number_theory/gaussian_regular.rs::the_complex_structure_squares_to_minus_one_and_the_sign_to_plus_one` | [PROVEN, MECHANIZED — `U1Selector`: `J_sq`, `S_sq`, `continuous_vs_discrete` (axiom-free)] |
| 062:QM-062-C6 | **Layer 3: ℂ appears.** $\{aI+bJ\}$ multiplies as the complex product; `cx` is an injective unital ring embedding $\mathbb{Z}[i]\hookrightarrow M_2(\mathbb{Z})$ | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs`; `omega_engine/crates_rs/tests/omega_number_theory/gaussian_regular.rs::the_regular_representation_is_an_injective_unital_ring_homomorphism` -- Q-linearity and the products on the basis {1, i} decide the ring law on Q(i); also checked on 2401 Gaussian-integer pairs | [PROVEN, MECHANIZED — `cx_mul`, `cx_add`, `cx_one`, `cx_realizes_gaussian`, `cx_injective`] |
| 062:QM-062-C7 | $SO(2)\cong U(1)$ is the unit circle of the J-algebra; separated from $\mathbb{Q}/\mathbb{Z}$ by a connected one-parameter generator $J$ (continuous over ℝ; discrete $\mathbb{Z}/n$ shadow = `ForceComplexCarrier.Cyc n`) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs::unit_gaussian_rationals_become_rational_rotations` -- the discrete part computes; continuity stays imported | [INTERPRETIVE — standard $SO(2)=U(1)$; discrete shadow mechanized] |
| 062:QM-062-C8 | **The conditional forcing:** conjugation (L1) ∧ abelian (L2, ⇒ no ℍ) ∧ continuous reversible pairing-preserving transport (L3) ⇒ ℂ/U(1) at the two-level core | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [INTERPRETIVE — synthesis over MECHANIZED L1–L3] |
| 062:QM-062-C9 | **Imported residue 1:** continuity of reversible dynamics (a connected one-parameter flow exists) | DECLARED | n/a -- declared/imported input | [IMPORTED] |
| 062:QM-062-C10 | **Imported residue 2:** global field-uniqueness across $n$ (ℝ excluded for $n>2$) — local tomography (Hardy/Masanes–Müller) + Renou et al. 2021 empirical falsification | DECLARED | n/a -- declared/imported input | [IMPORTED] |
| 062:QM-062-C11 | OB-U1 is **sharpened, not discharged**: complex structure forced+mechanized at the 2-level core; residual import named; NOT "ℂ from nothing"; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 062:QM-U1SELECTOR-046 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |

### SRC-063 -- Holonomy structured superposition

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/063_holonomy_structured_superposition`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 063:QCS-C1 | Finite L1 weights normalize to proportions when total weight is positive. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::the_phase_blind_shadow_of_a_coherent_family_is_its_l1_proportions` | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C2 | The two-path coherent intensity equals the L1 sum plus the real part of relative loop holonomy. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::two_path_intensity_is_the_l1_sum_plus_the_relative_holonomy_cross_term`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::three_path_intensity_is_the_l1_sum_plus_all_pairwise_holonomy_terms` -- square weights only; exact over unit Gaussian rationals | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C3 | Relative path holonomy and coherent intensity are invariant under vertex gauge repair. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::relative_holonomy_and_intensity_survive_every_vertex_gauge` | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C4 | Coherent intensity does not factor through L1 weights alone when relative holonomy can vary. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::coherent_intensity_does_not_factor_through_the_l1_weights` -- non-factorization decided by one pair of connections | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C5 | Every U(1) connection on a finite tree is gauge-trivial. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::every_connection_on_a_tree_is_gauge_trivial` | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C6 | Face curvature is gauge invariant because `d^1d^0=0`. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::face_curvature_is_gauge_invariant_additively_and_multiplicatively` | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C7 | Flat U(1) connections can retain global holonomy on non-simply-connected carriers. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::flat_connections_keep_global_holonomy_on_a_cycle_and_on_an_annulus` -- source row untyped; existence witnessed | `[STANDARD]` |
| 063:QCS-C8 | Two dimensions are the first carrier dimension supporting local curvature for an ordinary 1-connection. | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::graphs_carry_no_local_curvature_and_a_two_cell_can` | `[PROVEN, CONDITIONAL]` |
| 063:QCS-C9 | Higher-form holonomy follows from the present L1/U(1) construction. | REFUSAL | n/a -- a typed refusal | `[REFUSED FROM CURRENT PREMISES]` |
| 063:QCS-C10 | The construction derives physical superposition or quantum mechanics. | SCOPE FENCE | n/a -- a fence, not an empirical claim | `[SCOPE FENCE]` |
| 063:QCS-C11 | Matrix-valued SU(2) relative holonomy trace lower-bounds separability defects on tensor carriers. | OPEN | none | `[CONJECTURE]` |

### SRC-070 -- Product non factorization as a bipartite obstruction

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/070_product_non_factorization_as_a_bipartite_obstruction`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 070:QM-070-C1 | Carrier = finite nonnegative joint weight table $w:A\times B\to\mathbb{Q}_{\ge0}$, $W>0$ | DEFINITION | n/a -- definitional | [DEFINITION] |
| 070:QM-070-C2 | Descent QM→classical table via $w(a,b)=\|\langle a,b\|\psi\rangle\|^2$ (phase-blind, basis-fixed) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] |
| 070:QM-070-C3 | Product defect $\delta_{\mathrm{prod}}(a,b)=w(a,b)-w_A(a)w_B(b)/W$ | DEFINITION | n/a -- definitional | [DEFINITION] |
| 070:QM-070-C4 | ZeroRel: $\delta_{\mathrm{prod}}\equiv0$ identifies product carriers | DEFINITION | n/a -- definitional | [DEFINITION] |
| 070:QM-070-C5 | **Theorem:** $\Phi(w)=0 \Leftrightarrow w$ factors through its marginals | FINITE COMPUTATION | `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::product_defect_mass_vanishes_exactly_on_tables_with_vanishing_minors` -- zero mass agrees with vanishing 2x2 minors on every nonzero 2x2 table with entries 0..3, 2x3 with entries 0..2 and 3x3 with entries 0..1; the universal statement stays prose-proved | [PROVEN] — mechanized `Phi_zero_iff_factors`, ENC-1123 |
| 070:QM-070-C6 | Witnesses: `diagHalf` $\Phi=1>0$ (marginals uniform/green); `uniformQuarter` $\Phi=0$ | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::diagonal_half_is_correlated_with_uniform_marginals_and_uniform_quarter_is_a_product` | [PROVEN] — mechanized `diagHalf_Phi_pos`, `uniformQuarter_Phi_zero` |
| 070:QM-070-C7 | Bell $\|\Phi^+\rangle$ and the classical mixture share the $(½,0,0,½)$ table ⇒ $\Phi$ does not see entanglement | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs`; `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::bell_state_and_classical_mixture_share_a_table_but_not_entanglement`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::the_decomposable_witness_is_nonnegative_on_declared_product_states` -- same computational table and reduced states; the Bell state is separated from all product states by a decomposable witness, the mixture decomposes into product states | [SCOPE FENCE] |
| 070:QM-070-C8 | Local factorized maps send products to products, so a product carrier stays product and $\Phi=0$ is preserved; **general** monotonicity on non-product carriers NOT claimed | FINITE COMPUTATION | `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::local_product_maps_keep_products_and_do_not_raise_the_defect_mass`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::a_mixture_of_product_maps_creates_product_defect_from_a_product_table` -- products stay products and the mass does not increase under single product stochastic maps, on instances; a mixture of product maps creates defect | [PROVEN — elementary] + [SCOPE FENCE] |
| 070:QM-070-C9 | $\Phi$ is basis-relative (product in one basis ≠ product in another) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::the_product_defect_depends_on_the_declared_product_basis` | [SCOPE FENCE] |
| 070:QM-070-C10 | Green/red firewall: $\Phi$ is structural; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 070:QM-070-C11 | Classical reading: independence ⇔ joint = product of marginals; $\Phi$ one $\ell^1$ dependence gauge (cf. TV-to-product, mutual information = KL to product; Cover & Thomas) | UNTYPED | none | [INTERPRETIVE] — standard facts |
| 070:QM-070-C12 | Falsifiability: a product carrier with $\Phi>0$ or a factorizable carrier with $\Phi=0$ | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / FALSIFIABILITY] |

### SRC-071 -- Entanglement as a separability obstruction

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/071_entanglement_as_a_separability_obstruction`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 071:QM-071-C1 | Carrier = finite rational state vector incl. off-diagonal/coherence coordinates | DEFINITION | n/a -- definitional | [DEFINITION] |
| 071:QM-071-C2 | Descent: bipartite QM state → finite coordinate vector | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] |
| 071:QM-071-C3 | Separability defect $\delta_{\mathrm{sep}}=w-\sum_k\lambda_k P_k$ ($\lambda\ge0$, $\sum=1$) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 071:QM-071-C4 | ZeroRel: a finite separable-decomposition witness exists ($w\in\operatorname{conv}(P)$) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 071:QM-071-C5 | **Theorem (witness soundness):** separating $\varphi$ ($\varphi(P_k)\ge t$, $\varphi(w)<t$) ⟹ $w$ not $P$-separable | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::a_functional_valid_on_the_family_never_separates_a_decomposed_vector`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::certificate_verifiers_refuse_what_does_not_check` -- the convexity identity checked for 25 functionals on a declared family; the universal statement stays prose-proved | [PROVEN] — mechanized `witness_certifies_not_separable`, ENC-1124 |
| 071:QM-071-C6 | Witnesses: `uniform_separable` (convex mix separable); `zero_not_separable` (all-ones $\varphi$ separates zero vector) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::worked_examples_are_certified_by_hand_and_by_the_decision` | [PROVEN] — mechanized |
| 071:QM-071-C7 | P-nonseparability = no separable decomposition in the declared convex product hull | DEFINITION | n/a -- definitional | [DEFINITION] |
| 071:QM-071-C8 | Local product-respecting maps don't create entanglement (product-preservation); general monotonicity NOT claimed | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::a_map_keeping_members_in_the_target_hull_carries_decompositions_and_a_leaking_map_is_refused` | [PROVEN — elementary] + [SCOPE FENCE] |
| 071:QM-071-C9 | Soundness only; completeness (every entangled state has a witness) NOT claimed | SCOPE FENCE | `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::every_grid_point_gets_a_verified_certificate_that_matches_the_square`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::worked_examples_are_certified_by_hand_and_by_the_decision` -- narrowed: relative to a finite declared family completeness is exact LP duality (omega_solvers proposes, omega_functional replays); over all product states it is not computed | [SCOPE FENCE] |
| 071:QM-071-C10 | Relative to a DECLARED finite family; not general separability (hard) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::nonseparability_relative_to_a_declared_family_is_not_entanglement` -- a separable two-qubit state that is nonseparable relative to the computational product family | [SCOPE FENCE] |
| 071:QM-071-C11 | Green/red firewall; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 071:QM-071-C12 | Comparison: entanglement-witness theorem (Horodecki; Gühne–Tóth); CHSH one instance | UNTYPED | none | [INTERPRETIVE] — citations |
| 071:QM-071-C13 | Falsifiability: a separable state with a valid separating witness; or "entangled" from an incomplete search | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / FALSIFIABILITY] |

### SRC-072 -- Bit shadow and qubit

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/072_bit_shadow_and_qubit`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 072:P7-C1 | Minimal carrier displayed; pattern alphabet = 𝔻 (§2.1) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_homology/src/graph_f2.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::the_one_edge_carrier_has_a_two_pattern_alphabet` | [PROVEN] |
| 072:P7-C2 | Tree-triviality on the one-edge carrier, over an assignment family full for the cut (§2.2b) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_homology/src/graph_f2.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::removability_on_the_one_edge_carrier_is_relative_to_the_declared_family` -- all 16 assignment families on the one-edge carrier | [PROVEN, CONDITIONAL] |
| 072:P7-C3 | Adm-relative residual + Adm-indexed binary $\Phi_1$ on the minimal carrier (§2.2b) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_homology/src/graph_f2.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::removability_on_the_one_edge_carrier_is_relative_to_the_declared_family` -- all 16 assignment families on the one-edge carrier | [PROVEN, CONDITIONAL] |
| 072:P7-C4 | Three-way minimality split; brief's claim true only in sense (b) (§2.2) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_homology/src/graph_f2.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::removability_on_the_one_edge_carrier_is_relative_to_the_declared_family`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::the_triangle_carries_a_parity_certificate_that_no_family_can_remove`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::among_small_simple_graphs_an_unremovable_pattern_means_a_cycle_and_needs_three_edges` -- least-ness of the triangle decided for simple graphs on at most four vertices; with parallel edges a digon is already forced | [PROVEN] |
| 072:P7-C5 | Exchange dichotomy on a pair of bit-shadows (§3.2) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/pair_exchange_characters.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::a_pair_has_exactly_two_exchange_characters_when_the_scalars_are_a_field_with_one_not_minus_one` -- instances in Z/n | [PROVEN, CONDITIONAL] |
| 072:P7-C6 | The four-import price list Q1–Q4 with cited boundaries (§4) | OPEN | none | [STANDARD within corpus] + [OPEN] here |
| 072:P7-C7 | Completeness reading of the price list (§4, "assembled") | UNTYPED | none | [INTERPRETIVE] |
| 072:P7-C8 | Qubit and superposition obstructed (§5.1–5.2) | OPEN | none | [OPEN] |
| 072:P7-C9 | Naming discipline: obstruction-qubit REFUSED; bit-shadow derived (§1, §5.4) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN]-grounded ruling |
| 072:P7-C10 | Generalized d-locus qudit shadow Bloch contraction gamma(E) < 1 iff positive channel E introduces non-zero residual dissipation. | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/qubit_bloch_map.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs::bloch_contraction_does_not_characterise_dissipation` -- false as stated: complete dephasing destroys coherence (\ | [CONJECTURE] |

### SRC-073 -- Correlation separability finite bell

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/073_correlation_separability_finite_bell`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 073:P8-C1 | Composite carriers, joint tables, marginals derivable from below (§2.1–2.2) | CONDITIONAL | none | [PROVEN, CONDITIONAL] |
| 073:P8-C2 | Product defect + factorization criterion at the derived grade (§2.3) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::product_defect_mass_vanishes_exactly_on_tables_with_vanishing_minors` -- source row untyped | [STANDARD within corpus] |
| 073:P8-C3 | **Universal separability of bare tables** (§3.2) | CONDITIONAL | `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::every_normalized_table_is_a_mixture_of_point_product_tables` | [PROVEN, CONDITIONAL] |
| 073:P8-C4 | Emptiness of full-family entanglement at table grade; firewall = arithmetic (§3.2–3.3) | CONDITIONAL | `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs`; `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::every_normalized_table_is_a_mixture_of_point_product_tables`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs::bell_state_and_classical_mixture_share_a_table_but_not_entanglement` | [PROVEN, CONDITIONAL] |
| 073:P8-C5 | Relative entanglement machinery adopted (declared $P$; witness soundness; open/refused verdicts) (§3.1) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs::every_grid_point_gets_a_verified_certificate_that_matches_the_square` -- source row untyped | [STANDARD within corpus] |
| 073:P8-C6 | **Finite CHSH bound** (§4.2) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/finite_chsh_correlations.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::every_joint_assignment_has_chsh_value_two_or_minus_two`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::jointly_tabled_boxes_satisfy_the_finite_chsh_bound` -- 16 deterministic assignments, and S is affine in the weights | [PROVEN, CONDITIONAL] |
| 073:P8-C7 | Load-bearing hypothesis = single global joint table; its failure exhibited at the derived grade (PR-box facet, $S = 4$, no joint extension) = LGGR shape (§4.3, §5.1) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/finite_chsh_correlations.rs`; `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::the_pr_box_reaches_four_and_has_no_joint_table` | [PROVEN, CONDITIONAL] + [STANDARD within corpus] |
| 073:P8-C8 | Violation doors V1–V3 priced (§5.1–5.3) | OPEN | `omega_engine/crates_rs/omega_quantum_physics/src/finite_chsh_correlations.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::the_pr_box_reaches_four_and_has_no_joint_table`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::a_rational_entangled_box_exceeds_the_joint_table_bound_below_the_tsirelson_value` -- doors V1 and V2 are exhibited; V3 stays open | [OPEN] here + [STANDARD] citations |
| 073:P8-C9 | **Diagonal suppression under the alternating character** (§5.4) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/pair_exchange_characters.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs::diagonal_suppression_holds_exactly_where_two_is_not_a_zero_divisor` | [PROVEN, CONDITIONAL] |
| 073:P8-C10 | Bell's theorem obstructed clause by clause (§5.5) | OPEN | none | [OPEN] |
| 073:P8-C11 | Physics readings (occupancy, nonlocality, nature-claims) | UNTYPED | none | [INTERPRETIVE] |

### SRC-080 -- Cptp trace norm geometry and quantum dual witnesses

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/080_cptp_trace_norm_geometry_and_quantum_dual_witnesses`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 080:C1 | Lead claim: $\ell^1(E;\mathrm{trace})$ is the obstruction geometry for replica-extensive observers with trace-distance local gauge | CONDITIONAL | none | [PROVEN, CONDITIONAL + finite-dim Hilbert, trace-distance gauge, replica-extensive aggregation] |
| 080:C2 | CPTP monotonicity alone does not fix trace-distance normalization: every positive scalar multiple remains monotone. The finite implementation checks declared channels and exact difference-transport certificates. | FINITE COMPUTATION | `native/src/tower_walk_validator.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/difference_transport_channel.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::every_difference_reaches_every_difference_of_no_larger_trace_norm`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::an_embedding_and_its_cptp_left_inverse_tie_the_scale_across_dimensions` -- non-sufficiency is exactly one free scale: an exact CPTP map sends each declared trace-zero difference to each declared difference of no larger trace norm, so a CPTP-monotone gauge is a nondecreasing function of the trace norm; necessity stays definitional | [INTERPRETIVE / AXIOMATIC] (necessity) + [PROVEN BY COUNTEREXAMPLE] (non-sufficiency) |
| 080:C3 | $V$ = Hermitian trace-zero operators; $\|X\|_{\mathrm{tr}}=\frac12\|X\|_1$ | DEFINITION | n/a -- definitional | [DEFINITION / STANDARD NORMALIZATION] |
| 080:C4 | Theorem 1 — conditional trace-distance selection | CONDITIONAL | none | [PROVEN, CONDITIONAL + unitary invariance + classical total-variation reduction + homogeneity] |
| 080:C5 | Theorem 2(i) — CPTP necessity | UNTYPED | none | [INTERPRETIVE / AXIOMATIC] |
| 080:C6 | Positive rescalings of trace distance retain CPTP monotonicity. For X=Z tensor I_2/2, partial trace increases the Schatten p norm by 2^(1-1/p) for p>1; this family-specific witness does not classify every norm by itself. | FINITE COMPUTATION | `native/src/tower_walk_validator.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/difference_transport_channel.rs`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::schatten_norms_above_one_grow_under_the_partial_trace`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::every_difference_reaches_every_difference_of_no_larger_trace_norm` -- rescaled trace norms are monotone on declared channels; Schatten p = 2..6 and p = infinity grow under Tr_B by exactly 2^(p-1) in p-th powers; no non-proportional CPTP-monotone norm exists (PL-005-2 answered for all norms) | [PROVEN BY COUNTEREXAMPLE] |
| 080:C7 | Broader monotone quantities (relative entropy etc.) | UNTYPED | none | [INTERPRETIVE / STANDARD + citation [7]] |
| 080:C8 | Theorem 3 — global $\ell^1(E;\mathrm{trace})$ | DEFINITION | n/a -- definitional | [PROVEN, CONDITIONAL / PARTLY DEFINITIONAL] |
| 080:C9 | Theorem 4 — quotient invariance of $\Phi_{\mathrm{tr}}$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::the_certified_value_is_a_class_invariant_while_the_raw_mass_is_not` -- on K_{2,3} with qutrit defects the certified value 6 survives a non-diagonal trace-zero coboundary shift and is recomputed by the replayed weighted-l1 optimum after a diagonal one, while the unrepaired edge mass moves 6 -> 12; a coboundary certifies 0 | [PROVEN] |
| 080:C10 | On Hermitian trace-zero inputs with trace-distance norm, the dual norm of a Hermitian observable is its spectral diameter, invariant under adding a scalar identity; it is not generally twice its operator norm. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::the_trace_zero_dual_norm_is_the_spectral_diameter_not_twice_the_operator_norm`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::the_eigenvalue_core_of_the_dual_ball_is_certified_on_every_small_sum_zero_vector` -- matrix level: declared extreme eigenvectors plus the exact ball test give the diameter 5 of a rational 3x3 matrix, attained on the trace-zero unit ball; eigenvalue core: maximizer sign(x)/2 and a transport-plan upper bound on all 85 sum-zero x in {-2..2}^4; twice the operator norm is refuted as the trace-zero dual norm | [PROVEN] (matrix level); eigenvalue core [MECHANIZED] |
| 080:C11 | Trace-zero vertex repairs admit dual observables modulo scalar identities. A valid dual uses operator-ball representatives with scalar divergence, or exactly divergence-free uncentred representatives with bounded spectral diameter. Exact primal/dual equality is checked on the declared packets. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::trace_zero_repairs_need_uncentred_witnesses_on_two_cycles_of_qutrit_defects`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::a_cycle_obstruction_is_the_lightest_weight_times_the_trace_distance_of_the_cycle_sum`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::divergence_free_witnesses_vanish_on_trees_and_pendant_edges` -- the stated duality (d0* M = 0 and spectral diameter at most 1 on each edge, witnesses uncentred) is certified with zero gap on declared packets; the proof's final centred display is false (080:C12, 080:C14) | [PROVEN, finite-dimensional convex duality + S1] |
| 080:C12 | The source restriction to exactly divergence-free witnesses simultaneously centred in the radius-1/2 operator ball is refuted on the K_{2,3} qutrit packet: its best value is 9/2 while the trace-zero-repair optimum is 6. | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::trace_zero_repairs_need_uncentred_witnesses_on_two_cycles_of_qutrit_defects` -- on K_{2,3} with qutrit defects 3E_kk - I, Phi_tr = 6, while every exactly divergence-free witness that is centred, or lies in the operator ball of radius 1/2, reaches at most 9/2; a maximizer must be uncentred (080:C11) | [PROVEN, finite-dimensional] |
| 080:C13 | $W_{\mathrm{tr}}$, $R_{\mathrm{tr}}$ signature components | DEFINITION | n/a -- definitional | [DEFINITION] |
| 080:C14 | The centred, exactly divergence-free dual formula in the source consolidated result is refuted by the 6 versus 9/2 K_{2,3} counterexample. The conditional primal construction and corrected quotient dual are retained separately in C4, C8-C11. | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::trace_zero_repairs_need_uncentred_witnesses_on_two_cycles_of_qutrit_defects` -- the displayed dual form (centred, d0* M = 0, operator norm at most 1/2) gives 9/2 against Phi_tr = 6 on K_{2,3}; the primal statements are 080:C4, C8 and C9, and the correct dual is 080:C11 | [PROVEN, CONDITIONAL on Theorem 1 operational axioms] |
| 080:C15 | Worked replay — one-qubit cycle, $\Phi_{\mathrm{tr}}=1$, witness $M=\frac12 Z$ | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs::the_one_qubit_cycle_replay_has_obstruction_one_with_witness_half_z` -- source row untyped | [WORKED EXAMPLE] |

### SRC-081 -- Trace norm cptp transport audit

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/081_trace_norm_cptp_transport_audit`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 081:QM-081-C1 | **Non-selection firewall:** CPTP-monotonicity of a functional $j$ does **not** imply $j(X)=\tfrac12\|X\|_1$ — from any nonzero CPTP-monotone $j$, $j$ and $2j$ are two distinct CPTP-monotone functionals, so monotonicity cannot pin a unique functional and in particular does not single out the trace-norm shadow | FINITE COMPUTATION | `native/src/tower_walk_validator.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/difference_transport_channel.rs`; `native/tests/tower_walk_registry.rs::cptp_monotonicity_does_not_select_the_trace_distance_normalization`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::the_rescaled_trace_distance_stays_monotone_under_a_strict_contraction`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::every_difference_reaches_every_difference_of_no_larger_trace_norm` -- the rescaling countermodel on declared channels; sharpened: CPTP monotonicity leaves only a nondecreasing reparametrization of the trace norm (one scale for norms) | [PROVEN — Lean-mechanized, non-selection direction] MECHANIZED-PARTIAL ENC-0247 (`QM.cptp_monotone_not_select`, `QM.cptp_monotone_not_select_traceNorm`, `QM.scale_monotone` axiom-free) |
| 081:QM-081-C2 | The §3 counterexample is **non-vacuous**: under a genuine non-increasing contraction (the halving step $x\mapsto x/2$ over $\mathbb N$) both $\mathrm{id}$ and $2\cdot\mathrm{id}$ are CPTP-monotone and distinct | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `omega_engine/crates_rs/omega_lie_theory/src/su_n.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::the_rescaled_trace_distance_stays_monotone_under_a_strict_contraction` -- non-vacuity with a genuine CPTP map instead of the halving step on N: qubit depolarizing noise with p = 1/3 is exactly 2/3 times the identity on the trace-zero space (decided on the Pauli basis), so j and 2j both strictly decrease and differ | [PROVEN — Lean-mechanized] ENC-0247 (`QM.id_cptpMonotone_halving`) |
| 081:QM-081-C3 | The half-trace-norm $D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$ is the **conditionally admitted** operational distinguishing metric under the four imports H1–H4 of §2 — an **admission of a standard result** (Holevo–Helstrom single-shot discrimination), **not** a derivation from first principles or from the CPTP property alone | CONDITIONAL | none | [STANDARD, CONDITIONAL — conditional on imports H1–H4 of §2; Holevo–Helstrom] ENC-0246 (CONDITIONAL) |
| 081:QM-081-C4 | **Trace-norm contracts under CPTP maps** (the data-processing inequality): for any declared CPTP map $\Phi$ and density states $\rho,\sigma$, $\|\Phi(\rho)-\Phi(\sigma)\|_1\le\|\rho-\sigma\|_1$ — the **standard** result, imported, not a new transport theorem | UNTYPED | none | [STANDARD — data-processing inequality; Nielsen–Chuang Ch. 9, Wilde] |
| 081:QM-081-C5 | **Column-stochastic ℓ¹ contraction** (finite classical shadow of C4): a finite column-stochastic kernel $S$ does not increase the ℓ¹ norm, $\|Sx\|_1\le\|x\|_1$; selects no metric, and (with C1) confirms contractivity/CPTP-monotonicity alone does not pin the trace norm | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs::stochastic_kernels_contract_l1_on_signed_vectors` -- every signed x in {-2..2}^3 under three stochastic kernels (strict for two, isometric for the cyclic permutation); worked number (1,-1) -> (0,0); the population shadow of amplitude damping carries diag(Z) to diag(Lambda(Z)); the universal statement stays prose-proved | [PROVEN — Lean-mechanized over $\mathbb Q$] MECHANIZED ENC-1055 (`QM.stochastic_l1_contraction`) |
| 081:QM-081-C6 | **Many** CPTP-monotone distinguishability measures exist (relative entropies, fidelity-based metrics, any positive rescaling of a monotone), not just the trace norm — the breadth that makes the §3 firewall reflect structure | UNTYPED | none | [STANDARD — monotone-metric classification; Petz; Morozova–Chentsov] |
| 081:QM-091-D1 | The four declared imports of §2 (Quantum Interface $M_n(\mathbb C)$; Trace-Distance Axioms; CPTP Compatibility; Edge Additivity) are **definitions / scope fences**, not theorems — the audit's conclusions are conditional on them | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE — the imported interface; conclusions conditional on these] |
| 081:QM-091-N1 | **Strict non-claims:** (1) not a derivation of the Born rule or CPTP dynamics; (2) not a claim that trace distance is the unique metric for operational distinguishability; (3) not a physical assertion about channel authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE ×3 — the "what this does NOT claim" fence] |
| 081:QM-091-N2 | **Scope of the §3 mechanization:** LT-L establishes the non-selection *direction* abstractly (two distinct monotone functionals); it does **not** mechanize the full analytic breadth claim that infinitely many unitarily-invariant norms / relative entropies are CPTP-monotone — that broader statement remains `[STANDARD]` (Morozova–Chentsov / Petz) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — mechanization scope; breadth half stays STANDARD, necessity half stays axiomatic per ENC-0247] |

### SRC-082 -- Channels as stochastic kernels and the cptp lift

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/082_channels_as_stochastic_kernels_and_the_cptp_lift`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 082:QM-082-C1 | Carrier = finite outcome distributions (rung-3 diagonal densities) | DEFINITION | n/a -- definitional | [DEFINITION] |
| 082:QM-082-C2 | Classical channel = stochastic kernel $K\ge0$, unit column sums | DEFINITION | n/a -- definitional | [DEFINITION] |
| 082:QM-082-C3 | ZeroRel: identity kernel fixes the simplex; kernels equal iff equal on simplex | DEFINITION | n/a -- definitional | [DEFINITION] |
| 082:QM-082-C4 | **Theorem:** (i) $K$ preserves states; (ii) $K\circ L$ stochastic (channels compose, monoid); (iii) CPTP ($\sum A_k^\dagger A_k=I$) induces a column-stochastic **output-diagonal population shadow** $K$ — does NOT preserve diagonality (may create output coherences) and does NOT determine the channel | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs`; `native/src/campaigns/residual_density_calculus.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/channels_as_stochastic_kernels.rs::stochastic_kernels_carry_distributions_to_distributions_and_compose`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/channels_as_stochastic_kernels.rs::the_population_shadow_of_a_trace_preserving_kraus_family_is_stochastic`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/channels_as_stochastic_kernels.rs::the_shadow_neither_preserves_diagonality_nor_determines_the_channel` -- (i), (ii) on declared kernels; (iii) the shadow of five declared channels is the Choi diagonal, row stochastic, and their action on basis states; a rotation creates coherence 12/25 from a diagonal input, output populations (1, 0) differ from K applied to input populations (337/625, 288/625), and identity and dephasing share the identity kernel | [PROVEN, MECHANIZED] — ENC-1127 (MECHANIZED); [index:index:StochasticChannel.lean](publication_sources.md#historical-lean-index) |
| 082:QM-082-C5 | Worked example: bit-flip kernel preserves $(3/4,1/4)\to(1/4,3/4)$, $K\circ K=I$; CPTP $X\rho X$ induces it | UNTYPED | none | [WORKED EXAMPLE] |
| 082:QM-082-C6 | **CP / coherence transport is the non-forced lift** — not implied by the classical kernel | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/channels_as_stochastic_kernels.rs::a_positive_map_that_is_not_completely_positive_shares_the_identity_kernel`; `omega_engine/crates_rs/tests/omega_quantum_physics/channels/channels_as_stochastic_kernels.rs::every_stochastic_kernel_has_a_classical_completely_positive_lift` -- the transpose map is trace preserving, positive on the declared states and has the identity kernel, yet its Choi matrix is the swap and the partial transpose of the Bell state has the negative direction (0, 1, -1, 0); every stochastic kernel does have a CPTP lift (diagonal Choi matrix), so the lift exists but is not forced | [SCOPE FENCE] |
| 082:QM-082-C7 | Induced stochastic kernel is basis-relative | UNTYPED | none | [INTERPRETIVE] |
| 082:QM-082-C8 | Kraus/Choi/Stinespring are certified-transport equivalents (CODA-MUR-Q pentagon) | UNTYPED | none | [INTERPRETIVE] |
| 082:QM-082-C9 | NOT a CPTP-as-ontology derivation; CP not forced; **CPTP monotonicity alone does not uniquely select the trace-norm gauge** (pub-005) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 082:QM-082-C10 | Green/red firewall; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 082:QM-082-C11 | Comparison: stochastic matrices, data-processing/CPTP monotonicity, pub-005 | UNTYPED | none | [INTERPRETIVE] |

### SRC-090 -- Interpretations as authority shadows

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/090_interpretations_as_authority_shadows`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 090:QM-090-C1 | Contextual obstruction signature: locally-closed sections leave nonzero survivor classes ($\Phi_Q([x])>0$, $\Gamma_Q([x])=0$) | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::readings_that_keep_every_packet_number_cannot_be_told_apart`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::the_survivor_signature_occurs_on_a_real_graph_cycle_with_no_hilbert_space` -- the signature is omega_functional's ClosedResidual class | [DEFINITION] |
| 090:QM-090-C2 | A quantum realization *may* provide a finite authority calculus for non-classically-gluable observer residuals | OPEN | none | [CONJECTURE] |
| 090:QM-090-C3 | Contextual obstruction alone does **not** select QM (reconstruction open) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `native/src/campaigns/contextuality_obstruction.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::the_survivor_signature_occurs_on_a_real_graph_cycle_with_no_hilbert_space`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::contextuality_on_real_rays_does_not_select_complex_hilbert_space` -- countermodels: the signature on a real graph cycle with no Hilbert space; Kochen-Specker contextuality on integer rays whose carrier fails local tomography; the reconstruction question stays open (C4) | [OPEN] |
| 090:QM-090-C4 | The five conditions (finite contexts / overlap / no global repair / probabilistic pairing / no-signalling) yield a contextual finite packet theory, with QM **a** known realization (not proven-unique) | OPEN | none | [OPEN] (target, not result) |
| 090:QM-090-C5 | If non-QM contextual packet theories satisfy the five conditions, obstruction alone does not derive QM and extra transport $\chi_F$ is required | OPEN | none | [INTERPRETIVE / OPEN] |
| 090:QM-090-C6 | Interpretations = different narratives over the same finite packet shadow | UNTYPED | none | [INTERPRETIVE] |
| 090:QM-090-C7 | Sharp criterion: an interpretation is incorrect *solely* when it makes a **packet-distinguishable** false claim | DEFINITION | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::distinguishability_is_relative_to_the_declared_observer_packet` -- decided on a declared finite spanning family of observables | [DEFINITION / FALSIFIABILITY] |
| 090:QM-090-C8 | Per-interpretation classifier table (Copenhagen / Many-worlds / Bohm / QBism / objective collapse / relational QM) — each a shadow unless it adds packet content; **no row confers authority** | UNTYPED | none | [INTERPRETIVE] |
| 090:QM-090-C9 | **Authority firewall:** $\mathrm{StructureDerived}(x)\not\Rightarrow\mathrm{IsAuth}(x)$ — the one formally-secured claim; *applied*, not re-proved | SCOPE FENCE | `omega_engine/crates_rs/omega_types/src/authority.rs::is_auth_decides_true_only_when_all_seven_guards_hold`; `omega_engine/crates_rs/omega_types/src/authority.rs::terminal_needs_a_witness_to_become_authority`; `omega_engine/crates_rs/omega_types/src/authority.rs::f13_bridge_requires_is_auth_token`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs::the_worked_instance_fixes_phi1_from_the_structure_alone`; `native/tests/certified_authority_fence.rs::no_carrier_in_this_crate_can_reach_certified_authority` -- IsAuth needs all seven guards and a descent witness; a certified Phi1 fixes only the residual mass and its certificate carries no authority field; CertifiedAuthority is not nameable in omega_quantum_physics | [STANDARD — ENC-1063, MECHANIZED, axiom-free] |
| 090:QM-090-C10 | $\Phi_Q([x])>0 \not\Rightarrow \mathsf{LicensedLift}$; classical-gluing-failure $\not\Rightarrow$ complex Hilbert QM (non-implications) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `native/src/campaigns/contextuality_obstruction.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::the_survivor_signature_occurs_on_a_real_graph_cycle_with_no_hilbert_space`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::contextuality_on_real_rays_does_not_select_complex_hilbert_space`; `native/tests/tower_walk_registry.rs::the_ledger_is_refused_when_any_antecedent_is_absent` -- (a) Open_comm computed true with another antecedent missing emits no lift ledger (QM_001); (b) countermodels as for C3 | [PROVEN, CONDITIONAL — on the QM_006 / ENC-1063 framework] |
| 090:QM-090-C11 | A quantum interface lift is forceable only relative to a declared registry + replay protocol (the five boxed antecedents) | CONDITIONAL | none | [PROVEN, CONDITIONAL — registry-relative; ENC-1075 / O022] |
| 090:QM-090-C12 | Result O022 closes this condition relative to the seven-row registry; does **not** establish universal uniqueness or quantum origin | SCOPE FENCE | n/a -- a fence, not an empirical claim | [PROVEN, CONDITIONAL — registry-relative; ENC-1075] + [SCOPE FENCE] |
| 090:QM-090-C13 | Worked example: one survivor packet ($\Phi_Q=1,\Gamma_Q=0$); Reading A packet-indistinguishable (no adjudication, no authority), Reading B packet-distinguishable ($\Phi_Q\to0.9$, adjudicable by replay, still no authority) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::readings_that_keep_every_packet_number_cannot_be_told_apart`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::a_reading_that_moves_a_packet_number_is_adjudicated_by_replay` -- Phi_Q = 0.9 becomes the certified value 9/10 of the decayed residual; a certificate claiming 9/10 for the actual packet is refused | [WORKED EXAMPLE] |
| 090:QM-090-C14 | Level Q boundary: terminalizes only declared finite operational claims; routes representation/state/measurement/observer surplus to Level Q as quarantined frontier probes (not authority terminals) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 090:QM-090-C15 | "What this paper does not claim" box: no QM derivation, no interpretation proven true/false, no authority granted, no universal uniqueness, no ontology promotion | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |

### SRC-091 -- Deutsch everett wolfram promotion error

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/091_deutsch_everett_wolfram_promotion_error`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 091:QM-091-C1a | Bare non-implication `StructureDerived(F,c) ⇏ IsAuth(t)` (structure-derivation does not by itself mint authority). | SCOPE FENCE | `omega_engine/crates_rs/omega_types/src/authority.rs::is_auth_decides_true_only_when_all_seven_guards_hold`; `omega_engine/crates_rs/omega_types/src/authority.rs::terminal_needs_a_witness_to_become_authority`; `omega_engine/crates_rs/omega_types/src/authority.rs::f13_bridge_requires_is_auth_token`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs::the_worked_instance_fixes_phi1_from_the_structure_alone`; `native/tests/certified_authority_fence.rs::no_carrier_in_this_crate_can_reach_certified_authority` -- IsAuth needs all seven guards and a descent witness; a certified Phi1 fixes only the residual mass and its certificate carries no authority field; CertifiedAuthority is not nameable in omega_quantum_physics | **[PROVEN, MECHANIZED — axiom-free]** — [index:index:PossibilityBoundaries.lean](publication_sources.md#historical-lean-index) (`structure_not_auth`, `not_structureDerived_implies_isAuth`), a genuine countermodel |
| 091:QM-091-C1b | Stronger: no constructor `promote: FormalModel → AuthorityTerminal` that skips the packet; authority factors **only** as declare→packet→`Π♯`. | OPEN | none | **[PROSE / OPEN]** — NOT mechanized (LT-A factorization target); the `AuthorityNonPromotion.lean` lemma is vacuously hypothesis-gated and does not establish it |
| 091:QM-091-C2 | The three types `FormalModel`, `PhysicalRealizationPacket`, `AuthorityTerminal` are distinct. | DEFINITION | n/a -- definitional | [DEFINITION] |
| 091:QM-091-C3 | The four-row promotion-error table (Deutsch / Everett–DeWitt / Wolfram / modal "God-proofs") each reads `formal coherence ⊬ world authority`. | UNTYPED | none | [INTERPRETIVE] (classification of the shared gap) |
| 091:QM-091-C4 | **Worked instance:** on $C^0=\mathbb R^2,C^1=\mathbb R,d_0=(1,-1),\omega=(1,1)$, the structure fixes $\Phi_1$ but fixes **no** packet field — the promotion error in miniature. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs::the_worked_instance_fixes_phi1_from_the_structure_alone`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs::the_ledger_transposition_of_the_instance_is_malformed` -- the body's data C^0 = Q, C^1 = Q^2 over Q gives Phi1 = 1 and a certificate holding structure only; the ledger's transposed data is refused | [WORKED EXAMPLE] |
| 091:QM-091-C5 | **Deutsch:** CTD is a high-level physical principle and does not by itself supply the scalable-physical-QC repair-capacity packet; possible-task language is not a repair-capacity certificate. | UNTYPED | none | [INTERPRETIVE / scoped — argued, defeasible] |
| 091:QM-091-C6 | Deutsch is **right** that QC is formally possible in the quantum model; that admissibility is not physical authority. (Credit, not refutation.) | UNTYPED | none | [INTERPRETIVE / fairness credit] |
| 091:QM-091-C7 | The conditional physical no-go (PO-QC-T4) is itself conditional; its antecedent is the open Tier-3 burden. | OPEN | none | [OPEN] (antecedent open) |
| 091:QM-091-C8 | **Everett–DeWitt:** a unitary branch *representation* does not construct ontology/authority without a branch-observable packet + terminal evidence. | UNTYPED | none | [INTERPRETIVE / scoped — argued, defeasible] |
| 091:QM-091-C9 | Per QM_090, an interpretation is incorrect *only* when it makes a packet-distinguishable false claim; absent that, branch ontology is an upper-layer representation shadow. | DECLARED | n/a -- declared/imported input | [INTERPRETIVE] (imports QM_090 rule) |
| 091:QM-091-C10 | **Wolfram:** rule generativity does not imply world authority / explanatory closure without a finite-descent terminalizer that selects world-authoritative claims and rejects non-world rules. | UNTYPED | none | [INTERPRETIVE / scoped — argued, defeasible] |
| 091:QM-091-C11 | Wolfram/ruliad internal mathematics is **out of scope** (Master Index Red-11); this section is admissible **only** as the strict non-implication, never as "Wolfram refuted." | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 091:QM-091-C12 | Fairness ledger: each program genuinely supplies real structure (universality principle + real threshold theorems; parsimonious collapse-free unitary account; generative substrate with pattern richness); each lacks the packet for authority/ontology. | UNTYPED | none | [INTERPRETIVE / fairness credit] |
| 091:QM-091-C13 | Threshold theorems are read as **real conditional repair-capacity certificates under declared hypotheses** (credited, not denied). | UNTYPED | none | [STANDARD — threshold/fault-tolerance theorems; Shor 1996 / Aharonov–Ben-Or 1997 / Kitaev 1997, cited in §1.2] |
| 091:QM-091-C14 | A *missing* packet does not prove impossibility; it means the claim is **unterminated under this evidence standard**. | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 091:QM-091-C15 | Strict non-claims: NOT "QC impossible", NOT "Deutsch/Everett/Wolfram refuted", NOT "unitary formalism inconsistent", NOT "experiment fake / threshold refuted", NOT "GTLA derives QM/Born/any no-go". | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 091:QM-091-C16 | Each program **defeats** this critique by supplying the named terminalizing packet (Deutsch: scale-bounded packet; Everett: packet-distinguishable ontology; Wolfram: world-selecting terminalizer). | OPEN | none | [OPEN] (defeat conditions, per program) |

### SRC-092 -- Qm typed authority boundary suite

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/092_qm_typed_authority_boundary_suite`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 092:QM-092-C1 | `StructureDerived(x) ⊬ IsAuth(x)`; authority requires `TerminalizerEvidence` (ANP-001) | SCOPE FENCE | `omega_engine/crates_rs/omega_types/src/authority.rs::is_auth_decides_true_only_when_all_seven_guards_hold`; `omega_engine/crates_rs/omega_types/src/authority.rs::terminal_needs_a_witness_to_become_authority`; `omega_engine/crates_rs/omega_types/src/authority.rs::f13_bridge_requires_is_auth_token`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs::the_worked_instance_fixes_phi1_from_the_structure_alone`; `native/tests/certified_authority_fence.rs::no_carrier_in_this_crate_can_reach_certified_authority` -- IsAuth needs all seven guards and a descent witness; a certified Phi1 fixes only the residual mass and its certificate carries no authority field; CertifiedAuthority is not nameable in omega_quantum_physics | [PROVEN] |
| 092:QM-092-C2 | Four terminal constructors pairwise disjoint; `classify_unique` (TERM-DISJ-001) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::the_trichotomy_matches_image_membership_and_closure_on_every_box_cochain`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::evidence_from_different_residuals_is_refused_rather_than_classified` -- omega_functional's TrichotomyOutcome: three classes and a refusal, exactly one per input, exhaustively on 297 declared cochains; disjointness itself is a property of the enum | [PROVEN] (decidable classifier) |
| 092:QM-092-C3 | `[ω]≠0 in C¹/im(d⁰) ⇒ ω∉im(d⁰)` (PROJ-QUOT-001) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::the_trichotomy_matches_image_membership_and_closure_on_every_box_cochain`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::enlarging_the_repair_image_never_strands_more_defects` -- Phi1 = 0 exactly on im d0, decided independently by omega_linear_algebra row reduction with a replayed potential | [PROVEN] (quotient identity) |
| 092:QM-092-C4 | `B⊆B' ⇒ stranded-defect count non-increasing` (REPAIR-MONO-001) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::enlarging_the_repair_image_never_strands_more_defects` -- nested repair supports on the unfilled triangle strand 26, 24, 20, 20 cochains of {-1,0,1}^3; Phi1 is also pointwise non-increasing | [PROVEN] |
| 092:QM-092-C5 | Missing required field `⇒ verify = inr(Refusal)`; refusal ≠ authority (SCHEMA-REFUSE-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] |
| 092:QM-092-C6 | Finite cochain trichotomy: total + exclusive (TRI-001) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::the_trichotomy_matches_image_membership_and_closure_on_every_box_cochain` -- total, exclusive and equal to the image/closure characterization on 297 cochains of three declared complexes | [PROVEN] (decidable classifier) |
| 092:QM-092-C7 | `lsum(l)·y = lsum(map(·y,l))`; coboundary trivial holonomy; `im d⁰ ⊆ ker d¹` (PATHSUM-CORE-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (algebraic) |
| 092:QM-092-C8 | `½‖·‖₁`-ball = greatest trace-zero ℓ¹-bounded set (TRACE-ZERO-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (extremal lemma) |
| 092:QM-092-C9 | Finite normalization redundancy under row-sparsity; Hilbert lift conditional (BORN-REDUND-001) | CONDITIONAL | none | [PROVEN, CONDITIONAL + row-sparsity/LGGR for the redundancy; Hilbert lift on strictly stronger H] |
| 092:QM-092-C10 | CPTP-monotone `⊬` trace-norm selection (`j`, `2j` both monotone) (TRACE-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:QM-092-C11 | Column-stochastic `S` contracts ℓ¹ over ℚ (STOCH-L1-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (contractivity) |
| 092:QM-092-C12 | O024 compat `⊬` unique Born; amplitude `⊬` probability (BORN-PAIR-001, LT-K/LT-Q) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:QM-092-C13 | Trace cyclicity `⇒ d¹_Q d⁰_Q = 0`; Born **invariance** not selection (BORN-CANCEL-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (algebraic) |
| 092:QM-092-C14 | `triQ` decidable; unique terminal per M₂ packet; refusal never assigned (M2-TRI-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (decidable classifier) |
| 092:QM-092-C15 | `pathsum_extend_right`; `transfer_replay_2slice` (PATHSUM-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (algebraic + replay) |
| 092:QM-092-C16 | Finite history replay total/deterministic/cons (FEYNMAN-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (replay fact) |
| 092:QM-092-C17 | Ungraded 3:1 overcount, `decide` (PATHSUM-002) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (counterexample) |
| 092:QM-092-C18 | `MinimalInterface(R,F,w) ⊬ UniversalMinimalInterface(F,w)`; witness `[5,7]` (REG-MIN-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:QM-092-C19 | `LiftTrigger ⊬ LicensedLift` (LIFT-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:QM-092-C20 | `Φ₁` scalar ≠ `R_Λ` object; `phi1_eq_banachShadow` scalar equality only (COFIBER-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (type separation) |
| 092:QM-092-C21 | `FiniteShadow ∧ ¬Certificate ⇒ OracleNeeded` (CONTINUUM-001, LT-S) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:QM-092-C22 | `PossibleTask ⊬ QCRealizationPacket` (DEU-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:QM-092-C23 | `BranchRepresentation ⊬ OntologyTerminal` (EVE-001) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::one_global_state_has_two_relative_state_decompositions_with_orthonormal_records`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::a_coherent_state_and_its_branch_mixture_share_every_local_statistic` -- mathematical core only: the global state does not determine its branch decomposition; no ontology predicate is computed | [PROVEN] (typed non-impl) |
| 092:QM-092-C24 | `RuleGeneratesPatterns ⊬ WorldAuthority` (WOL-001) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN] (typed non-impl) |
| 092:GOMC-01 | Diagnostic uniqueness `⊬` Authority; nonfaithful ⇒ global red | DEFINITION | n/a -- definitional | [DEFINITION] + [PROVEN] |
| 092:GOMC-02 | Authority terminal `⊬` diagnostic derivation | DEFINITION | n/a -- definitional | [DEFINITION] + [PROVEN] |
| 092:GOMC-03…13 (+08A/09A/11A/12A) | Representation-layer firewall extension (LGGR, observer nonfaithfulness, trace/channel/search firewalls, Born-pairing & coherence-license boundaries, finite-QM hosting, reconstruction obstruction, branch-search firewall) | CONDITIONAL | none | [PROVEN, CONDITIONAL + declared residual-mass rule / representation carrier / finite-descent gate] |
| 092:GOMC-03 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-04 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-05 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-06 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-07 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-08 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-08A | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-09 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-09A | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-10 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-11 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-11A | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-12 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-12A | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:GOMC-13 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C01 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C02 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C03 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C04 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C05 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C06 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C07 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C08 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |
| 092:QM-092-C09 | Body claim-shaped ID registered for bijection packaging only; OPEN; not upgraded | OPEN | none | OPEN . packaging |

### SRC-093 -- From q to gtfoc finite descent of quantum structure

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/093_from_q_to_gtfoc_finite_descent_of_quantum_structure`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 093:QM-093-C1 | The tower neither derives ontology nor forces a quantum interface; it audits declared imports through bounded, mixed-strength checks | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / INTERPRETIVE — corrected core doctrine] |
| 093:QM-093-C2 | Tier-1: each tower layer checks a declared condition on an imported interface | UNTYPED | none | [MIXED EVIDENCE — each bounded result retains the status of its owning `paper:qm092` entry; no layer universally selects quantum structure] |
| 093:QM-093-C3 | Tier-2: the complex-Hilbert CPTP row satisfies the declared audit conditions and is minimal within the frozen O022 registry | CONDITIONAL | none | [PROVEN, CONDITIONAL — registry-relative to the declared seven-row registry, not universal selection] ENC-1075 |
| 093:QM-093-C4 | Tier-3: QM is *uniquely* selected — no other interface satisfies the relevant conditions | OPEN | none | [OPEN — no universal registry or exhaustive multi-interface ledger is closed] |
| 093:QM-093-C5 | Tier-4: the bounded audits constitute an *ontological derivation* of QM | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — REFUSED; passing declared checks does not derive ontology] ENC-1063 |
| 093:QM-093-C6 | The descent chain has eight levels Q→CODA-CS→CODA-A→CODA-OR→CODA-MUR→GTLA→CODA-FDA→CODA-FOC, each recording or checking one declared condition | DEFINITION | n/a -- definitional | [DEFINITION — the descent map] |
| 093:QM-093-C7 | Q ($\Omega_Q$) is the continuum frontier (not a tower layer); it carries complex Hilbert / unitaries / $\mathcal B(\mathcal H)$ / density operators / Born; these are **imports** | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION + SCOPE FENCE — Q is quarantined; $\mathsf{OriginDerived}(\mathcal F_Q)$ REFUSED] ENC-1063 |
| 093:QM-093-C8 | CODA-CS establishes $\ell^1$ contraction for the declared column-stochastic finite shadow (STOCH-L1-001 / LT-M) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN — verified Lean `QM.stochastic_l1_contraction`, over $\mathbb Q$; selects no metric or quantum interface and mints no authority] MECHANIZED ENC-1055 (Lean [index:index:StochasticL1.lean](publication_sources.md#historical-lean-index); aliases `paper:005`/`paper:O025`) |
| 093:QM-093-C9 | CODA-A establishes the finite path-sum identity for declared finite histories and coefficients (PATHSUM-001 / LT-N) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN — no continuum or physical selector follows] MECHANIZED ENC-1072 (PATHSUM-001 / FEYNMAN-001) |
| 093:QM-093-C10 | CODA-OR audits Born-*compatible* pairings within the declared O024 seven-row registry; trace pairing is the row passing all seven registered tests | CONDITIONAL | none | [PROVEN, CONDITIONAL — registry-relative; the machine-checked companion is the *non-selection* direction O024 $\not\vdash$ unique Born] MECHANIZED ENC-1070 (BORN-PAIR-001 / LT-K / LT-Q) |
| 093:QM-093-C11 | CODA-MUR checks declared CPTP transport coherence (KCS pentagon $\chi_Q^{KCS}$) but does **not** select trace-norm geometry | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [MIXED EVIDENCE — the negative direction CPTP-monotone $\not\Rightarrow$ trace norm (LT-L / TRACE-001) is secured ENC-0247 (INTERPRETIVE / Lean MECHANIZED-PARTIAL, `TraceNonSelect.lean`); the pentagon certificate is proved-prose + executable and its Lean mechanization remains PL-QM019-1/PL-QM020-1] |
| 093:QM-093-C12 | GTLA establishes authority non-promotion: $\mathsf{StructureDerived}(\mathcal F,c)\not\Rightarrow\mathsf{IsAuth}(t)$ (ANP-001 / LT-A) | SCOPE FENCE | `omega_engine/crates_rs/omega_types/src/authority.rs::is_auth_decides_true_only_when_all_seven_guards_hold`; `omega_engine/crates_rs/omega_types/src/authority.rs::terminal_needs_a_witness_to_become_authority`; `omega_engine/crates_rs/omega_types/src/authority.rs::f13_bridge_requires_is_auth_token`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs::the_worked_instance_fixes_phi1_from_the_structure_alone`; `native/tests/certified_authority_fence.rs::no_carrier_in_this_crate_can_reach_certified_authority` -- IsAuth needs all seven guards and a descent witness; a certified Phi1 fixes only the residual mass and its certificate carries no authority field; CertifiedAuthority is not nameable in omega_quantum_physics; the Lean LT-A module is not in this repository | [PROVEN] MECHANIZED ENC-1063 (`paper:qm092:ANP-001`) — *not* the published-028 `PaperAF004.lean`/ENC-0562 witness |
| 093:QM-093-C13 | CODA-FDA checks terminal-policy receipts; exact/scoped routes remain non-authoritative, and any promotion is an external authenticated human decision | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DEFINITION / SCOPE FENCE] historical class disjointness ENC-1064; firewall ENC-1063 |
| 093:QM-093-C14 | CODA-FOC equips every admitted packet with a 3-term cochain complex $C_Q^0\to C_Q^1\to C_Q^2$ with $\Phi_Q,\Gamma_Q$, classifying diagnostics as `ExactClass`, `ClosedResidual`, or `ActiveClosureFailure` | DEFINITION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs::the_trichotomy_matches_image_membership_and_closure_on_every_box_cochain` -- classes decided by omega_functional | [DEFINITION — diagnostic layer; trichotomy proved-general ENC-1068. Historical Exact/Survivor/Open and `ExactRepair` spellings are decode-only evidence and do not directly construct current terminals] MECHANIZED ENC-1068 (TRI-001) |
| 093:QM-093-C15 | Classical gluing fails at CODA-FOC: a quantum interface has $\Phi_Q>0$ for contextual observables (finite-tower analog of Abramsky–Brandenburger contextuality) | FINITE COMPUTATION | `native/src/campaigns/contextuality_obstruction.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/quantum_interface_descent_audit.rs::classical_gluing_fails_for_the_cabello_rays_and_holds_for_the_product_control` -- a nonzero Z_2 class for the Cabello rays, confirmed by all 2^18 parity assignments; no l1 magnitude Phi_Q is evaluated | [PROVEN — packet-specific; the trichotomy classifier is general] |
| 093:QM-093-C16 | The cochain identity $d_Q^1 d_Q^0 = 0$ holds for $M_2$ packets (PO-D19b): Born/trace invariance under exact unitary gauge repair, by trace cyclicity | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN — packet-specific] MECHANIZED ENC-1073 (BORN-CANCEL-001 / LT-J) |
| 093:QM-093-C17 | "The Born rule is the face of the obstruction complex at $C_Q^2$" — it is a defect term, not a repair term | DEFINITION | n/a -- definitional | [DEFINITION / INTERPRETIVE — role description, not an origin derivation; explicitly fenced in §15.5] |
| 093:QM-093-C18 | Survival Theorem: $\mathsf{Imported}(\mathcal F_Q)\wedge\mathsf{VerifiedFiniteReplay}(P_Q)\wedge\mathsf{SealedReplayTerminalizes}(P_Q)\Rightarrow\mathsf{SurvivesDescent}(\mathcal F_Q\mid P_Q)$, with six survival conditions (1–2 definitional; 3–5 from backing kernels — condition 3 enforces *quotient-confinement* by consuming its confined-change hypothesis; 6 is a non-authoritative checked evidence-route antecedent using a historical/local theorem name, reads $P_Q.\mathsf{sealedTag}$, and **can fail**); explicitly not $\mathsf{OriginDerived}$ ($\equiv \mathsf{originFlag}=\mathsf{true}$, an independent inhabitable marker) | REFUSAL | n/a -- a typed refusal | [PROVEN, CONDITIONAL + sealed-$\Pi^\sharp$ replay] — MECHANIZED (assembled implication) [index:index:SurvivalTheorem.lean](publication_sources.md#historical-lean-index) (axiom-free; `survival_under_finite_descent`). Condition 6 is genuinely consumed: `sealed_can_fail` exhibits a packet whose $\Pi^\sharp$ readout is $\mathsf{refusal}$ (antecedent false), so the implication is a real conditional, not a tautology. Firewall is a **real** separation: `survival_does_not_mint_origin` / `no_survival_to_origin` separate two inhabitable predicates (the canonical surviving pair has $\mathsf{originFlag}=\mathsf{false}$, while `origin_is_inhabitable` exhibits an interface with $\mathsf{originFlag}=\mathsf{true}$). PL-QM005-2 (external sealed $\Pi^\sharp$) remains a **real external antecedent**, NOT discharged — the unconditional form is still open |
| 093:QM-093-C19 | O022 registry audit: six declared weaker candidates fail/refuse; complex-Hilbert-CPTP resolves; $\mathsf{MinimalInterface}_{R_{O022}}$ holds **relative to the declared registry only** | CONDITIONAL | none | [PROVEN, CONDITIONAL — registry-relative; not universal, not origin] MECHANIZED ENC-1075 (REG-MIN-001 / O022) |
| 093:QM-093-C20 | Real-Hilbert rebit fails local tomography (exact $\mathbb Q$-rank $D_{\text{prod}}=9\neq D_{12}=10$) — the concrete GPT discriminant | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/quantum_interface_descent_audit.rs::the_rebit_pair_fails_local_tomography_by_an_exact_rank`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs::contextuality_on_real_rays_does_not_select_complex_hilbert_space` -- product-effect rank 9 < 10 with an explicit unseen direction; the complex pair spans 16 | [STANDARD + Paper 01 Result 010 / Masanes–Müller-style local-tomography] [WORKED EXAMPLE] |
| 093:QM-093-C21 | The descent describes quantum *structure*; interpretations (Everett/Wolfram/Deutsch) are a separate authority-promotion question | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / INTERPRETIVE] DEU/EVE/WOL firewall ENC-1079 |
| 093:QM-093-C22 | §15 non-claims: not derived-from-CODA-FOC-alone, not unique-theory-of-nature, not physical-authority-here, interpretations not resolved, Born not derived, complex carrier not universally selected (only minimal-resolving in O022) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] ENC-1063 |
| 093:QM-093-C23 | Falsifiability: fails if any descent step is satisfied by a non-quantum interface (classical carrier passing CODA-CS $\ell^1$; real-Hilbert passing CODA-OR Born compatibility) | UNTYPED | none | [FALSIFIABILITY] |

### SRC-094 -- Everettian relative state contact

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/094_everettian_relative_state_contact`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 094:QCE-C1 | The reduced-state formula contains record-overlap-weighted off-diagonal terms. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::the_relative_state_formula_is_the_partial_trace_and_carries_record_overlaps` -- checked against an independent partial trace; carrier, factorization and records are declared inputs | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C2 | Orthogonal records make the reduced system state exactly diagonal with weights `\|c_i\|^2`. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::orthonormal_records_make_the_reduced_state_its_diagonal_shadow` | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C3 | `Phi_off` bounds the expectation difference for every system operator of norm at most one. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::off_diagonal_mass_bounds_every_declared_contraction_and_is_attained`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::non_contractions_and_irrational_off_diagonal_mass_are_refused` -- \ | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C4 | Equal local L1 shadows can hide globally distinguishable coherent states. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::equal_local_shadows_hide_a_globally_distinguishable_phase` -- (1 + cos phi)/2 evaluated as (1 + Re u)/2 at five unit Gaussian rationals | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C5 | A coherent pure state and an incoherent mixture can have the same reduced diagonal. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::a_coherent_state_and_its_branch_mixture_share_every_local_statistic` | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C6 | Squared-norm mass is conserved under the declared orthonormal isometric refinement. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::isometric_refinement_conserves_branch_weight_and_branch_counting_does_not` -- two cuts; non-isometric amplitudes refused; branch-label counting is not refinement invariant | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C7 | Every U(1) connection on a pure finite branch tree is gauge-trivial. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::every_connection_on_a_branch_tree_is_gauge_trivial` -- computed by QM_063's TreeGaugeFixing | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C8 | Relative holonomy can govern coherent recombination around a history diamond. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::relative_holonomy_on_a_diamond_is_gauge_invariant_and_governs_recombination` -- computed by QM_063's CoherentPathFamily and relative_loop | `[PROVEN, CONDITIONAL]` |
| 094:QCE-C9 | Holonomy alone selects a preferred branch basis or world decomposition. | REFUSAL | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::one_global_state_has_two_relative_state_decompositions_with_orthonormal_records`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::every_connection_on_a_branch_tree_is_gauge_trivial` -- refusal backed by a countermodel: one state, two orthonormal-record decompositions, on a branch tree where every connection is gauge trivial | `[NoRule / Refused from current carrier]` |
| 094:QCE-C10 | Reduced-state diagonalization alone does not entail global physical collapse. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::a_coherent_state_and_its_branch_mixture_share_every_local_statistic`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::equal_local_shadows_hide_a_globally_distinguishable_phase` -- countermodel: the same diagonal reduced state from a pure recoherable state and from its branch mixture | `[Refuted by finite counterexample]` |
| 094:QCE-C11 | Relative-state representation entails many-worlds ontology. | REFUSAL | `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs::one_global_state_has_two_relative_state_decompositions_with_orthonormal_records` -- refusal backed by a countermodel: the expansion terms are not determined by the state | `[REFUSED unsupported promotion]` |
| 094:QCE-C12 | Normalized branch weights alone derive Everettian probability. | OPEN | none | finite probability yes; chance interpretation `[OpenObstruction]` |

### SRC-095 -- Copenhagen as authority shadow

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/095_copenhagen_as_authority_shadow`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 095:QM_095-C0 | Band slot reserved | DEFINITION | n/a -- definitional | [DEFINITION] . stub |

### SRC-101 -- Threshold theorems as repair capacity certificates

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/101_threshold_theorems_as_repair_capacity_certificates`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 101:QM-101-C1 | A threshold theorem is the strongest existing *pro-QC* answer to the Show-the-Packet demand | UNTYPED | none | [INTERPRETIVE / DOCTRINE] |
| 101:QM-101-C2 | Boxed implication: (declared threshold hyps hold) ∧ (`p_pair → 0`) ⇒ ¬ConditionalNoGo(packet) | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_threshold_reading_returns_survival_no_go_or_undecided`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::below_threshold_the_recurrence_never_fires_and_above_it_fires_only_past_the_slack`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_least_suppressing_distance_is_strictly_below_the_threshold` -- with the threshold mapping lambda = p, mu = p_th and a declared slack, p < p_th gives a negative gap, the recurrence forces nothing, and the least distance with p_pair < tau is returned; decided on 84 declared cases; H(Theta) stays imported, so the row stays conditional | [PROVEN, CONDITIONAL + declared threshold hyps + `p_pair → 0`] |
| 101:QM-101-C3 | A threshold theorem populates every repair-capacity packet field + yields a logical-pairing bound | DEFINITION | n/a -- definitional | [DEFINITION / CONSTRUCTION] (THR-001 mapping — true by how the packet is defined) |
| 101:QM-101-C4 | If declared hyps hold at target workload and `p_pair → 0`, the projection-obstruction conditional no-go does not follow inside that packet | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_threshold_reading_returns_survival_no_go_or_undecided`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::below_threshold_the_recurrence_never_fires_and_above_it_fires_only_past_the_slack`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_least_suppressing_distance_is_strictly_below_the_threshold` -- with the threshold mapping lambda = p, mu = p_th and a declared slack, p < p_th gives a negative gap, the recurrence forces nothing, and the least distance with p_pair < tau is returned; decided on 84 declared cases; H(Theta) stays imported, so the row stays conditional | [PROVEN, CONDITIONAL + H(Theta) + `p_pair → 0`] |
| 101:QM-101-C5 | Physical scalability is thereby *established* for any real device | SCOPE FENCE | n/a -- a fence, not an empirical claim | **NOT claimed** [SCOPE FENCE] |
| 101:QM-101-C6 | The threshold theorem(s) (Aharonov–Ben-Or, Knill–Laflamme–Zurek, Kitaev) | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [STANDARD + citation] (imported, not re-proved) |
| 101:QM-101-C7 | THR-001: `Theta` with declared hyps `H(Theta)` induces `QCRealizationPacket(A_Theta, T_n)` via the field assignment | DEFINITION | `native/src/realization_packet_protocol.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `native/tests/show_the_packet_protocol.rs::the_threshold_theorem_mapping_fills_only_the_fields_it_names` -- the mapping as a constructor: ten declared fields filled from a scaling bound and a code; the checker names every field it leaves empty | [DEFINITION / CONSTRUCTION — packet-population mapping] |
| 101:QM-101-C8 | Scoped corollary: under `H(Theta)` + `p_pair(d) → 0`, residual mass drops below any fixed visibility threshold ⇒ conditional no-go does not fire; threshold theorem = repair-capacity certificate | CONDITIONAL | `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_threshold_reading_returns_survival_no_go_or_undecided`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::below_threshold_the_recurrence_never_fires_and_above_it_fires_only_past_the_slack`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_least_suppressing_distance_is_strictly_below_the_threshold` -- with the threshold mapping lambda = p, mu = p_th and a declared slack, p < p_th gives a negative gap, the recurrence forces nothing, and the least distance with p_pair < tau is returned; decided on 84 declared cases; H(Theta) stays imported, so the row stays conditional | [PROVEN, CONDITIONAL + H(Theta) + `p_pair → 0`] |
| 101:QM-101-C9 | Combinatorial repair-image monotonicity: $B\subseteq B'\Rightarrow\|\{d\notin B'\}\|\le\|\{d\notin B\}\|$ (enlarging the repair image strands no more defects) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_homology/src/graph_f2.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::enlarging_the_repair_image_never_strands_more_defects` -- all 6561 nested pairs of repair families on the triangle: stranded patterns and every binary residual never increase; a non-nested pair can strand more; the universal statement is set inclusion | [PROVEN — MECHANIZED axiom-free] secured ENC-1066 (`OmegaCore.QM.repair_monotone`) |
| 101:QM-101-C9b | The *rate* inequality `mu_repair ≥ lambda_proj` at scale (distinct from C9) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [OPEN / SCOPE FENCE — imported burden, never mechanized] |
| 101:QM-101-C10 | Worked example: `p_pair(d)=(p/p_th)^{(d+1)/2}` with `p=1e-3, p_th=1e-2` gives `1e-2,1e-3,1e-4,1e-5` for `d=3,5,7,9`; flips to growth when `p>p_th` | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::the_worked_scaling_example_is_recomputed_exactly`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs::above_threshold_the_bound_grows_and_at_threshold_it_is_constant` -- 1/100, 1/1000, 1/10^4, 1/10^5 at d = 3, 5, 7, 9; 2, 4, 8, 16 at p = 2 p_th | [WORKED EXAMPLE] |
| 101:QM-101-C11 | The five imported architecture-class accounting obligations (λ<μ at scale, decoder throughput, bounded leakage/crosstalk/tails, `p_pair → 0`, accepted overhead) are imported, not derived here | SCOPE FENCE | n/a -- a fence, not an empirical claim | [OPEN / SCOPE FENCE — imported burden] |
| 101:QM-101-C12 | Status/Scope/Evidence/Authority: Derived+Conditional; no authority minted; only arrow into authority is CODA-FDA `Pi_sharp` | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / DEFINITION] |
| 101:QM-101-C13 | Falsifiability: falsified if a threshold theorem's hyps hold at target workload while `p_pair` provably fails to → 0 | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / FALSIFIABILITY] |
| 101:QM-101-C14 | Non-claims: no threshold theorem refuted; QC neither established nor impossible; QM not derived, no threshold theorem derived, no authority minted | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |

### SRC-103 -- Show the packet protocol

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/103_show_the_packet_protocol`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 103:QM-101-C1 | A scalable physical-QC claim is "terminalized" only when it exposes the minimum finite evidence packet | DEFINITION | `native/src/realization_packet_protocol.rs`; `native/tests/show_the_packet_protocol.rs::each_missing_field_is_refused_in_the_protocol_order`; `native/tests/show_the_packet_protocol.rs::a_complete_packet_is_replayed_and_terminalized` -- terminalize refuses every packet that lacks a field and computes the terminal of a complete one | [DEFINITION / OPERATIONAL RULE] |
| 103:QM-101-C2 | The protocol denies neither abstract QC, nor threshold theorems, nor experimental progress | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 103:QM-101-C3 | The packet field list (carrier … terminal_status) is the required declaration set | DEFINITION | `native/src/realization_packet_protocol.rs`; `native/tests/show_the_packet_protocol.rs::a_complete_packet_is_replayed_and_terminalized` -- RealizationPacket; quotient_gauge_Phi and terminal_status are computed, not declared | [DEFINITION] |
| 103:QM-101-C4 | Minimum-acceptable-evidence conditions (1)–(7) | DEFINITION | `native/src/realization_packet_protocol.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `native/tests/show_the_packet_protocol.rs::declared_values_that_do_not_replay_are_refused`; `native/tests/show_the_packet_protocol.rs::the_defect_history_class_and_its_logical_visibility_are_computed` -- im d0, dim Q^1, d1 d0 = 0 and the witnesses are replayed; Phi1 of the defect history is certified | [DEFINITION / OPERATIONAL RULE] |
| 103:QM-101-C5 | The refusal-terminal vocabulary (NoPhysicalCarrier … ClaimOverreach) | DEFINITION | `native/src/realization_packet_protocol.rs`; `native/tests/show_the_packet_protocol.rs::each_missing_field_is_refused_in_the_protocol_order`; `native/tests/show_the_packet_protocol.rs::the_worked_surface_code_lower_bound_is_inconclusive_when_scoped_and_overreaches_when_scaled`; `native/tests/show_the_packet_protocol.rs::a_claimed_terminal_must_equal_the_computed_one` -- every rejection case is exercised; NoClosureMap and NoMixingBound added | [DEFINITION / OPERATIONAL RULE] |
| 103:QM-101-C6 | Threshold theorems are the strongest existing form of a pro-QC packet answer | UNTYPED | none | [INTERPRETIVE] — positioning of [STANDARD] results, not a theorem of this paper |
| 103:QM-101-C7 | A threshold theorem maps into the packet via its noise/code/recovery/overhead/conclusion hypotheses | DEFINITION | `native/src/realization_packet_protocol.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `native/tests/show_the_packet_protocol.rs::the_threshold_theorem_mapping_fills_only_the_fields_it_names` | [DEFINITION / OPERATIONAL RULE] |
| 103:QM-101-C8 | The protocol does not silently enlarge a theorem beyond its hypotheses | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / OPERATIONAL RULE] |
| 103:QM-101-C9 | Experiments populate finite packet fields but do not auto-terminalize asymptotic scaling | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 103:QM-101-C10 | The remaining human-scale questions (λ vs μ growth, decoder throughput, leakage tails, p_pair→0, overhead, replay) | OPEN | none | [OPEN] |
| 103:QM-101-C11 | Worked rotated-surface-code packet fill + refusal terminal (NoHumanSignificantScale → ClaimOverreach) | EXACT FINITE ALGEBRA | `native/src/realization_packet_protocol.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs`; `native/tests/show_the_packet_protocol.rs::the_worked_surface_code_lower_bound_is_inconclusive_when_scoped_and_overreaches_when_scaled` -- the source's placeholder numbers p = 1/1000, p_th = 1/100: FailureNotEstablished for the benchmarked lower bound, ClaimOverreach for the scalable one; no device result follows | [WORKED EXAMPLE] — illustrative placeholder numbers; not measured or proven |
| 103:QM-101-C12 | Notation ($C^\bullet, d_0, B^1, Q^1, \Phi, \lambda, \mu, \epsilon, p_{\mathrm{pair}}$) is imported from QM_100/qm_100_projection_obstruction_technical_appendix | DEFINITION | n/a -- definitional | [DEFINITION — by reference] |
| 103:QM-101-C13 | Falsifiability: the protocol fails if a packet is unnecessary, or if every field is trivially satisfiable | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / FALSIFIABILITY] |
| 103:QM-101-C14 | "No packet, no authority" is a refusal rule, not a conferral rule; the protocol mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE — authority firewall] |

### SRC-110 -- Loop quantum gravity kinematical shadows

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/110_loop_quantum_gravity_kinematical_shadows`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 110:QM-110-C1 | Bridge scope: LQG is a *candidate carrier*; this paper discharges the **kinematical-shadow** rows on toy carriers; system unchanged | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 110:QM-110-C1b | "What remains imported" — continuum connection/measure, full `SU(2)`+rep theory+intertwiners, spin-network Hilbert space, area scale, Hamiltonian constraint | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / IMPORTED] |
| 110:QM-110-C2 | **Finite theorem:** pure-gauge connection ⇒ trivial closed-loop holonomy (any group) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs`; `omega_engine/crates_rs/omega_holonomy/src/connection.rs`; `omega_engine/crates_rs/omega_holonomy/src/holonomy.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::a_pure_gauge_connection_has_trivial_holonomy_around_every_closed_walk` -- all 512 Q8 gauges on a triangle and all 30 closed walks of length 2 to 4 on K4; for any group the statement is the telescoping identity | [PROVEN, MECHANIZED — `loop_pureGauge_holonomy_trivial`, `holoG_telescope` (`[propext]`)] |
| 110:QM-110-C3 | **Finite theorem:** `U(1)` interference cross-term `=2rr'cos(Δθ)` represented as the finite `Zₙ` refinement shadow of the `U(1)` identity | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/omega_number_theory/src/cyclotomic.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::the_interference_cross_term_samples_the_cosine_on_finite_phase_groups` -- the Gaussian units, rational points of the circle, and all 24th roots of unity; the continuum limit is not computed | [PROVEN, MECHANIZED — `cross_eq_cos`, `cross_Zn_to_U1_refinement`] |
| 110:QM-110-C4 | **Finite theorem:** `Q₈ ⊂ SU(2)` plaquette Wilson loop `⁅i,j⁆=-1≠1` (finite non-abelian curvature witness; `Q₈` is a *shadow*, not `SU(2)`) | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs`; `omega_engine/crates_rs/omega_holonomy/src/curvature.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::the_quaternion_plaquette_has_wilson_loop_minus_one`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::the_quaternion_group_is_a_finite_subgroup_of_su2` -- Wilson loop -1, trace -2; commutator -1 on exactly the 24 non-commuting ordered pairs of Q8; Q8 in SU(2) | [PROVEN, MECHANIZED — `wilson_plaquette`, `q8_curvature_wilson_nonflat`, `q8_flat_wilson_loop_trivial`] |
| 110:QM-110-C5 | **Finite theorem:** `hol ∘ d₀ = 0` and `ker hol = im d₀` (abelian Gauss-constraint shadow) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::holonomy_annihilates_coboundaries_and_detects_every_other_class_on_a_cycle` -- cycles of length 3 to 7; exhaustive on {-1, 0, 1}^n for n <= 5 | [PROVEN, MECHANIZED — `hol_d0_zero`, `holonomy_zero_iff_gauge`] |
| 110:QM-110-C6 | **Finite theorem:** `dim H¹ = 1` (cycle), `card H¹ = pᵇ¹`; `k`-loop resource `2ᵏ` | FINITE COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/omega_homology/src/smith_normal_form.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::first_cohomology_has_dimension_edges_minus_vertices_plus_components_over_every_prime`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::holonomy_annihilates_coboundaries_and_detects_every_other_class_on_a_cycle`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::k_independent_loops_give_two_to_the_k_distinct_interference_profiles` -- dim H^1 = 1 on cycles; \ | [PROVEN, MECHANIZED — `finrank_H1_eq_one`, `card_H1_cycle`, `holonomy_resource_injective`] |
| 110:QM-110-C7 | **Finite theorem:** `⁅fluxT g, holM φ⁆ f x = (φ(x·g)−φ(x))·f(x·g)`; `≠0` at `Q₈` | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::flux_and_holonomy_do_not_commute_on_the_quaternion_group` -- the formula for every g in Q8 and every phi, by linearity from the eight indicators; vanishing exactly for phi constant on the cosets x<g> | [PROVEN, MECHANIZED — `flux_hol_commutator_apply`, `flux_hol_noncomm`] |
| 110:QM-110-C8 | **Finite theorem:** discrete area labels given the imported LQG eigenvalue `√(j(j+1))` (strictly increasing/injective with gap `√3/2`) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/spin_area_spectrum.rs`; `omega_engine/crates_rs/omega_lie_theory/src/su_n.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::area_labels_increase_strictly_from_a_gap_of_root_three_over_two`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::the_spin_j_casimir_is_j_times_j_plus_one_on_an_irreducible_representation` -- labels for n = 0..200; the Casimir value j(j+1) computed for n <= 12, irreducible for n <= 6; the area scale and the flux identification stay imported | [PROVEN, MECHANIZED — `area_strictMono`, `area_injective`, `area_gap_pos`, `area_one_eq`, `area_gap_min`] |
| 110:QM-110-C9 | LQG readings (Wilson loop, Gauss, flux algebra, discrete geometry); discrete-first inversion; shared QM↔GR holonomy grammar | UNTYPED | none | [INTERPRETIVE] |
| 110:QM-110-C10 | Imported: continuum connection & measure; full `SU(2)`+rep theory+intertwiners; spin-network Hilbert space; area scale `8πγℓ_P²` & Casimir `j(j+1)` | DECLARED | n/a -- declared/imported input | [IMPORTED] |
| 110:QM-110-C11 | Q-held / open: Hamiltonian constraint / dynamics (open in LQG itself); general-graph `b₁` | OPEN | none | [Q-HELD / OPEN] |
| 110:QM-110-C12 | **Not** "reconstructs LQG kinematics"; **not** `Q₈=SU(2)`; **not** "derives the area spectrum"; **not** the dynamics; **not** a TOE; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |

### SRC-111 -- General relativity kinematical shadows

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/111_general_relativity_kinematical_shadows`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 111:QM-111-C1 | Bridge scope: LQG/GR are *candidate carriers*; this paper discharges the **kinematical-shadow** rows on toy carriers; system unchanged | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 111:QM-111-C1b | "What remains imported" — continuum manifold/metric, Levi-Civita connection, Riemann/Einstein tensor, general covariance, gauge group, Einstein equation | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / IMPORTED] |
| 111:QM-111-C2 | **Curvature (finite):** pure-gauge ⇒ trivial loop holonomy; `Q₈ ⊂ SU(2)` plaquette `⁅i,j⁆=-1≠1` | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs`; `omega_engine/crates_rs/omega_holonomy/src/curvature.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::a_pure_gauge_connection_has_trivial_holonomy_around_every_closed_walk`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs::the_quaternion_plaquette_has_wilson_loop_minus_one` -- the finite content of QM_110 C2 and C4 | [PROVEN, MECHANIZED — `loop_pureGauge_holonomy_trivial`, `q8_curvature_wilson_nonflat`, `q8_flat_wilson_loop_trivial`] |
| 111:QM-111-C3 | **Bianchi (finite):** finite Bianchi-shaped cochain shadow `d₁(d₀ f)=0` on the filled triangle; `im d₀ ⊆ ker d₁` (`H¹` well-defined); not a derivation of `∇^μ G_μν = 0` | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs`; `omega_engine/crates_rs/omega_holonomy/src/curvature.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/general_relativity_kinematical_shadows.rs::the_coboundary_of_a_coboundary_vanishes_on_the_filled_triangle`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/general_relativity_kinematical_shadows.rs::based_face_holonomies_of_a_closed_surface_multiply_to_one_for_any_connection` -- d1 d0 = 0 as a matrix identity on the filled triangle; the non-abelian form holds for based face loops and fails, with value -1, without base points | [PROVEN, MECHANIZED — `bianchi_dd_zero`, `im_d0_subset_ker_d1`] |
| 111:QM-111-C4 | **Metric compatibility (finite):** isometries compose and preserve a declared pairing; permutation isometry; physical pairing imported | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/transport_isometry_orbits.rs`; `native/src/campaigns/lorentz_boost.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/general_relativity_kinematical_shadows.rs::isometries_of_a_declared_pairing_compose_and_depend_on_the_pairing` -- 48 signed permutations closed under products; 512 products of Q8 elements; one rational boost preserves diag(1, -1) and not I | [PROVEN, MECHANIZED — `isometry_comp` (axiom-free), `holonomy_isometry`, `perm_isometry`] |
| 111:QM-111-C5 | **Parallel transport (finite):** `transport(p++q)=transport p·transport q`; flat ⇒ path-independence | FINITE COMPUTATION | `omega_engine/crates_rs/omega_holonomy/src/holonomy.rs`; `omega_engine/crates_rs/omega_holonomy/src/connection.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/general_relativity_kinematical_shadows.rs::transport_composes_along_paths_and_is_path_independent_exactly_when_flat` | [PROVEN, MECHANIZED — `transport_append`, `flat_transport_path_independent`] |
| 111:QM-111-C5a | **Singularity = refusal (finite):** an incomplete geodesic is `none` (absorbing), never `some v` — a typed Refusal, not a carrier point | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/transport_isometry_orbits.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/general_relativity_kinematical_shadows.rs::an_incomplete_transport_orbit_is_a_refusal_not_a_vertex` -- all 64 partial steps on three vertices from every start | [PROVEN, MECHANIZED — `geo_none_absorbing`, `singularity_not_a_point`] |
| 111:QM-111-C5b | **Continuum = certified limit (finite):** `cos(θ/n) → 1` — the continuum reached as a `Tendsto` limit of finite shadows, not a primitive | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | [PROVEN, MECHANIZED — `subdivision_to_continuum`] |
| 111:QM-111-C6 | GR readings (curvature, Bianchi, metric, geodesic, singularity, continuum); shared QM↔GR holonomy grammar; discrete-first / singularity-as-refusal | UNTYPED | none | [INTERPRETIVE] |
| 111:QM-111-C7 | Imported: continuum manifold/metric, Levi-Civita connection, Riemann/Einstein tensor, general covariance, *which* pairing (`QM_010`), gauge group | DECLARED | n/a -- declared/imported input | [IMPORTED] |
| 111:QM-111-C8 | Q-held / open: the Einstein field equation / dynamics (Q-held for this finite-descent program) | OPEN | none | [Q-HELD / OPEN] |
| 111:QM-111-C9 | **Not** "reconstructs GR kinematics"; **not** `Q₈=SU(2)`; **not** spacetime ontology; **not** the dynamics; **not** a TOE; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |

### SRC-120 -- Mermin peres contextuality cochain obstruction

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/120_mermin_peres_contextuality_cochain_obstruction`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 120:QM-120-C1 | Mermin-Peres parity instance is a finite parity-context packet. | DEFINITION | n/a -- definitional | DEFINITION . `QM.MerminPeres.packet`; `mermin_peres_parity_certificate.json` |
| 120:QM-120-C2 | Every variable appears in exactly two contexts. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::every_variable_lies_in_exactly_two_contexts` | MECHANIZED / PYTHON-EXACT . `QM.MerminPeres.left_global_product_for_any_assignment`; certificate `incidence_counts` |
| 120:QM-120-C3 | Product of all context products from any assignment is `+1`. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::the_product_of_all_context_products_is_plus_one_for_every_assignment` -- all 512 assignments, and d0^T of the all-ones cochain is zero | MECHANIZED . `QM.MerminPeres.left_global_product_for_any_assignment` |
| 120:QM-120-C4 | Declared signs multiply to `-1`. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::the_declared_signs_multiply_to_minus_one` | MECHANIZED / PYTHON-EXACT . `QM.MerminPeres.declared_sign_product_neg`; certificate `declared_sign_product` |
| 120:QM-120-C5 | No global assignment satisfies all six signed contexts. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `native/src/campaigns/contextuality_obstruction.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::no_global_assignment_satisfies_the_six_signed_contexts`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::the_cech_nerve_complex_agrees_with_the_parity_packet_on_every_sign_table` -- all 512 assignments; the Cech nerve complex of contextuality_obstruction gives the same verdict on all 64 sign tables | MECHANIZED . `QM.MerminPeres.mermin_peres_no_global_assignment` |
| 120:QM-120-C6 | Each individual context is satisfiable. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::each_single_context_is_satisfiable` | MECHANIZED / PYTHON-EXACT . `QM.MerminPeres.local_contexts_individually_satisfiable`; certificate `all_single_contexts_satisfiable` |
| 120:QM-120-C7 | Every five-context subset is satisfiable. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::every_five_context_subfamily_is_satisfiable_and_the_six_are_minimally_unsatisfiable` | MECHANIZED / PYTHON-EXACT . `QM.MerminPeres.every_five_context_subset_satisfiable`; certificate `all_five_context_subsets_satisfiable` |
| 120:QM-120-C8 | This is an LGGR witness: local green, global red. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::local_green_global_red_holds_exactly_for_the_odd_sign_tables` -- local green and global red computed as the conjunction of C5 and C6; the Omega reading stays interpretive | INTERPRETIVE + MECHANIZED BASIS . `QM.MerminPeres.local_green_global_red` |
| 120:QM-120-C9 | This does not derive QM, Hilbert space, interpretation truth, physical measurement, or authority. | SCOPE FENCE | n/a -- a fence, not an empirical claim | SCOPE FENCE . Paper Sections 0 and 10 |
| 120:QM-120-C10 | The FSP/Meron connection is methodological only: finite packet discipline and LGGR vocabulary, not a Meron or fermion sign-problem solution. | SCOPE FENCE | n/a -- a fence, not an empirical claim | BRIDGE NOTE + SCOPE FENCE . Paper Section 8 bridge note |
| 120:QM-120-C11 | The parity context obstruction is formalized strictly over $F_2$, where $d_0 : F_2^V \to F_2^C$ is the incidence matrix, $\ell \circ d_0 = 0$, and $\ell(s) = 1$. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/pauli_context_table.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::the_obstruction_is_a_separator_outside_the_image_of_the_incidence_coboundary`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::the_kernel_of_the_coboundary_is_the_cycle_space_of_the_context_graph`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::promotion_to_h1_depends_on_the_declared_second_coboundary`; `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs::mermin_operators_induce_the_declared_sign_table` -- s is outside im d0 over F_2 (a quotient obstruction); it is an H^1 class only for a declared d1 with d1 s = 0: with no 2-cells it is, with d1 = ell it is a closure failure | MECHANIZED . `QM.MerminPeresF2.mermin_peres_f2_cochain_obstruction`; [index:index:MerminPeresF2Cochain.lean](publication_sources.md#historical-lean-index) |

### SRC-121 -- The finite qm ingredient ladder

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/121_the_finite_qm_ingredient_ladder`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 121:QM-121-C0 | Global firewall / non-claims (realization spine; basis-relative; three imports; the stand is a position) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 121:QM-121-C1 | Rung 1: probability $=\ell^1$ normalization $P=w/\sum w$; Born square redundant | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs`; `native/tests/ingredient_ladder.rs::rung_one_normalizes_weights_and_every_exact_lift_returns_the_same_law`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_born_square_returns_the_l1_law_for_every_declared_phase` -- exact lifts over Q(i); the source's worked lift (sqrt 3, 1) is irrational and (3/4, 1/4) has no Q(i) preimage; the Lean source cited before, `PaperQF002.PL010_1_Theorem1_direct_normalization`, stays unreplayed | [STANDARD / reuse — pub-010 Thm 1/4, **MECHANIZED**] |
| 121:QM-121-C2 | Rung 2: diagonal density PSD + trace-one; purity $=\sum p^2$ ($1$ iff pure); coherence non-forced | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/ingredient_ladder.rs::rung_two_places_the_law_on_the_diagonal_with_purity_computed_two_ways`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density`; `native/tests/residual_density_boundary.rs::sector_weights_do_not_determine_phase` -- PSD by exact LDL^T, trace one, purity sum p^2 = Tr(rho^2) on declared ledgers; coherence is extra data; the Lean source cited before, `QM.DiagonalDensity.diag_density_psd, diag_density_trace_one, purity_le_one, purity_one_iff_pure`, stays unreplayed | [index:PROVEN, MECHANIZED — ENC-1126; [index:DiagonalDensity.lean](publication_sources.md#historical-lean-index)] |
| 121:QM-121-C3 | Rung 3: channel $=$ stochastic kernel (composes); CPTP $\to$ column-stochastic population shadow (does NOT determine the channel; may create output coherences) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `native/src/campaigns/residual_density_calculus.rs`; `native/tests/ingredient_ladder.rs::rung_three_the_bit_flip_shadow_is_the_swap_kernel_and_moves_the_worked_law`; `native/tests/ingredient_ladder.rs::population_shadows_are_row_stochastic_and_agree_with_the_channel_on_diagonal_inputs`; `native/tests/ingredient_ladder.rs::the_shadow_forgets_coherence_in_both_directions`; `native/tests/ingredient_ladder.rs::the_shadow_of_a_composite_is_not_the_composite_of_the_shadows`; `native/tests/ingredient_ladder.rs::shadow_composition_refuses_malformed_kernels_and_shapes` -- six declared Kraus channels; row-stochastic convention (the ladder's column-stochastic K is the transpose); the shadow of a composite need not be the composite of the shadows; the Lean source cited before, `QM.StochasticChannel.stochastic_preserves_simplex, stochastic_compose, kraus_diagonal_stochastic`, stays unreplayed | [index:PROVEN, MECHANIZED — ENC-1127; [index:StochasticChannel.lean](publication_sources.md#historical-lean-index)] |
| 121:QM-121-C4 | Rung 4: path-sum $=M^n$; Chapman–Kolmogorov $M^{m+n}=M^mM^n$ | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::matrix_powers_are_length_n_path_sums_in_every_semiring`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::chapman_kolmogorov_composes_matrix_powers`; `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs::the_swap_squares_to_the_identity_and_counts_walks`; `native/tests/ingredient_ladder.rs::rung_three_the_bit_flip_shadow_is_the_swap_kernel_and_moves_the_worked_law` -- declared matrices and powers; the general semiring statement is not a finite check; the Lean source cited before, `QM.pathSum_eq_matpow, QM.matpow_compose, QM.matpow_compose_apply, QM.pathSum_compose, QM.swap2_sq, QM.swap2_cube`, stays unreplayed | [index:PROVEN, **MECHANIZED** — ENC-1128, [index:FinitePathSum.lean](publication_sources.md#historical-lean-index)] |
| 121:QM-121-C5 | Rung 5: superposition's *phase content* $=$ the quotient fiber (relative-phase fiber $U(1)^{\|E_w\|-1}$); phase probability-redundant, reappears under mixing | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `native/tests/ingredient_ladder.rs::rungs_five_and_six_the_fiber_over_one_law_and_the_mixing_that_separates_it`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::fiber_point_reports_support_total_weight_and_relative_phase_dimension`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs::discrete_fibers_hold_one_configuration_per_relative_phase_class` -- relative-phase dimension \ | [PROVEN — prose, reuse pub-010; ENC-1129] |
| 121:QM-121-C6 | Rung 6: interference $=$ the non-$\ell^1$ cross term; no $\ell^1$ functional computes it; tracked by $H^1$ holonomy ([INTERPRETIVE] reading) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `native/tests/ingredient_ladder.rs::rungs_five_and_six_the_fiber_over_one_law_and_the_mixing_that_separates_it`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::the_canonical_pair_shares_diagonal_weights_and_differs_in_interference`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::every_fiber_with_two_nonzero_coordinates_has_a_diagonal_twin` -- the cross term is not a function of the weights; the H^1-holonomy reading stays interpretive | [PROVEN, **MECHANIZED** — reuse; `interferencebuildability.lean`; pub-010 Thm 7; **secured ENC-1135** (A1, via ENC-0318)] |
| 121:QM-121-C7 | Useful QC $\iff$ buildability set $S$ (short, finite: race / logical floor / in-cone reachability / $H^1$ resource); predicate criterion, not physical existence / not a no-go | FINITE COMPUTATION | `native/src/campaigns/buildability_criterion.rs`; `native/tests/buildability_criterion_hosts.rs::the_residual_stays_bounded_exactly_when_the_step_is_not_positive`; `native/tests/buildability_criterion_hosts.rs::set_s_over_all_sixteen_assignments_is_the_conjunction`; `native/tests/buildability_criterion_hosts.rs::each_member_of_s_is_necessary_and_s_is_satisfiable` -- apart from the race condition the equivalence with S is a definition; no device is claimed | [PROVEN — predicate equivalence; `useful_qc_iff_setS`; **secured ENC-1135** (B1)] |
| 121:QM-121-C8 | **The stand:** QM probability is classical $\ell^1$ normalization; Born square redundant; quantum surplus is phase/interference — a *position* over C1/C5/C6, with Born-quadratic uniqueness IMPORTED | UNTYPED | none | [INTERPRETIVE] |
| 121:QM-121-C9 | Born-*quadratic* uniqueness is IMPORTED (Gleason), not derived (the firewall) | DECLARED | n/a -- declared/imported input | [IMPORTED — pub-010 Thm 6; Gleason 1957] |
| 121:QM-121-C10 | $\mathbb{C}/U(1)$ phase carrier IMPORTED (open $U(1)$-selector; only *some* signed/cyclic carrier is forced) | DECLARED | Lean source only, no replayed build: `conjugation_forced and companions in lean4/original_lean_20260809/qm_force_complex_carrier.lean (QM_062 backing)` (QM_122 PAPER_CLAIM_MAP; no lake config covers lean4/original_lean_20260809) | [IMPORTED / OPEN] |
| 121:QM-121-C11 | Continuum path integral + $e^{itH}$ IMPORTED (`OracleNeeded`) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE / IMPORTED] |
| 121:QM-121-C12 | The ladder is a synthesis + boundary map; NO new mathematics; mints no authority | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 121:audit:PL-QM043-1 | n_003_...PL_QM043_1 (mirror stub — an OPEN obligation rendered as a green True theorem) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 121:audit:OB-U1 | n_003_...OB_U1 (mirror stub — an OPEN research obligation rendered as a green True theorem) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 121:audit:OB-BORN | n_003_...OB_BORN (mirror stub — an OPEN research obligation rendered as a green True theorem) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |

### SRC-122 -- Finite hilbert boundary from primitive difference

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/122_finite_hilbert_boundary_from_primitive_difference`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 122:QM-122-C0 | This paper does not derive quantum mechanics, Hilbert space, uniqueness of the Born square, uniqueness of tensor product, channels, or continuous time. It mints no authority. | SCOPE FENCE | n/a -- a fence, not an empirical claim | THEOREM_DEFINITION . scope fence |
| 122:QM-122-C1 | A finite presented carrier uses the report-fiber primitive difference. Finiteness is an extra assumption. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H000_finite_presented_carrier.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C2 | Nonnegative integer weights at a declared scale exist. This is not the rational simplex. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H001Rats.lean` (+1 more), sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C3 | Pushing those weights along any report update preserves total mass. Descent from an ambient update still requires preserving report fibers. Checking only selected representatives is not enough. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H002_report_dynamics.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C4 | Determinism does not imply reversibility. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H003_reversibility_gate.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C5 | Formal linear combinations need an imported coefficient pack. The trunk does not choose the pack. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H004_free_linearization.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C6 | A declared orthonormal inner product is extra structure, not unique. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H005_inner_product_admission.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C7 | Every reversible report update extends to a form-preserving isometry with two-sided inverse. Over the integers, with a positive-definite form, it is an isometric automorphism. Not a Hilbert unitary. Strictly smaller than the isometry group. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H006Envelope.lean` (+1 more), sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C8 | The same pipeline runs over the integers; the complex numbers are not selected. (Asked over the reals; this host has no reals.) | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H007_complexification.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved, host-weakened |
| 122:QM-122-C9 | Phase-blind squares: \((1,1)\) and \((1,-1)\) have equal weights. Global phase stays in the fiber; relative phase need not. | FINITE COMPUTATION | `native/src/report_fiber.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::phase_blind_squares_leave_a_fiber_larger_than_the_global_phase_orbit` -- the fiber over (1, 1) in Z[i]^2 has 16 vectors in 4 global-phase orbits | LEAN4_PROOF . proved |
| 122:QM-122-C10 | Mixing separates that fiber. No function of the phase-blind weights reproduces the mixed readout. The leftover runs over the integers with only plus and minus one. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H010Hadamard.lean` (+2 more), sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C11 | The leftover does not select the circle group or the complex numbers. Under the named extra that the phase carrier is not of exponent two, \(\{+1,-1\}\) is excluded. Gaussian units and a three-cycle meet the extra. The circle stays an import. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H011Circle.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved + imported |
| 122:QM-122-C12 | A declared bilinear pairing yields a quadratic readout; a fourth-power rival fails the exhibited scale-2 frame constraint. For the enumerated 96 Gaussian-integer scale-2 frames, each frame operator is 2I, which gives the square the same total for every state. This is not arbitrary-domain Gleason representation. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_quantum_physics/src/gaussian_frame_readout.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_square_is_frame_additive_at_scale_two_for_every_state`; `native/tests/finite_hilbert_boundary_hosts.rs::every_higher_power_breaks_scale_two_frame_additivity_though_every_power_normalizes` -- all 96 orthogonal scale-2 frames of Z[i]^2 have frame operator 2I, so the square is frame additive at scale 2 for every state; fourth, sixth and eighth powers are not; Gleason's hypotheses stay imported | LEAN4_PROOF . proved + open |
| 122:QM-122-C13 | The product host has a non-product vector. The direct-sum host is exhausted by its parts. On Bool × Bool, a bilinear integer-homogeneous Kronecker-normalized map equals the pointwise product. A weaker same-host combining interface has a rival. Hilbert-tensor uniqueness is not proved. | FINITE COMPUTATION | `native/src/report_fiber.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_kronecker_normalized_product_is_the_pointwise_product_and_dump_right_is_a_rival` -- tensor2 and dump_right on a box of integer vectors; Hilbert-tensor uniqueness is not claimed | LEAN4_PROOF . proved |
| 122:QM-122-C14 | Collapse has no same-basis isometry. Two reversible dilations can share one reduction. Continuous interpolants after complex coefficients exist at scale 4 and are not unique. The two-state toggle has no report-level square root. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/finite_report_dynamics.rs`; `native/src/report_fiber.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::collapse_has_no_same_basis_isometry_and_four_reversible_dilations`; `native/tests/finite_hilbert_boundary_hosts.rs::the_toggle_has_no_half_step_and_its_interpolants_exist_only_at_scales_four_and_sixteen` -- dilations and half steps by exhaustive enumeration; swap interpolants in M_2(Z[i]) complete for scales 1..16 through the commutant reduction | LEAN4_PROOF . proved |
| 122:QM-122-C15 | The assembly theorem is the conjunction of the selected witnesses, not one implication about a single carrier. | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | LEAN4_PROOF . proved |
| 122:QM-122-C16 | Remaining work is paper §7 and docs/STACK.md. | DEFINITION | n/a -- definitional | THEOREM_DEFINITION . open |
| 122:QM-122-C17 | Superposition is the phase-blind fiber on the H000 report set. Adapter QM_060. Not a circle group. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/HWCarrierThread.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C18 | Entanglement needs a tensor host: a correlated integer vector is not a product. Adapter QM_070/QM_071. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/HWCarrierThread.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C19 | SUSY is unassigned. No leftover on this walk selects supercharges. | SCOPE FENCE | n/a -- a fence, not an empirical claim | THEOREM_DEFINITION . scope fence |
| 122:QM-122-C20 | SU(3)×SU(2)×U(1) is unassigned. The circle is still an import. | SCOPE FENCE | n/a -- a fence, not an empirical claim | THEOREM_DEFINITION . scope fence |
| 122:QM-122-C21 | Amplitudes on the H000 presented carrier ride along that carrier’s presentation. Same-report points agree. Pushing phase-blind weights back recovers twice the report-level weight. Mixing leftover is that report end’s leftover. Not the whole walk on one object. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/HWCarrierThread.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C22 | On Bool × Bool, any bilinear integer-homogeneous Kronecker-normalized product map equals the pointwise product. Cartesian product of report sets is imported. Direct sum is a different host. | FINITE COMPUTATION | `native/src/report_fiber.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_kronecker_normalized_product_is_the_pointwise_product_and_dump_right_is_a_rival` -- the basis expansion of both declared bilinear maps checked on a box; the universal statement is the Lean H014Bilin.embed_eq_tensor | LEAN4_PROOF . proved |
| 122:QM-122-C23 | The declared dual pairing and the report-swapped pairing of the same quadratic weights share every unit-effect total, are nonnegative on nonnegative effects, and disagree on the false-indicator at amplitudes (2,1). Gleason uniqueness is not this theorem. | FINITE COMPUTATION | `native/src/report_fiber.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_dual_and_the_report_swapped_pairings_share_unit_totals_and_disagree` -- all Gaussian-integer amplitude pairs with coordinates in [-2, 2]; both rules pass the pairing audit's single-system checks | LEAN4_PROOF . proved |
| 122:QM-122-C24 | Under the extra “not of exponent two”, the sign group is excluded. Gaussian units and a three-cycle meet the extra. Mixing leftover still runs on plus-and-minus-one without the extra. Continuity of a one-parameter phase group remains a hypothesis. The circle is not constructed. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H011Circle.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved + imported |
| 122:QM-122-C25 | Under named extras (GaussInt coefficients, two-point Bool reports, additive homogeneous endomorphisms), End of that module is \(M_2(\mathbb{Z}[i])\). Composition is matrix product. Conjugate transpose is the pairing adjoint. Ordinary Pauli X, Y, Z live here; Y is not an integer matrix. This is not \(M_n(\mathbb{C})\). | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H017Matrix_finite_recovery.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C29 | Under named extras (GaussInt coefficients, a finite enumeration of a report set Q, additive homogeneous endomorphisms), End of that module is \(M_n(\mathbb{Z}[i])\) with \(n = \|Q\|\). The matrix is unique. Composition is matrix product. Conjugate transpose is the pairing adjoint. Instantiated at \(n = 2\) and \(n = 4\). This is not \(M_n(\mathbb{C})\). | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H017Fin.lean` (+1 more), sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C30 | A three-label cardinality surrogate (`3 ≤ \|Q\|`) is false on Bool, and there is no three-element orthonormal report-basis frame. That is not a bridge to `GleasonPack`. Born uniqueness under the full Gleason package (R7) stays imported. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H017Gleason.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved + imported |
| 122:QM-122-C31 | Obstruction evidence on this host, not a requirements interface for ordinary \(M_n(\mathbb{C})\): GaussInt is not a field; a self-adjoint GaussInt matrix need not have a GaussInt eigenvalue; the cardinality surrogate fails on Bool; the toggle has no report-level square root; the sign-exclusion extra does not select the circle; a same-host combining interface has a rival; Pauli Y is not an integer matrix. Completeness of \(\mathbb{C}\), CPTP, unique Hilbert tensor, the circle, continuous time, and Gleason at \(n \ge 3\) are not conjuncts. Not a drop-one count and not \(M_n(\mathbb{C})\). | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H017Extras.lean` (+1 more), sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved + open |
| 122:QM-122-C38 | Python dual of named existing Lean theorems (collapse not reversible; two Bool reversibles; exhaustive classifications of four identity dilations and four collapse dilations; exact mod-two obstruction showing \(1+i\) is not a unit; dumpRight ≠ tensor; no report half-step; mix doubles total on the two witnesses). Not Gleason. Not \(M_n(\mathbb{C})\). Not a Lean theorem. | UNTYPED | none | COMPUTATION . computed |
| 122:QM-122-C37 | Declared finish table for the eight frozen extras, paired with narrower proved host facts: field \(\mathbb{C}\), spectral extra, and continuous time refused on this host; CPTP, Gleason uniqueness, Hilbert-tensor uniqueness, and the circle imported; Python dual outside Lean. Collapse non-reversibility and failure of a same-basis isometry are not CPTP obstructions. The table is not a requirements or necessity theorem. SUSY and \(\mathrm{SU}(3)\times\mathrm{SU}(2)\times\mathrm{U}(1)\) unassigned. Historical drop-one OPEN verdicts untouched. Not \(M_n(\mathbb{C})\). | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H017Finish.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | THEOREM_DEFINITION + LEAN4_PROOF . declared metadata + proved facts |
| 122:QM-122-C36 | Under the declared convention that the ancilla is prepared at false, exactly four two-sided-invertible maps on Bool × Bool send the prepared slice to collapse on the report coordinate. Not CPTP. Not identity dilations. Convention is declared, not derived. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H015CollapseDilations.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C35 | At two labels, a reversible report map is identity or toggle, and its permutation lift is identity or coordinate-swap. The Gaussian-integer isometry that multiplies a swap by \(i\) is outside that pair. Not a Hilbert unitary group. Not a count of all linear isometries of \((\mathbb{Z}[i])^2\). | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H006Envelope.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C34 | For every GaussInt amplitude vector on Bool, mixing doubles total weight. The two-witness check is the special case. Not a probability interpretation. Not uniqueness of the quadratic readout. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H010Scale.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C33 | Exactly four two-sided-invertible maps on Bool × Bool that are the identity on the report coordinate. Classified by whether each report fiber flips its ancilla. `H015.dil1` and `H015.dil2` are two of them. Not CPTP. Not dilations of collapse. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H015DilationCount.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C32 | Declared census of the frozen extra list at merge SHA `dba1434b`: eight extras, no duplicates, every extra appears. Three extras are classified lost with current-host obstruction evidence (GaussInt is not a field; a self-adjoint GaussInt matrix need not have a GaussInt eigenvalue; the toggle has no report-level square root). Necessity of Gleason uniqueness at \(n \ge 3\), CPTP, uniqueness of Hilbert tensor, the circle group, and a Python dual is OPEN. Not an assumption-removal interface. Completeness of \(\mathbb{C}\) is not the invertibility theorem. Not \(M_n(\mathbb{C})\). No Python dual. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H017ExtrasDropone.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved + open |
| 122:QM-122-C26 | From one H000 presented carrier, the report-end walk through H016 is an implication about that carrier. The H014 correlation vector is not a report of that carrier: it splits a same-report fiber. The missing extra is a second presented carrier whose reports are a product of two label sets. H017 remains a conjunction. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/HWFullThread.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C27 | On this host, a combining-systems interface (bilinear, each pair of report-basis vectors occupies some composite report) is inhabited by the pointwise product and by a dump-the-right-report map that disagrees. Direct sum is not used. Injectivity of the tagging recovers the pointwise product along the tagging. Hilbert-tensor uniqueness is not this theorem. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H014Interface.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C28 | Exact fractions as integer pairs modulo cross-multiplication form a commutative *-ring pack without classical choice. Half plus half is one. Half is neither zero nor one. Stock Lean.Rat remains choice-tainted. Not Lean.Rat, not a real field, not uniqueness of the mass carrier. | LEAN PROVED (RECEIPTED) | `122_finite_hilbert_boundary_from_primitive_difference/lean4/H001Rats.lean`, sorry-free, receipt `122_finite_hilbert_boundary_from_primitive_difference/evidence/AXIOM_REPORT.txt` | LEAN4_PROOF . proved |
| 122:QM-122-C39 | Discrete simplicial chain complex progression from Stages 0 to 5 (Void to Dual Cut \(K_2\)), computing exact boundary matrices, Betti numbers \(H_0, H_1\), and automorphism groups without continuum approximations. | FINITE COMPUTATION | `native/src/report_fiber.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_carrier_stages_have_the_declared_betti_numbers_and_symmetries` -- the orientation factor 2 of stage 4 is declared, not computed | CODE_AND_LEAN4 . proved |
| 122:QM-122-C40 | On the declared finite amplitude and product carriers, the Hadamard square-norm identity, a phase-blind non-descent pair, and a determinant-one non-product vector are checked. Comparisons of powers 1 through 4 are not a Gleason uniqueness theorem or a derivation of the carrier. | FINITE COMPUTATION | `native/src/report_fiber.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::among_power_norms_only_the_square_scales_uniformly_under_the_integer_mix`; `native/tests/finite_hilbert_boundary_hosts.rs::phase_blind_squares_leave_a_fiber_larger_than_the_global_phase_orbit`; `native/tests/finite_hilbert_boundary_hosts.rs::the_kronecker_normalized_product_is_the_pointwise_product_and_dump_right_is_a_rival` -- the p = 2 selection is the scaling of the unnormalized Hadamard on declared vectors, not a Gleason-type uniqueness | CODE_AND_LEAN4 . proved |
| 122:QM-122-C41 | Exact cyclotomic quotient-ring arithmetic realizes sqrt(2)=zeta_8-zeta_8^3 and the triangle boundary satisfies boundary-squared zero. The unnormalized three-point Fourier matrix obeys F*F=3I; it is a scaled isometry, not a unitary over Z[zeta_3] without normalization. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_number_theory/src/cyclotomic_integer.rs`; `omega_engine/crates_rs/omega_number_theory/src/cyclotomic.rs`; `native/src/report_fiber.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::cyclotomic_hosts_reduce_exactly_and_the_qutrit_fourier_map_is_a_scaled_isometry`; `native/tests/finite_hilbert_boundary_hosts.rs::the_carrier_stages_have_the_declared_betti_numbers_and_symmetries` | CODE_AND_THEORY . proved |
| 122:QM-122-C42 | The declared Peres configuration has 33 rays, 72 orthogonal pairs and 16 triads, with no 0/1 assignment satisfying all pair and triad constraints; the finite incidence system has affine nullity 17. These finite results do not establish claims about every dense number-field ray domain or the necessity of continuum completion. | FINITE COMPUTATION | `native/src/campaigns/finite_geometry_host.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::peres_and_cabello_counts_and_the_dimension_of_their_frame_functions` -- counts, rank, nullity and uncolorability computed; the price catalog is prose | CODE_AND_THEORY . proved |
| 122:QM-122-C43 | The source claim that every Cabello frame-polytope vertex has least eigenvalue below -1/2 is refuted: none does, 26 attain -1/2 and the remaining 120 are above -1/4. The 18-ray/9-tetrad parity obstruction and non-PSD vertex conclusion survive; non-PSD does not mean non-quadratic. | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/frame_function_polytope.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::every_cabello_vertex_is_half_integral_and_non_psd_with_least_eigenvalue_at_least_minus_one_half` -- the frame polytope of the Cabello configuration has 146 vertices, all non-PSD, but none has lambda_min < -1/2 (26 have exactly -1/2); the ray, pair, tetrad and parity counts hold and are computed (finite_hilbert_boundary.rs, peres_and_cabello_counts_and_the_dimension_of_their_frame_functions) | CODE_AND_THEORY . proved |
| 122:QM-122-C44 | Unreplayed source proposal: the E8 120-ray octad configuration is reported to have 2,025 frames and affine nullity 35, with a finite 0/1-coloring obstruction. Dimension agreement alone does not establish positive-state representation; the claimed MIP proof and continuum extensions are not promoted by this row. | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | CODE_AND_THEORY . proved |
| 122:QM-122-C45 | Simplicial diamond 2-complex \(\Delta_A^2 \cup_e \Delta_B^2\) with interior-edge Stokes cancellation \(\partial_2(\Delta_A + \Delta_B) = C_4\), plus exact algebraic identities for separately declared elements \(\rho_J := i\), \(\rho_\tau := \zeta_3\), and \(\zeta_{12}\) in \(\mathbb{Z}[\zeta_{12}]\). No holonomy map, surjectivity result, or selection theorem is claimed. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/omega_homology/src/chain_complex.rs`; `omega_engine/crates_rs/omega_number_theory/src/cyclotomic.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_diamond_boundary_cancels_the_interior_edge_and_the_declared_generators_meet_their_identities` -- no holonomy map, surjection or selection is claimed | CODE_AND_LEAN4 . proved |
| 122:QM-122-C46 | For a supplied symmetric bilinear detector g, P(c)=g(c,c) has I3=0 and I2(A,B)=2g(A,B), which is nonzero only when g(A,B) is nonzero. A cubic unit-amplitude witness has I3=6. The linear readout also has I3=0, so that cancellation alone does not select the Born square. | EXACT FINITE ALGEBRA | `native/src/campaigns/finite_geometry_host.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::third_order_sorkin_sums_vanish_for_linear_and_quadratic_readouts_and_second_order_ones_only_for_linear` -- I_3 vanishes identically exactly for p <= 2 among p = 1..8; I_3 = 0 alone does not select p = 2 | CODE_AND_LEAN4 . proved |
| 122:QM-122-C47 | The skew-symmetric Lie algebra \(\mathfrak{so}(8, \mathbb{Q})\) has dimension exactly 28, spanned by distinct elementary generators \(E_{ij} - E_{ji}\) with zero diagonal, and is closed under algebraic Lie bracket. For any skew-symmetric \(X \in \mathfrak{so}(8, \mathbb{Q})\) and \(\tau \in \mathbb{Q}\), the rational Cayley transform \(\mathrm{cay}_\tau(X) = (I_8 - \tau X)(I_8 + \tau X)^{-1}\) is an exact isometry in \(\mathrm{SO}(8, \mathbb{Q})\) without topological completion to \(\mathbb{R}\). | FINITE COMPUTATION | `native/src/campaigns/finite_geometry_host.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::skew_rational_matrices_span_so8_and_their_cayley_transforms_lie_in_so8_q` -- three declared parameters on one declared skew matrix; det 1 and invertibility of I + C computed | CODE_AND_LEAN4 . proved |
| 122:QM-122-C48 | The source proposes a recoupling interpretation of exact S3 character and rational-matrix identities. The implemented relation is the S3 braid relation; preserving tree leaf order is not a Biedenharn-Elliott or 6j-symbol pentagon theorem. | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | CODE_AND_LEAN4 . proved |
| 122:QM-122-C49 | The source claims that its displayed feasible Cabello assignments and all 18 ray projectors are vertices are refuted by support exceeding incidence rank 9. Its glued interface operator is the identity, so the added filter is PSD admission, not a derived positive cone. | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/frame_function_polytope.rs`; `native/tests/finite_hilbert_boundary_hosts.rs::the_sources_extreme_pseudo_states_and_the_ray_projectors_are_not_vertices` -- the source's extreme pseudo-states have 12 nonzero coordinates and the 18 ray projectors 11, above rank 9, so none is a vertex; lambda_min = -1/2 holds on 26 of 146 vertices; the interface filter is the PSD test, which removes every vertex | CODE_AND_LEAN4 . proved |
| 122:QM-122-C50 | Integer orthogonal matrices are signed permutations, as each integer unit column has one entry +/-1 and distinct columns are orthogonal. The source broader irreversible-residue claim needs an explicit projection and input: the residue is zero for a vector already in the retained subspace. | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | CODE_AND_LEAN4 . proved |
| 122:QM-122-C51 | The claimed universal coordination-hinge spectrum in Z[zeta_12] is refuted by the order-eight Cayley parameter sqrt(2)-1 and by omitted sign choices. The rational defect 2-Tr(U) and retarded-clock formula remain computations on declared rotations, with a positive-denominator premise for ordering. | REFUTED BY COMPUTATION | `native/tests/finite_hilbert_boundary_hosts.rs::hinge_closure_up_to_sign_admits_parameters_outside_the_declared_twelfth_cyclotomic_spectrum`; `native/tests/finite_hilbert_boundary_hosts.rs::the_hinge_defect_vanishes_only_on_the_identity_and_retardation_composes_with_an_inverse_turn` -- tau = sqrt2 - 1 closes a hinge up to sign with an eigenvalue of order 8, outside Q(zeta_12); 1/sqrt3 in the declared spectrum is not an algebraic integer; tau = sqrt3 - 2 has order 12 and is missing from the k = 12 list; clock retardation needs 1 + tau0 eps > 0 | PYTHON_AND_ALGEBRAIC . proved |
| 122:QM-122-C52 | For N tetrahedra with M disjoint paired faces, the boundary-face count is A=4N-2M and d^(4N)=d^A*d^(2M). A supplied bipartite pure state on d^A boundary degrees of freedom has Schmidt rank at most d^A and entropy at most A log(d). Writing this as A_phys/4 requires the declared conversion A_phys=4 log(d)*A; no physical black-hole area law is derived. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_simplicial_area_law.py` | PYTHON_AND_COMBINATORIAL . proved |
| 122:QM-122-C53 | The declared area-transfer schedule computes the rational profile min(A_B(t),A_R(t))/4, with its rise, fall and final zero imposed by that schedule. The endpoint is not evidence of unitary evaporation or a derived Page theorem. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_combinatorial_page_curve.py` | PYTHON_AND_COMBINATORIAL . proved |
| 122:QM-122-C54 | For declared tau0>0 and 0<=epsilon<=tau0, tau_ret=(tau0-epsilon)/(1+tau0*epsilon) lies in [0,tau0], strictly below tau0 when epsilon>0. Linking epsilon to emitted area is a model assumption, not derived gravitational backreaction. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_simplicial_backreaction.py` | PYTHON_AND_ALGEBRAIC . proved |
| 122:QM-122-C55 | The source claims Lean support for declared area counts, dimension ceilings, the chosen Page profile and clock formulas. This row has no receipted replay and does not establish physical entropy, unitarity or a new gravitational law. | ASSERTED | none -- source says PROVEN; no surviving mechanical evidence | LEAN4_PROOF . proved |
| 122:QM-122-C56 | In the declared central-force bookkeeping, opposite edge contributions cancel in total force and torque, and J_B+J_R is conserved by the update definition. These identities do not imply that every local Bianchi sum vanishes or derive emission dynamics. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_simplicial_bianchi_evaporation.py` | PYTHON_AND_ALGEBRAIC . proved |
| 122:QM-122-C57 | The declared cyclotomic parity-amplitude model checks [2]_q^2=3, [6]_q=0, vacuum normalization and selected orientation/symmetry identities on bounded spin enumerations. Its sign-valued amplitudes and specific witnesses do not establish a general spin-foam gluing or pentagon theorem. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_simplicial_bianchi_evaporation.py` | LEAN4_PROOF . proved |
| 122:QM-122-C58 | The declared rational SO(4) connection and bivector formulas preserve the checked isometries and paired global conservation identities. They do not derive local Regge field equations or continuum relativistic dynamics. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_regge_4d_tetrad_bianchi.py` | PYTHON_AND_ALGEBRAIC . proved |
| 122:QM-122-C59 | The declared ten-spin parity model computes a vacuum value 1 on the boundary of a five-simplex, whose Euler characteristic is 2. Bounded enumeration and root-of-unity identities do not prove convergence of an unspecified spin sum or a general 10j theory. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_regge_4d_tetrad_bianchi.py` | LEAN4_PROOF . proved |
| 122:QM-122-C60 | The model evaluates declared rational Gauss, vector and scalar constraint formulas. Its scalar constraint commutator is zero by commutativity of rational multiplication; the anomaly is defined relative to an induced term, not a proved operator constraint algebra. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_cauchy_tetrad_hamiltonian_constraints.py` | PYTHON_AND_ALGEBRAIC . proved |
| 122:QM-122-C61 | The source full transition matrix a(W) times the all-ones matrix on eight admissible boundary states is not unitary; the vacuum column has squared norm 8. The separately corrected diagonal model a(W)I is unitary only when \|a(W)\|=1 and does not validate the historical claim. | REFUTED BY COMPUTATION | `native/tests/finite_hilbert_boundary_hosts.rs::spin_foam_amplitudes_are_signs_and_the_transition_matrix_is_not_unitary` -- in the published transition model (finite_spinfoam, ModelVersion::Published, following the paper's H025) every admissible pair has transition 1, so the vacuum column over the 8 admissible boundaries has squared norm 8. The corrected H025 in lean4/quantum_mechanics/H025SpinfoamBoundaryUnitarity.lean, the identity channel on admissible boundaries, is ModelVersion::Corrected; its transition matrix is unitary on the admissible basis exactly for the 64 binary bulks with nonzero amplitude (`native/tests/finite_hilbert_boundary_hosts.rs::the_corrected_spin_foam_transition_is_unitary_on_the_admissible_basis`). That corrected model is not this row's claim | LEAN4_PROOF . proved |
| 122:QM-122-C62 | The declared master constraint is a nonnegative sum of squares and finite relaxation steps record its observed descent. Scalar self-commutation does not prove anomaly-free gauge or diffeomorphism operator algebra, and finite steps do not prove convergence to a physical kernel. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_master_constraint_program.py` | PYTHON_AND_ALGEBRAIC . proved |
| 122:QM-122-C63 | The declared parity-defect model has a diagonal 0/1 master action and a complementary admissibility projector on its specified basis. Its diagonal vacuum evolution agrees with that projector; no general spin-foam kernel duality or full-matrix unitarity follows. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_master_constraint_program.py` | LEAN4_PROOF . proved |
| 122:QM-122-C64 | The specified spin-copy two-to-three move intertwines the declared parity projector. The historical partition a*(P a) is bilinear and can be negative or non-real; the separate corrected partition conjugate(a)*(P a) is a nonnegative Hermitian norm. Neither model establishes general Pachner invariance of a physical spin-foam sum. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_master_constraint_program.py` | LEAN4_PROOF . proved |
| 122:QM-122-C65 | The finite rational relaxation records curvature-variance and master-constraint descent flags while preserving the declared combinatorial boundary. It establishes no general contraction rate, convergence to uniform curvature or dynamical field equation. | FINITE FIXTURE | `122_finite_hilbert_boundary_from_primitive_difference/code/tests/test_master_constraint_relaxation_curvature.py` | PYTHON_AND_ALGEBRAIC . proved |

### SRC-200 -- Inner product admission

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/200_inner_product_admission`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 200:QM_200-C0 | Band slot reserved | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [DEFINITION] . stub |
| 200:audit:QM_200-hdr-status-released | Contradicted by the same file: `version: "0.1 (Internal Stub)"`, `status: "READY_AS_INTERNAL_DRAFT — denser band fill"` and Status box `Terminal: READY_AS_INTERNAL_DRAFT_v0.1`. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 200:audit:QM_200-hdr-mechanism-inventory | None. The second mechanism-inventory table in the same file marks every one of these slots OPEN, and the open-obligations list still includes 'Declare packet-local carrier and Primitive Difference'. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 200:audit:QM_200-hdr-witnesses | No Rust exists anywhere in the packet; the Python lib directory referenced by tests, notebook, and pyproject (`qm_200_inner_product_admission_lib/`) does not exist; the only test is a tautology. Nothing replayable certif | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 200:audit:QM_200-mutation-audit | The historical audit found no library code to mutate and only a tautological test (`assert ... or True`) that could not kill a mutant. The reported 100% mutation score supplies no mutation-testing evidence. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 200:audit:QM_200-claim-code-map-C1 | The mapped claim id does not exist in the ledger (ledger has only QM_200-C0) and the mapped module does not exist on disk. This is a dangling binding, not a claim-to-code map. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-201 -- Braket section admission

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/201_braket_section_admission`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 201:QM_201-C0 | Band slot reserved | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [DEFINITION] . stub |
| 201:audit:qm201-header-released-v1.0 | None. Contradicted by the same file's body: version '0.1 (Internal Stub)', status 'READY_AS_INTERNAL_DRAFT — denser band fill'. pyproject.toml claims version 1.0.0 but its package-dir points at a nonexistent directory, s | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 201:audit:qm201-header-mechanism-inventory | None. The same file's second inventory table lists every one of these slots as OPEN, directly contradicting the filled header table. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 201:audit:qm201-header-witnesses-certifiers | Directory audit: no Python library exists (qm_201_braket_section_admission_lib absent), no Rust code exists anywhere in the packet, and the only test is a tautology. There is nothing replayable and nothing that certifies | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 201:audit:qm201-mutation-audit-100pct | The historical audit found no library directory and only a tautological test (`or True`) that could not kill a mutant. The two-line audit file does not substantiate its mutation-testing claim. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 201:audit:qm201-claim-code-map-binding | The historical audit found a broken map: claim id C1 was absent from the source ledger, which contained only QM_201-C0, and the target module was absent. The reviewer notebook import therefore supplied no executed binding evidence. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 201:audit:qm201-fig1-readout | 63,993-byte CORRUPTED PNG (invalid signature: bytes are 89 50 4E 47 0A 1A 0A — the mandatory 0x0D is missing, consistent with CRLF->LF text normalization applied to a binary; `file` reports 'data', not 'PNG image data'). | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |

### SRC-202 -- Operator algebra shadow

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/202_operator_algebra_shadow`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 202:QM_202-C0 | Band slot reserved | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [DEFINITION] . stub |
| 202:audit:QM_202-INV-cochain | None. No code exists (qm_202_operator_algebra_shadow_lib/ is absent). | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 202:audit:QM_202-INV-zerorel | None. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 202:audit:QM_202-INV-witnesses | Contradicted by inspection: the packet contains no Rust code at all and no Python library — qm_202_operator_algebra_shadow_lib/ (referenced by pyproject.toml, the test, the notebook, and docs/claim_code_map.yaml) does no | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 202:audit:QM_202-INV-completionlaw | None. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 202:audit:QM_202-DOC-mutation-audit | The historical audit found no library or mutation harness and only a tautological test that passed under any mutation. A reported 100% score over zero discriminating assertions is not mutation-testing evidence. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-203 -- Measurement problem obstruction

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/203_measurement_problem_obstruction`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 203:QM_203-C0 | Slot reserved for foundation-first primitive | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [DEFINITION] . stub |
| 203:audit:QM_203-HDR-RELEASED | None. No code, definitions, or Lean statements instantiate any inventory slot. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 203:audit:QM_203-HDR-WITNESS | None exists. The declared lib directory qm_203_measurement_problem_obstruction_lib/ is absent; the reviewer notebook's first code cell imports qm_203_measurement_problem_obstruction_core and would raise ModuleNotFoundErr | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 203:audit:QM_203-MUTAUDIT | The only test is 'assert mod is not None or True', which no mutation can kill, and there is no library code to mutate (lib dir absent). A meaningful 100%-pass mutation audit is impossible on this packet. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 203:audit:QM_203-CODEMAP | None. The mapped module does not exist on disk, and the claim id '...-C1' appears in no ledger (ledger contains only QM_203-C0). | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-204 -- Born uniqueness import boundary

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/204_born_uniqueness_import_boundary`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 204:QM_204-C0 | Band slot reserved | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [DEFINITION] . stub |
| 204:audit:QM204-HDR-STATUS-RELEASED | None. Contradicted 25 lines later by the same document: document_id QM_204, version '0.1 (Internal Stub)', status 'READY_AS_INTERNAL_DRAFT — denser band fill', and a binding status box reading 'Terminal: READY_AS_INTERNA | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 204:audit:QM204-HDR-WITNESS-CERTIFIERS | Directory listing: no qm_204_born_uniqueness_import_boundary_lib/ exists, no Rust code exists anywhere in the packet, the sole pytest is a tautology, and the reviewer notebook's first cell (`from qm_204_born_uniqueness_i | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 204:audit:QM204-HDR-MECHANISM-FILLED | None. The body's own second mechanism inventory marks Primitive Difference, carrier, ZeroRel, Observer, Witness, Residual, Quotient, and CompletionLaw all OPEN, directly contradicting the filled header table. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 204:audit:QM204-MUTATION-AUDIT-100 | The historical audit found no library directory and only a tautological test that could not kill a mutant. Its reported 100% score does not substantiate mutation-testing coverage. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 204:audit:QM204-CLAIM-CODE-MAP-C1 \* | NONE | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-205 -- Pointer basis obstruction

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/205_pointer_basis_obstruction`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 205:QM_205-C0 | Band slot reserved | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [DEFINITION] . stub |
| 205:audit:QM205-HDR-MECH | None. No code, Lean declaration, or test instantiates any slot of this inventory. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 205:audit:QM205-HDR-WITNESS | Checked on disk: qm_205_pointer_basis_obstruction_lib/ does not exist (pyproject.toml's package-dir points at it too); there is no Rust code anywhere in the packet; the single pytest is a tautology; the reviewer notebook | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 205:audit:QM205-STATUS-RELEASED | line 5 '**Date:** 2026-07-29 · **Version:** v1.0' and line 7 '**Status:** RELEASED' (the two headers span lines 5-7; RELEASED is on line 7, not 5) \* | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 205:audit:QM205-MAP-C1 | Dangling on both ends: the claim id '-C1' appears in no ledger (the ledger's only row is QM_205-C0), and the target module/directory does not exist on disk. Verified by ls and by reading the ledger. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 205:audit:QM205-MUT-AUDIT | No mutation run is possible: there is no library code to mutate and the only test is a tautology that survives every mutation of anything. The audit file is two lines with no receipt. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-206 -- Universal boundary synthesis and cochain lift

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/206_universal_boundary_synthesis_and_cochain_lift`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 206:QM206-C1 | Universal 4-tier exact cochain complex factorization of QM contact points (§1) | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/universal_boundary_synthesis.rs::the_declared_four_term_sequence_is_a_complex_but_never_exact` -- d0 kills constants on every nonempty complex, so the sequence is never exact; the failures (dim ker d0, dim H^1, dim coker d1) are (1,1,0) on the open triangle, (1,0,0) on the filled triangle and (1,0,1) on the tetrahedron boundary | [PROVEN, CONDITIONAL] |
| 206:QM206-C2 | Category-theoretic lift of L1 weights into U(1) and SU(2) non-Abelian holonomies (§1) | DECLARED | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN, CONDITIONAL] |
| 206:QM206-C3 | CPTP trace-norm contraction ratio gamma(E) invariance under cochain boundaries (§1) | DECLARED | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN, CONDITIONAL] |
| 206:QM206-C4 | Pointer basis selection is isomorphic to the zero-curvature kernel ker(d1) (§3) | REFUTED BY COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs`; `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/universal_boundary_synthesis.rs::a_pointer_basis_is_not_a_function_of_the_carrier_complex` -- one edge (dim ker d1 = 1) carries vertex dephasing, which fixes \ | [PROVEN, CONDITIONAL] |
| 206:QM206-C5 | Born rule uniqueness non-promotion fence preserved as universal cofiber obstruction (§3) | DECLARED | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [STANDARD] |
| 206:QM206-C6 | Mermin-Peres contextuality parity defect is a 2-cochain F2 holonomy (§1) | EXACT FINITE ALGEBRA | `native/src/campaigns/separating_predictions.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/noncommutative_readout_algebra.rs::the_mermin_peres_signs_are_a_nonzero_degree_two_class_on_a_closed_surface` -- holds on a declared closed 2-complex whose six faces are the contexts (F2 Betti numbers 1, 2, 1): the sign cochain is outside im d1, separated by the all-ones face functional, and no edge assignment reaches it (all 512); a carrier graph has no 2-cochains | [PROVEN, CONDITIONAL] |
| 206:QM206-C7 | Descent functor F_Descent: GTOC -> Hilb_finite is non-full and non-faithful (§2) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN] |
| 206:QM206-C8 | Physical quantum mechanics and Hilbert space geometry remain underived imports (§4) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |

### SRC-207 -- Complex phase fiber and u1 transport lift

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/207_complex_phase_fiber_and_u1_transport_lift`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 207:QM207-C1 | L1 weight distribution is phase-blind and invariant under diagonal U(1) gauge transformations (§1) | CONDITIONAL | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN] |
| 207:QM207-C2 | Complex amplitude lift requires importing an explicit S1 = U(1) phase fiber and complex involution (§1) | DECLARED | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN, CONDITIONAL] |
| 207:QM207-C3 | Relative phase between path alternatives is equivalent to loop holonomy of a U(1) connection (§2) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::two_path_intensity_is_the_l1_sum_plus_the_relative_holonomy_cross_term`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs::relative_holonomy_and_intensity_survive_every_vertex_gauge` -- existing QM_063 tests: the relative transport of two walks with common ends is the holonomy of the loop they form, gauge invariant, exact over unit Gaussian rationals; Arg is not computed | [PROVEN, CONDITIONAL] |
| 207:QM207-C4 | Hilbert space inner product and Born pairing remain un-derived by phase fiber import alone (§3) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [SCOPE FENCE] |
| 207:audit:QM207-MC-obsphase (coined; main-claim header, not in ledger) | None. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |

### SRC-208 -- Quadratic l2 readout and interference boundary

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/208_quadratic_l2_readout_and_interference_boundary`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 208:QM208-C1 | Linear L1 probabilities combine without cross-terms: P_L1 = p1 + p2 (§1) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/quadratic_readout_interference.rs::the_norm_has_no_cross_term_and_the_recombined_amplitude_does` -- the norm of a superposition over orthonormal loci is the sum of the weights for every phase, on five declared configurations | [PROVEN] |
| 208:QM208-C2 | Quadratic l2 norm readout requires importing an inner-product norm and evaluation rule (§1) | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/quadratic_readout_interference.rs::the_norm_has_no_cross_term_and_the_recombined_amplitude_does`; `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs::every_fiber_with_two_nonzero_coordinates_has_a_diagonal_twin` -- the recombined readout \ | [PROVEN, CONDITIONAL] |
| 208:QM208-C3 | Cross-term interference resource I = 2 Re(c1 c2_bar) is non-zero iff l2 norm is imported (§2) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN] |
| 208:QM208-C4 | Non-commutative operator algebras and Born rule uniqueness remain un-derived by l2 norm import (§3) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 208:audit:QM208-A1-no-interference-in-l1-without-l2 (coined; Abstract) | None. | OPEN | none -- no Lean declaration exists (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | audit: suggested |
| 208:audit:QM208-M1-ledger-canonicality (coined; ledger controls) | Direct file inspection: the paper's claim-id-body-index block is empty and the paper body contains no inline claim ledger and no claim ids; the ledger also names the paper file 'qm_208_quadratic_l2_readout_and_interferen | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-209 -- Non commutative operator algebra and contextuality

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/209_non_commutative_operator_algebra_and_contextuality`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 209:QM209-C1 | Diagonal multiplication operators commute. This is a statement about the declared diagonal observable algebra, not every operator or probabilistic contextual model that can be placed on an L1 space. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/noncommutative_readout_algebra.rs::diagonal_readouts_commute_and_the_pauli_commutators_are_exact` -- all 729 pairs of diagonal readouts with entries in {-1, 0, 2}^3 commute; the Pauli commutators, including the source's [X, Z] = -2iY, are exact | [PROVEN] |
| 209:QM209-C2 | Non-commutative operator algebra B(H) is un-derived by L1 measure data and must be imported (§2) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN, CONDITIONAL] |
| 209:QM209-C3 | The Mermin-Peres signs define a nonzero parity class in the cokernel of the observables-to-contexts incidence map. It is degree-two cohomology only after a suitable two-complex is declared; H^2 of a graph alone is zero. | EXACT FINITE ALGEBRA | `native/src/campaigns/separating_predictions.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/noncommutative_readout_algebra.rs::the_mermin_peres_signs_are_a_nonzero_degree_two_class_on_a_closed_surface` -- on a declared closed 2-complex with the six contexts as faces; H^2 of a carrier graph is zero, so the literal H^2(G, F2) with G a graph is corrected | [PROVEN, CONDITIONAL] |
| 209:QM209-C4 | Born rule uniqueness and continuous time evolution remain underived by operator algebra import (§3) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 209:audit:QM209-PKG-WITNESS (coined) | Refuting evidence: qm209_lib/ does not exist (ls confirms); no Rust source exists in the packet; notebook cell 1 (`from qm209_lib_core import *`)必fails on import; run_notebook.bat/.sh target 001_reviewer_qm_209.ipynb whi | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-210 -- Born rule postulate and state effect pairing

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/210_born_rule_postulate_and_state_effect_pairing`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 210:QM210-C1 | L1 measure theory specifies count proportions pi = wi / sum wj (§1) | FINITE COMPUTATION | `native/src/campaigns/residual_density_calculus.rs`; `native/tests/residual_density_boundary.rs::the_worked_ledger_normalises_to_a_mixed_diagonal_density`; `native/tests/residual_density_boundary.rs::ledgers_refuse_empty_negative_and_zero_mass` -- existing QM_003/QM_004 tests: a nonnegative ledger normalizes to w_i / sum w_j; empty, negative and zero-mass ledgers are refused | [PROVEN] |
| 210:QM210-C2 | On a supplied normalized state and projector, the Born pairing Tr(rho E) is linear in rho and E separately and quadratic in the amplitude representing a pure rho. The carrier and this pairing are declared inputs. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs`; `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/born_power_rule_pairing.rs::the_born_pairing_is_linear_in_the_density_and_quadratic_in_the_amplitude`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs::the_skeleton_admits_a_second_pairing_on_the_born_packet` -- quadratic in the amplitude, linear in the density matrix; the finite pairing checks admit a second pairing on the Born packet, so the Born pairing is a declared import | [PROVEN, CONDITIONAL] |
| 210:QM210-C3 | For a nonzero amplitude vector and p>0, normalized powers define a probability vector within each context. In dimension three the tested powers 1,3,4 give context-dependent ray weights, whereas the square has a context-independent normalizer. Gleason or Busch representation requires additional complete hypotheses; neither theorem is a logically exclusive route from L1 data. | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/power_rule_outcomes.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/born_power_rule_pairing.rs::every_power_rule_is_a_probability_vector_on_every_context`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/born_power_rule_pairing.rs::only_the_square_has_a_context_free_normalizer`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/born_power_rule_pairing.rs::every_power_but_the_square_is_context_dependent_in_dimension_three`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/born_power_rule_pairing.rs::in_dimension_two_power_rules_are_context_free_and_the_first_power_is_not_born` -- valid context by context only: powers 1, 3, 4 give e1 two weights in two rational contexts of Q^3, the square gives none; in Q^2 every power rule is context free and the first power is not of trace form; Gleason's theorem itself is not computed | [PROVEN] |
| 210:QM210-C4 | Continuous time dynamics and Hamiltonian generators remain un-derived by Born rule import (§3) | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 210:audit:QM210-WITNESS-CERTIFIERS | Refutation by inspection: no Rust exists anywhere in the packet; the Python chain is broken end-to-end — qm210_lib/ does not exist, pyproject package-dir points at it, the notebook's first code cell `from qm210_lib_core | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 210:audit:QM210-MUTATION-AUDIT | The 'suite' is one test whose assertion is `assert mod is not None or True` — a tautology that passes with mod=None; there is no library to mutate, so no mutation is or can be killed. 100% pass supplies zero evidence. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-211 -- Continuous unitary dynamics and l1 to qm synthesis

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/211_continuous_unitary_dynamics_and_l1_to_qm_synthesis`.

Current use: the scoped semantic reconciliation in `claims/source_inventory.yaml`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 211:QM211-C1 | A nonnegative stochastic matrix that is an l2 isometry is a permutation matrix, so no nonconstant continuous unitary path stays within the finite stochastic-isometry group. Stochastic fractional powers can exist; a supplied Hermitian generator gives U(n), not necessarily SU(n). | FINITE COMPUTATION | `omega_engine/crates_rs/omega_quantum_physics/src/stochastic_unitary_boundary.rs`; `omega_engine/crates_rs/tests/omega_lie_theory/unitary_generator_admission.rs`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/unitary_dynamics_import_boundary.rs::an_l2_isometric_stochastic_step_is_a_permutation`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/unitary_dynamics_import_boundary.rs::a_two_state_semigroup_composes_multiplicatively_and_is_isometric_only_at_the_identity`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/unitary_dynamics_import_boundary.rs::a_stochastic_step_with_positive_determinant_has_fractional_powers`; `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/unitary_dynamics_import_boundary.rs::the_swap_lies_on_a_rational_unitary_family_and_a_generated_step_need_not_be_special` -- corrected: stochastic steps can have fractional powers on continuous stochastic semigroups; the l2-isometric stochastic steps are the permutations (all 25 + 216 grid steps), so the stochastic matrices meet the unitary group in a finite group; a Hermitian generator gives U(N), not SU(N) | [PROVEN] |
| 211:QM211-C2 | The Master 5-Import Cascade visually and structurally organizes the L1 to QM transition (§2) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN] |
| 211:QM211-C3 | Quantum Mechanics over C^n is an added fiber structure over L1, separated by five independent imports (§3) | OPEN | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [PROVEN] |
| 211:QM211-C4 | Physical space-time geometry and ontology remain un-derived imports priced under AuthorityEffect: None (§4) | DECLARED | none -- the cited Lean declaration is a `True := by trivial` stub (QM_122 PAPER_CLAIM_MAP, 2026-08-19 audit) | [SCOPE FENCE] |
| 211:audit:QM211-W1-replayable-certifiers | Refuting evidence: no qm211_lib/ package exists despite pyproject.toml declaring package-dir qm211_lib; no Rust code anywhere in the packet; the single Python test is a tautology; the notebook's import cell targets the n | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |
| 211:audit:QM211-D1-mutation-audit | The historical audit found no mutation-testing artifacts and only one tautological test (`or True`) that passed regardless of mutation. Its reported 100% score supplies no mutation-testing evidence. | REFUTED BY AUDIT | none -- refuted by the 2026-08-19 adversarial audit; do not cite | audit: refuted |

### SRC-212 -- Microsoft majorana problem

Recorded origin: `coda_atlas/F004_papers/003_quantum_foundations/212_microsoft_majorana_problem`.

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| 212:QM_212-C1 | Microsoft Majorana Problem = packet gap between hardware narratives and declared finite algebra | DEFINITION | n/a -- definitional | [DEFINITION / CONSTRUCTION] |
| 212:QM_212-C2 | GF(2) residual trichotomy (Exact / ClosedResidual / OpenObstruction) under $d_1 d_0=0$ | UNTYPED | none | [DERIVED] elementary homology |
| 212:QM_212-C3 | Classification decidable by GF(2) Gaussian elimination on finite dims | UNTYPED | none | [CODE_DEMO + PROSE] |
| 212:QM_212-C4 | Refuse classification when $d_1 d_0\neq 0$ | UNTYPED | none | [DERIVED] |
| 212:QM_212-C5 | Multi-plaquette surface toys are CODE_DEMO only; not thresholds/device packets | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 212:QM_212-C6 | Kitaev $H$ / phase table are imported condensed-matter context | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 212:QM_212-C7 | Ising fusion + specialized $\mathbb{Q}(\zeta_{16})$ identities are declared algebra checks, not full MTC/physics | SCOPE FENCE | n/a -- a fence, not an empirical claim | [CODE_DEMO + SCOPE FENCE] |
| 212:QM_212-C8 | $\mathbb{Z}_2$ parity bookkeeping ≠ experimental capacitance validation | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 212:QM_212-C9 | Local Majorana/Pfaffian positivity ≠ generic FSP solved | SCOPE FENCE | n/a -- a fence, not an empirical claim | [SCOPE FENCE] |
| 212:QM_212-C10 | Hardware narratives quarantined as observer projections | SCOPE FENCE | n/a -- a fence, not an empirical claim | [Q-HELD / SCOPE FENCE] |
| 212:QM_212-C11 | LGGR on torus residual: local closed ≠ global trivial $H^1$ | UNTYPED | none | [DERIVED toy] |
| 212:QM_212-C12 | Tetron-array carriers realise $\dim H^1=0,1,2$ for disk / cylinder / torus, measured as $(E-\operatorname{rank} d_1)-\operatorname{rank} d_0$ and cross-checked against $(2\ \text{if closed else}\ 1)-\chi$ | UNTYPED | none | [CODE_DEMO + DERIVED] |
| 212:QM_212-C13 | **Self-correction.** The previous `tetron_carrier.py` has $\dim H^1=0$ at every size $T=1..4$ despite graph cycle rank $T-1$; every closed residual on it is `Exact` by construction, so it cannot exhibit a logical class | UNTYPED | none | [CODE_DEMO / RETRACTION OF CARRIER] |
| 212:QM_212-C14 | Code distance: torus $=\min(\text{rows},\text{cols})$, cylinder $=\text{rows}+1$, disk none. Per-class minimum weights on $3\times4$ torus are $3$, $4$, $7=3+4$ | UNTYPED | none | [CODE_DEMO] |
| 212:QM_212-C15 | $\Phi_1$ over GF(2) is the minimum-weight coset representative, i.e. syndrome decoding: NP-hard in general, MAX-CUT on the signed channel graph. The implementation is $2^{\operatorname{rank} d_0}$ and budget-capped; a capped search is an **upper bound**, and the terminal degrades `TypedHarmonic`→`ClosedResidual` rather than claiming exactness | UNTYPED | none | [DERIVED + COMPLEXITY FENCE] |
| 212:QM_212-C16 | The split (`Exact`/`ClosedResidual`/`OpenObstruction`) is polynomial — GF(2) Gaussian elimination, 17 ms/residual at torus $6\times6$ | UNTYPED | none | [CODE_DEMO] |
| 212:QM_212-C17 | **No $\ell^1$-vs-$\ell^2$ separation on any GF(2) parity carrier.** $\lVert v\rVert_p^p=\operatorname{wt}(v)$ for every $p$ on $\{0,1\}$ entries, so the two minimisations are identical at every Betti number; $\dim H^1\ge2$ buys **class typing**, not a norm gap | SCOPE FENCE | n/a -- a fence, not an empirical claim | [DERIVED / NON-CLAIM] |

### SRC-WDP -- Witnessed Difference Programme & Projection Obstruction

| ID | Claim | Type | Evidence | Historical source status |
| --- | --- | --- | --- | --- |
| WDP-CH03-P01 | No Sym(X)-equivariant distinguished-point selection exists on an unstructured finite set X with at least two elements. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_symmetry.py` | P; C; L:exact(no_fully_invariant_point) |
| WDP-CH03-P02 | For a finite group H acting on a finite set Y, a parameter-free H-equivariant point choice exists exactly when Y has a global H-fixed point. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_symmetry.py` | P; C |
| WDP-CH03-P03 | In the declare-then-assert grammar over a finite base with data D containing a and b, no response of at most one item separates a from b while declaring a unary form and asserting it on a does; cost-two floor mu_1 = 2. | FINITE COMPUTATION | `python/finite_qm/domain/primitive_difference.py`; `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::quotient_mass_of_a_unit_circulation_is_attained_and_dual_certified` | P; tests |
| WDP-CH04-D01 | The evaluation preorder of a declared finite comparison relation is its reflexive-transitive closure; degree-1 window (C0,C1,C2,d0,d1) certifies d1 d0 = 0. | DEFINITION | n/a -- definitional | P; C |
| WDP-CH04-D02 | In a window with norm J, Q1=C1/im(d0), kappa1([h])=d1 h, H1=ker(kappa1), Phi1=Phi_J, Gamma2=norm(d1 h)_1, R_cl=Gamma2/Phi1, and trichotomy classes ExactClass, ClosedResidual, ActiveClosureFailure. | DEFINITION | n/a -- definitional | P; C |
| WDP-CH04-P01 | The quotient defect Phi_J is independent of the chosen representative. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::raw_mass_depends_on_the_representative_but_quotient_mass_does_not` | P; tests |
| WDP-CH04-P02 | For a finite-dimensional repair space over R or C, linear repair map d0 and norm J on codomain, repair minimum is attained after quotienting by ker(d0). Feasible bounded rational polyhedral problem attains it over Q. | CONDITIONAL | n/a -- conditional | P; C |
| WDP-CH04-C01 | Stated primal-dual identity is imported finite-dimensional convex duality specialized to the declared weighted graph. | CONDITIONAL | n/a -- conditional | P |
| WDP-CH04-P03 | If d1 d0=0, kappa1 is well defined on Q1 and 0 -> H1 -> Q1 -> im(d1) -> 0 is exact, with no canonical splitting. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::cochain_dimensions_and_the_exact_trichotomy` | P; tests |
| WDP-CH04-P04 | In a finite window with d1 d0=0 and norm J, every class has exactly one diagnostic class, Phi1=0 exactly for ExactClass, and every ActiveClosureFailure class has Phi1>0. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_obstruction.py` | P; C |
| WDP-CH04-P05 | Phi1 and Gamma2 are nonnegative, Phi1=0 iff class is zero, Gamma2=0 iff class is closed, Gamma2 <= \|\|d1\|\|_{J->1} Phi1, no positive lower bound when H1 nonzero, Gamma2 equivalent norm on Q1/H1. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_obstruction.py` | P; C |
| WDP-CH04-P06 | Under the norm hypothesis of CH04-P04, if Phi1>0, the closure ratio satisfies 0 <= R_cl <= \|\|d1\|\|_{J->1}. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_obstruction.py` | P; C |
| WDP-CH04-P07 | Over Q with positive rational weights, circulation y with d0* y=0 and bounded absolute values gives <y,delta> <= Phi_{1,w}, certifying Phi_{1,w} exactly without strong duality. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_obstruction.py` | P; C |
| WDP-CH04-P08 | On filled triangle with delta=(1,1,0) over Q with unit weights, d1 d0=0, Phi1=2 at f=(0,1,0) certified by y=(1,1,-1), Gamma2=2, \|\|d1\|\|=1, R_cl=1. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_obstruction.py` | P; C |
| WDP-CH04-P09 | Restricting edge field to subcomplex never raises Phi1, attaching 2-simplices leaves Phi1 unchanged, equal-weight subdivision leaves Phi1 unchanged. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_complex_growth.py` | P; C |
| WDP-CH04-P10 | Over Q with positive rational weights, 0 <= Phi_{1,w}([delta]) <= \|\|delta\|\|_{1,w}; optimal circulation saturates weights on support of optimal residual. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::quotient_mass_of_a_unit_circulation_is_attained_and_dual_certified` | P; tests |
| WDP-CH04-P11 | For two directed paths p, q with common endpoints in oriented graph with positive rational weights, gamma=p-q is circulation, Delta=<gamma,delta> unchanged by repairs, \|Delta\| <= c_gamma Phi_{1,w}([delta]). | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::closed_holonomy_is_gauge_invariant_and_open_transport_is_endpoint_covariant` | P; tests |
| WDP-CH05-D01 | A quantum-capable package consists of a graph, weights, complex carrier C^N, transports U, covariant difference nabla, and inner product, all explicitly declared. | DEFINITION | n/a -- definitional | P; C |
| WDP-CH05-P01 | Under declared U(1) gauge action, covariant difference transforms covariantly at target vertex. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::covariant_difference_is_gauge_covariant_edgewise` | P; tests |
| WDP-CH05-P02 | The declared connection Laplacian L_U = nabla* W nabla is Hermitian and positive semidefinite. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::connection_laplacian_is_hermitian_psd_and_reproduces_the_dirichlet_energy` | P; tests |
| WDP-CH05-P03 | On finite oriented simplicial complex delta^{k+1} delta^k = 0, degree-k window has well-defined kappa^k, exact sequence 0 -> H^k -> Q^k -> im(delta^k) -> 0, Gamma_{k+1} <= \|\|delta^k\|\| Phi_k. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_simplicial_branch.py` | P; C |
| WDP-CH05-P04 | On every finite oriented graph vertex sum of d0* x vanishes, d0* x = rho solvable only if rho sums to zero; delta^2 delta^1 = 0 on 3-simplices. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_simplicial_branch.py` | P; C |
| WDP-CH05-P05 | Pauli assignment e->I, x->sigma_x, z->sigma_z, xz->sigma_y is projective representation of Z2xZ2 with nontrivial class in H^2(Z2xZ2; U(1)). | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_projective.py` | P; C |
| WDP-CH05-P06 | For six-vertex triangulation of real projective plane, H^2 with rational coefficients is zero while H^2 with F2 coefficients is F2. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_simplicial_branch.py` | P; C |
| WDP-CH05-P07 | For finitely many linear maps A_a out of finite-dimensional inner-product space and positive weights W_a, H = sum A_a* W_a A_a is Hermitian PSD and H psi = 0 iff A_a psi = 0 for all a. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_truncation.py` | P; C |
| WDP-CH05-P08 | For commutative ring R, N>=1 and c in R with N c != 0, no N x N matrices satisfy AB - BA = c I_N because trace of commutator is zero. | EXACT FINITE ALGEBRA | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_structure_constants_are_antisymmetric_close_and_satisfy_jacobi` | P |
| WDP-CH05-P09 | For N>=2 and omega primitive root of unity, shift X and clock Z generate projective representation of Z_N x Z_N with cocycle order exactly N in H^2(Z_N x Z_N; U(1)). | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_projective.py` | P |
| WDP-CH05-P10 | Standard basis with three bases in dim 3 and four bases in dim 4 are complete sets of d+1 MUBs satisfying sum over rank-1 projectors tr(rho Pi) Pi = rho + tr(rho) I. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_family_counts_gram_identity_and_real_independence` | P |
| WDP-CH05-P11 | For odd N the N^2 phase-point operators A(q,k) = X^q Z^k P Z^{-k} X^{-q} are Hermitian with trace 1, orthogonal, and reconstruct rho with W_rho in Q(omega). | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_expansion_reconstructs_traceless_hermitian_matrices_exactly` | P |
| WDP-CH05-P12 | For odd N>=3 phase-point values of rho_0 and rho_+ are nonnegative while rho_M = m m^T/2 with m = e_1 - e_{N-1} has W(0,0) = -1/N, giving signed valuation. | FINITE COMPUTATION | `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs::gell_mann_expansion_reconstructs_traceless_hermitian_matrices_exactly` | P |
| GEN-WDP-46 | For rational D and Q with B = im D, K = ker Q, H = B cap K: raw soundness is H = 0, quotient soundness is K subseteq B, and both mean K = 0. Additional measurement minima are dim H, dim K - dim H, and dim K. Retraction Pi yields Born distribution. | FINITE COMPUTATION | `atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_observer_completion.py`; `omega_engine/crates_rs/tests/omega_quantum_physics/po000_projection_retraction_born_conformance.rs::test_retraction_pi_out_pops_born_rule` | [PROVEN — finite rational observer completion] §10.6; tests |

## Non-claims

This projection records the currently admitted scope of each source claim.
It does not turn a historical source label, finite fixture or artifact inventory
into a general theorem or a physical realization. Remaining obligations are
recorded in [claims/gap_register.yaml](claims/gap_register.yaml).

`AuthorityEffect: None.`

```

## `atlas/archive/quantum_like_files/references.md`

- original: `atlas/archive/quantum_like_files/references.md`
- sha256: `002d8e85f66f61a56fd00fc82525f50c69f80d03dbe4c3f65a96f68388ed4889`
- words: 1211

```markdown
# References for "The fermion sign on finite graphs"

Companion to [fermion_sign_on_finite_graphs.md](fermion_sign_on_finite_graphs.md). The paper names no file; this page does.

## Records

Every record of the fermion-sign stage of `dag/derivation_dag.json` (41), with the section that treats it, its recorded status, the tag the paper uses, and the declarations and Rust checks the record cites. Lean paths are under `lean4/`; Rust paths are under `code/rust/`. Statuses are as recorded; this draft changes none.

| Record | Section | Status | Tag | Proof-checker declarations | Rust |
| --- | --- | --- | --- | --- | --- |
| FSP-CAR-DYNAMICS-NONUNIQUE | 1 | PROVED_PROSE | Derived (prose) | — | — |
| FSP-CAR-EXTERIOR-FOCK | 1 | PROVED_PROSE | Derived (prose) | — | — |
| FSP-AVERAGE-SIGN-DEFINITION | 2 | DEFINITION | Supplied | — | — |
| FSP-JORDAN-WIGNER-HOP-SIGN | 2 | COMPUTATIONALLY_CHECKED | Witnessed | — | `jordan_wigner_hop_sign.rs::hop_sign_is_the_product_of_the_two_car_parities_on_six_modes` |
| FSP-SIGN-ESTIMATOR-VARIANCE | 2 | PROVED_PROSE | Derived (prose) | — | — |
| FSP-SIGNED-HOPPING-PATH-SERIES | 2 | PROVED_PROSE | Derived (prose) | — | — |
| FSP-RATIONAL-QUOTIENT-NORMAL-FORM | 3 | PROVED_PROSE | Derived (prose) | `NormalFormLaws.lean::integral_sound`<br>`NormalFormLaws.lean::integral_idempotent`<br>`NormalFormLaws.lean::integral_complete` | — |
| FSP-SWITCHING-NORMAL-FORM | 3 | PROVED_LEAN | Derived | `SwitchingNormalForm.lean::normal_sound`<br>`SwitchingNormalForm.lean::same_class_iff`<br>`SwitchingNormalForm.lean::numChord_identity`<br>`SwitchingNormalForm.lean::normalForms_length`<br>`SwitchingNormalForm.lean::normalForms_nodup`<br>`SwitchingNormalForm.lean::mem_normalForms_iff` | — |
| FSP-INVOLUTION-PAIR-CANCELLATION | 4.1 | PROVED_LEAN | Derived | `MeronClusterInvolution.lean::meron_pair_exact_cancellation`<br>`MeronClusterInvolution.lean::fixed_point_contradiction`<br>`FrustratedSpectrumObstruction.lean::bipartite_pair_exact_cancellation`<br>`MeronCharacter.lean::unequal_three_term_cancellation`<br>`MeronCharacter.lean::observable_doublet_counterexample` | — |
| FSP-MERON-CHARACTER-CANCELLATION | 4.2 | PROVED_LEAN | Derived | `MeronCharacter.lean::meron_orbit_cancels`<br>`MeronCharacter.lean::zero_meron_orbit_positive`<br>`MeronCharacter.lean::compression_preserves_partition` | — |
| FSP-FREE-TRIANGLE-REPRESENTATION | 4.3 | COMPUTATIONALLY_CHECKED | Witnessed | `FrustratedSpectrumObstruction.lean::disjoint_spectra_obstructs_involution`<br>`FrustratedSpectrumObstruction.lean::disjoint_pair_residual_nonzero` | `fsp_euler_paths.rs::free_triangle_has_six_unpairable_negative_paths` |
| FSP-GIN-EQUAL-WEIGHT-PAIRING | 4.3 | COMPUTATIONALLY_CHECKED | Witnessed | `FermionGinCore.lean::involution_pair_cancels_sign` | `fsp_euler_paths.rs::ring_four_negative_paths_match_equal_weight_partners` |
| FSP-HUBBARD-PROTECTED-REPRESENTATIONS | 5 | CONDITIONAL | Derived, conditional | `FermionSignHubbardProtected.lean::FermionSignHubbardProtected.hubbard_determinant_positivity_is_restricted`<br>`FermionSignHubbardProtected.lean::FermionSignHubbardProtected.not_unconditional_positivity`<br>`FermionSignHubbardProtected.lean::FermionSignHubbardProtected.half_filled_bipartite_weight_nonneg`<br>`FermionSignHubbardProtected.lean::FermionSignHubbardProtected.attractive_weight_nonneg` | — |
| FSP-MASTER-DICHOTOMY-REFUTED | 6 | REFUTED | Refuted | `FrustratedSpectrumObstruction.lean::disjoint_spectra_obstructs_involution`<br>`MeronCharacter.lean::unequal_three_term_cancellation`<br>`FermionSignAll.lean::package_mechanization_total` | — |
| FSP-TROYER-WIESE-REDUCTION | 6 | IMPORTED_ASSUMPTION | Supplied | — | — |
| FSP-EFFICIENT-SAMPLING-OBLIGATIONS | 6, 8 | OPEN | Open | — | — |
| FSP-BF-2GROUP-SIGN-CLAIM | 7, 8 | OPEN | Open | `BfCocycleObstruction.lean::BfCocycleObstruction.normalized_cocycle`<br>`BfCocycleObstruction.lean::BfCocycleObstruction.cocycle_identity`<br>`BfCocycleObstruction.lean::BfCocycleObstruction.normalized_coboundary_at_generator`<br>`BfCocycleObstruction.lean::BfCocycleObstruction.not_a_normalized_coboundary`<br>`BfCocycleObstruction.lean::BfCocycleObstruction.generator_sign_survives_rephasing`<br>`BfCocycleObstruction.lean::BfCocycleObstruction.no_normalized_rephasing_makes_all_signs_positive` | — |
| FSP-CDT-FOLIATION-POSITIVITY | 7, 8 | OPEN | Open | — | — |
| FSP-COBORDISM-INTRINSIC-SIGN | 7, 8 | OPEN | Open | `SignedTriangleSwitching.lean::SignedTriangleSwitching.parity_invariant`<br>`SignedTriangleSwitching.lean::SignedTriangleSwitching.switching_normal_form`<br>`SignedTriangleSwitching.lean::SignedTriangleSwitching.positive_switching_iff`<br>`SignedTriangleSwitching.lean::SignedTriangleSwitching.negative_cycle_obstruction`<br>`SignedTriangleSwitching.lean::SignedTriangleSwitching.edge_product_is_cycle_sign`<br>`SignedTriangleSwitching.lean::SignedTriangleSwitching.explicit_negative_cycle`<br>`SignedTriangleSwitching.lean::SignedTriangleSwitching.balanced_negative_edges_are_removable` | — |
| FSP-DIRAC-KAHLER-SPINFOAM-CLAIM | 7, 8 | OPEN | Open | — | — |
| FSP-DISCRETE-WDW-CONSTRAINT | 7, 8 | OPEN | Open | `ConstraintKernelProjector.lean::ConstraintKernelProjector.constraint_symmetric`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.kernel_characterization`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.projector_idempotent`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.projected_vector_satisfies_constraint`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.projector_fixes_exactly_kernel`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.projection_residual_orthogonal_to_kernel`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.nontrivial_kernel`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.constraint_is_indefinite`<br>`ConstraintKernelProjector.lean::ConstraintKernelProjector.constraint_is_not_projector` | — |
| FSP-FIBONACCI-ANYON-DATA | 7 | IMPORTED_ASSUMPTION | Supplied | — | — |
| FSP-FRACTON-MOBILITY | 7 | IMPORTED_ASSUMPTION | Supplied | — | — |
| FSP-HINGE-LINEON-SIGN-CLAIM | 7 | COMPUTATIONALLY_CHECKED | Witnessed | `FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.hinge_path_preserves_relative_order`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.hinge_path_exchange_impossible`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.discrete_ivt_zero`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.hinge_lineon_exchange_collision_obstruction`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.hinge_lineon_worldline_permutation_sign_trivial`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.nonabelian_hinge_commutator_curvature_obstruction`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.decoupled_foliated_lineon_sign_free`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.y_junction_collision_free_exchange_exists`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.y_junction_exchange_induces_negative_sign`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.foliated_lineon_axis_conservation_forbids_branch_exchange`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.anticommuting_mat2x2_commutator_trace_neg_two`<br>`FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.noncommuting_su2_positive_commutator_trace_counterexample` | `foliated_fracton_lineon.rs`<br>`foliated_fracton_lineon_test.rs` |
| FSP-IMAGINARY-MU-REAL-DET | 7 | IMPORTED_ASSUMPTION | Supplied | `FermionSignImaginaryMuRealDet.lean::staggered_adjoint`<br>`FermionSignImaginaryMuRealDet.lean::det_real_of_involution`<br>`FermionSignImaginaryMuRealDet.lean::two_flavor_nonneg`<br>`FermionSignImaginaryMuRealDet.lean::staggered_det_pos`<br>`FermionSignImaginaryMuRealDet.lean::gamma_hermitian_negative`<br>`FermionSignImaginaryMuRealDet.lean::centerSum_periodic` | — |
| FSP-KITAEV-HONEYCOMB-SOLUTION | 7 | IMPORTED_ASSUMPTION | Supplied | `KitaevSectorBlock.lean::KitaevSectorBlock.flux_involution`<br>`KitaevSectorBlock.lean::KitaevSectorBlock.hopping_involution`<br>`KitaevSectorBlock.lean::KitaevSectorBlock.flux_commutes_hopping`<br>`KitaevSectorBlock.lean::KitaevSectorBlock.project_commutes_hopping`<br>`KitaevSectorBlock.lean::KitaevSectorBlock.sector_decomposition`<br>`KitaevSectorBlock.lean::KitaevSectorBlock.restricted_hopping`<br>`KitaevSectorBlock.lean::KitaevSectorBlock.sectors_distinct` | — |
| FSP-LATTICE-ANOMALY-INFLOW | 7, 8 | OPEN | Open | `FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.hopping_covariant`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.det_transport`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.chiral_fixed_basis_det`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.schur_covariant`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.cs_chain_variation`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.slab_three_cs`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.slab_four_cs`<br>`FermionSignLatticeAnomalyInflow.lean::FermionSignLatticeAnomalyInflow.phase_times_det_ne` | — |
| FSP-LATTICE-WESS-ZUMINO-SUSY | 7, 8 | OPEN | Open | `FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.fermionParity_sq`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.supercharge_sq_zero`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.superchargeAdj_sq_zero`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.supercharge_anticommutes_parity`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.superchargeAdj_anticommutes_parity`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.susyHamiltonian_eq_fromBlocks`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.susyHamiltonian_commutes_parity`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.supercharge_commutes_susyHamiltonian`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.superchargeAdj_commutes_susyHamiltonian`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.hermSupercharge1_hermitian`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.hermSupercharge2_hermitian`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.hermSupercharge1_sq`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.hermSupercharge2_sq`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.hermSupercharge_anticomm`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.bosonBlock_quadForm_eq_sum_sq`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.bosonBlock_quadForm_nonneg`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.fermionBlock_quadForm_nonneg`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.boson_eq_fermion_trace`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.supertrace_susyHamiltonian_eq_zero`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.boson_to_fermion_eigenstate`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.fermion_to_boson_eigenstate`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.boson_partner_ne_zero`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.wz2SiteBlock_boson_eq_fermion`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.wz2SiteBlock_det`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.leibnizCubicDefect3_witness`<br>`FermionSignLatticeWessZuminoSusy.lean::FermionSignLatticeWessZuminoSusy.brokenSupercharge_sq_ne_zero` | — |
| FSP-LAUGHLIN-EXCHANGE-PHASE | 7 | IMPORTED_ASSUMPTION | Supplied | `LaughlinRootAmbiguity.lean::LaughlinRootAmbiguity.two_distinct_exchange_roots`<br>`LaughlinRootAmbiguity.lean::LaughlinRootAmbiguity.monodromy_not_injective`<br>`LaughlinRootAmbiguity.lean::LaughlinRootAmbiguity.roots_at_third_filling` | — |
| FSP-MAJORANA-CLIFFORD-PARITY | 7 | IMPORTED_ASSUMPTION | Supplied | `MajoranaCliffordParity.lean::MajoranaCliffordParity.CARFamily.gamma_star`<br>`MajoranaCliffordParity.lean::MajoranaCliffordParity.CARFamily.gamma_ac`<br>`MajoranaCliffordParity.lean::MajoranaCliffordParity.CARFamily.generated_algebra`<br>`MajoranaCliffordParity.lean::MajoranaCliffordParity.CARFamily.occupation_sq`<br>`MajoranaCliffordParity.lean::MajoranaCliffordParity.CARFamily.localParity_pair`<br>`MajoranaCliffordParity.lean::MajoranaCliffordParity.CARFamily.parity_action`<br>`MajoranaCliffordParity.lean::MajoranaCliffordParity.parity_superselection_not_forced` | — |
| FSP-NICOLAI-MAP-CLAIM | 7, 8 | OPEN | Open | — | — |
| FSP-PACHNER-INVARIANCE-CLAIM | 7 | PROVED_LEAN | Derived | `FiniteGroupPachner.lean::FiniteGroupPachner.face_is_in_a_facet`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.local_facets_have_five_vertices`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.facet_counts`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.one_boundary_skeleton`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.two_boundary_skeleton`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.three_boundary_skeleton`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.nonflat_boundary_has_no_extension`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.oneFillingEquiv`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.pachner_one_five`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.pachner_two_four`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.pachner_three_three`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.glued_one_five`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.glued_two_four`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.glued_three_three`<br>`FiniteGroupPachner.lean::FiniteGroupPachner.unnormalized_one_five_iff` | — |
| FSP-QCD-CHEMICAL-POTENTIAL-DET | 7 | IMPORTED_ASSUMPTION | Supplied | `FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.det_conj_by_involution`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.gamma5_mu_intertwine_det_conj`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.gamma5_real_mu_det_conj`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.gamma5_zero_mu_det_im_zero`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.gamma5_imag_mu_det_im_zero`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.diracMu_gamma5_adjoint`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.diracMu_det_conj`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.staggeredDiracMu_gamma5_adjoint`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.staggeredDiracMu_det_conj`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3ClockLink_unitary`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3ClockLink_det`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3ClockLink_trace_im_ne_zero`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3FugacityDirac_gamma5_intertwine`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3FugacityDirac_det_at_two`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3FugacityDirac_det_at_half`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su3FugacityDirac_complex_det_witness`<br>`FermionSignQcdChemicalPotentialDet.lean::FermionSignQcdChemicalPotentialDet.su2DiagLink_block_det_im_zero`<br>`StrongCouplingAreaLaw.lean::FQCD.assembledWilsonDiracChemPotMatrix_gamma5_intertwine`<br>`StrongCouplingAreaLaw.lean::FQCD.assembledWilsonDiracChemPotMatrix_det_inv_eq_star`<br>`StrongCouplingAreaLaw.lean::FQCD.assembledWilsonDiracChemPotMatrix_intertwining_and_phase_quenched_positivity` | — |
| FSP-REGGE-DEFICIT-ACTION | 7 | IMPORTED_ASSUMPTION | Supplied | `ReggeFiniteAction.lean::ReggeFiniteAction.deficit_expansion`<br>`ReggeFiniteAction.lean::ReggeFiniteAction.area_linearity`<br>`ReggeFiniteAction.lean::ReggeFiniteAction.flat_deficits_give_zero`<br>`ReggeFiniteAction.lean::ReggeFiniteAction.same_deficit_area_split`<br>`ReggeFiniteAction.lean::ReggeFiniteAction.zero_action_does_not_imply_flat`<br>`ReggeFiniteAction.lean::ReggeFiniteAction.declared_areas_change_action` | — |
| FSP-SU2-ADJOINT-REAL-DET | 7 | IMPORTED_ASSUMPTION | Supplied | `FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.su2AdjointMatrix_center_blind`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.su2AdjointMatrix_transpose_mul_self`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.su2AdjointMatrix_det_eq_norm_cube`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.su2AdjointMatrix_det_one`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.antiunitary_intertwiner_det_conj`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.antiunitary_intertwiner_det_im_zero`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.antiunitary_intertwiner_two_flavor_nonneg`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.chargeConj4_intertwines_gamma4d`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.wilsonDiracAdjoint4_intertwined`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.wilsonDiracAdjoint4_det_conj`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.wilsonDiracAdjoint4_det_im_zero`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.reality_not_positivity_witness`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.skew2_det_eq_pfaffian2_sq`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.majorana_pfaffian2_sign_flip`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.skew4_det_eq_pfaffian4_sq`<br>`FermionSignSu2AdjointRealDet.lean::FermionSignSu2AdjointRealDet.majorana_pfaffian4_sign_flip` | — |
| FSP-THETA-TERM-COMPLEX-WEIGHT | 7 | IMPORTED_ASSUMPTION | Supplied | `FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.quarter0`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.quarter1`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.quarter2`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.quarter3`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.quarter4`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.mulNegI_eq_gMul`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.phaseProduct`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight00`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight10`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight20`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight30`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight01`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight11`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight21`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.weight31`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.im01`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.im11`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.im21`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.im31`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.im11_ne`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.im31_ne`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.re21`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.notPositive21`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.positive01`<br>`FermionSignThetaTermComplexWeight.lean::FermionSignThetaTermComplexWeight.charge1PositiveOnlyAtZero` | — |
| FSP-TRIALITY-CENTER-PROJECTION | 7, 8 | OPEN | Open | — | — |
| FSP-U1-WILSON-ACTION | 7 | PROVED_LEAN | Derived | `FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.fsp_u1_wilson_action`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.wilsonAction_gauge_invariant`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.wilsonAction_nonneg`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.loopHolonomy_gaugeAct`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.holonomy_gaugeAct`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.linkOfAngle_gaugeAngle`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.wilsonAction_linkOfAngle`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.wilsonAction_eq_zero_iff`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.wilsonAction_nonneg_needs_beta`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.hypercubicWilson_gauge_invariant`<br>`FermionSignU1WilsonAction.lean::FermionSignU1WilsonAction.hypercubicWilson_nonneg` | — |
| FSP-WILSON-DIRAC-GAMMA5 | 7 | IMPORTED_ASSUMPTION | Supplied | — | — |
| FSP-WITTEN-INDEX-INVARIANCE | 7 | IMPORTED_ASSUMPTION | Supplied | `WittenPairing.lean::WittenPairing.paired_trace`<br>`WittenPairing.lean::WittenPairing.weight_independent` | — |
| FSP-XCUBE-FRACTON-MODEL | 7 | IMPORTED_ASSUMPTION | Supplied | — | — |

## Added in this draft

| Paper section | Evidence | What it checks |
| --- | --- | --- |
| 4.1 | [`lean4/FermionSignOrbits.lean`](lean4/FermionSignOrbits.lean) `involution_sum_zero` | Signed sum over any list that a sign-reversing map permutes is zero |
| 4.1 | same file, `unequal_cancellation` | $+2-1-1=0$ |
| 4.2 | same file, `orbit_sum`, `meron_reduction`, `signed_sum_nonneg` | Per-orbit sum is 0 or $2^k$; summed over a list of graphs with natural weights it equals the meron-free sum and is nonnegative |
| 2 | [`code/sign_controls.rs`](code/sign_controls.rs) `small.sample_bound` | 10,194 samples at sign 19/27 and 1% error |
| 3 | `sign_controls.rs` `gauge.*` | The five occupation-basis gauge cases of the table, with shortest odd-cycle lengths 4, 4, 6 |
| 3 | `sign_controls.rs` `small.cycle_rank` | $\lvert E\rvert-\lvert V\rvert+c$ for ring, chain, star, triangle |
| 4.2 | `sign_controls.rs` `meron.*` | 256 / 1,296 / 192 / 57 / 199 / 384, character law on all configurations, $Z=912$ two ways |
| 5 | `sign_controls.rs` `aux.*` | $\det T=1$; pairing and nonnegativity on all 256 half-filled ring fields; $d_\uparrow=d_\downarrow$ on all 64 attractive triangle fields; signs of the two negative witnesses recomputed from the model |

The Rust program has no dependencies and uses its own exact big integers; rational inputs are cleared by a known positive scale, so signs and equalities are exact. A sensitivity check made while writing it: with the ring bonds in unsorted order the Suzuki product changes and the mask-15721 witness no longer has a negative spin determinant, so the check depends on the declared bond order (the order the source model uses).

## Reproduce

From the repository root:

``​`text
rustc --edition 2021 -O atlas/archive/fermion_sign_on_finite_graphs/code/sign_controls.rs -o sign_controls
./sign_controls                       # prints 26 "ok" lines, then "all 26 checks passed"
lean atlas/archive/fermion_sign_on_finite_graphs/lean4/FermionSignOrbits.lean
``​`

The Lean file uses core Lean 4.35.0 only (no Mathlib). Its axiom report lists `propext` and `Quot.sound`, and `Classical.choice` for `signed_sum_nonneg`; there is no `sorry`.

Rechecked for this draft with Lean 4.35.0 (core only, each file compiled standalone, no errors, no `sorry`): `MeronCharacter.lean`, `MeronClusterInvolution.lean`, `SignedTriangleSwitching.lean`, `FrustratedSpectrumObstruction.lean`, `FermionGinCore.lean`, `SwitchingNormalForm.lean`, `NormalFormLaws.lean`. Rerun for this draft with cargo (release): `code/rust/tests/fsp_euler_paths.rs` (free triangle and four-site ring pairing, 2 passed) and `code/rust/src/fsp/tests/jordan_wigner_hop_sign.rs` (1 passed). The Mathlib-dependent files (`FermionSignHubbardProtected.lean` and the lattice gauge files of section 7) and the other Rust tests the records cite were not rerun.

## Sources in the archive

This paper replaces, for reading purposes, three earlier folders in `atlas/archive/papers/core/`: `000_meron_sign_problem` (the four-site fixture; its language-model pilot is not carried over), `001_hubbard_sign_problem` (occupation gauges and determinant sectors) and `fsp` (normal forms, pairing experiments, the stage's records). The model definitions replayed in `sign_controls.rs` follow `fsp/code/sign_sql/exact_models.py` (`meron_database`, `meron_transfer_trace`, `occupation_hubbard`, `gauge_obstruction`, `kinetic_matrix`, `auxiliary_hubbard`). The 2026-11-14 numerical attempts of section 6 are recorded outside the repository; their arithmetic is floating point.

## Literature

- S. Chandrasekharan and U.-J. Wiese, Meron-cluster solution of fermion sign problems, Phys. Rev. Lett. 83 (1999) 3116.
- M. Troyer and U.-J. Wiese, Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations, Phys. Rev. Lett. 94 (2005) 170201.
- J. E. Hirsch, Discrete Hubbard-Stratonovich transformation for fermion lattice models, Phys. Rev. B 28 (1983) 4059.
- F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953) 143.
- M. Alford, A. Kapustin and F. Wilczek, Imaginary chemical potential and finite fermion density on the lattice, Phys. Rev. D 59 (1999) 054502.

```
