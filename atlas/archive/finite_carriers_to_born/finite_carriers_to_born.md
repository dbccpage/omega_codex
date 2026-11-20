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
