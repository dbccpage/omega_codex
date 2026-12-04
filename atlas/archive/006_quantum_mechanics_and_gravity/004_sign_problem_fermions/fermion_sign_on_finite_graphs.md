# The fermion sign on finite graphs

Draft 0.2.0 for the author's review, 2026-12-04.

Every claim below carries one tag.

- **Derived**: proved. A proof-checker result is said so, with the exact scope the checker covers. A prose proof is said so.
- **Witnessed**: checked by an exact finite computation in integers or rationals, with the instance stated. A witness is not a proof of the general statement.
- **Supplied**: a definition, a modelling choice, or a result brought in from the literature, named as such.
- **Open**: stated as a target; not established here.
- **Refuted**: shown false as stated, with the counterexample given.

A claim that holds only under supplied hypotheses is marked **Derived, conditional on** those hypotheses. The companion references page links every claim to its record, its proof-checker statement and its code. This paper names no file.

## Abstract

A fermionic partition function is a positive number. Its terms need not be. When the trace is written as a sum over paths in a chosen basis, the exchange of identical fermions can put a negative sign on a path, and an estimator that samples by absolute weight pays for the cancellation. We record, on small graphs and in exact arithmetic, where that sign comes from, when a change of presentation removes it, and when it does not.

Three mechanisms remove signs here, each under stated conditions. A diagonal sign gauge removes every negative hop exactly when every closed configuration cycle is even; on a fixed labelled graph the gauge classes have a canonical representative fixed by the chord signs. A weight-preserving, sign-reversing map that permutes a finite set of paths cancels their signed sum; summed over breakup graphs this gives the meron-cluster reduction, which leaves only the meron-free graphs. On a four-site periodic chain the reduction gives $Z=912$ from 1,296 configurations, 192 of them negative, and a direct transfer-matrix trace with no clusters gives the same number. In the auxiliary-field form of the Hubbard model, the particle-hole relation at half filling on a bipartite graph and the spin symmetry of the attractive model make every field weight nonnegative; outside those conditions we give exact fields with negative weight, on a doped ring and on a triangle.

Three negative results bound what these mechanisms mean. A many-fermion exchange cycle obstructs every diagonal gauge even on a tree, the three-leaf star, once two fermions of one spin share it. Zero signed sum does not need a pairing, and a pairing need not preserve an observable. The claim that every finite system either has a polynomial-time sign-cancelling involution or is NP-hard is refuted: the free triangle has no equal-weight pairing in its occupation basis and is solved by one diagonalization. No result here gives an efficient sampler, and none bears on the worst-case hardness results that are supplied from the literature.

## 1. Scope and what is supplied

The paper covers the 41 records of the fermion-sign stage of the derivation graph. Their recorded statuses are: 5 proved in the proof checker, 5 proved in prose, 4 computationally checked, 1 conditional, 1 definition, 14 imported, 10 open and 1 refuted. Sections 2 to 6 treat the 16 records about finite graphs. Section 7 lists the 25 records about lattice gauge fields, supersymmetry, topological phases and gravity, most of which are imported or open. Section 8 lists the open records.

This draft adds two proof-checker statements that earlier records left in prose (sections 4.1 and 4.2) and an exact replay of the numerical claims of sections 3, 4.2 and 5, recomputed from the model definitions rather than read from stored values. The numbers of sections 2 and 4.3 come from existing exact tests; the companion page says which of those were rerun.

The starting data are **Supplied**:

- **Modes and statistics.** An $N$-dimensional complex inner-product carrier $V$ with orthonormal basis $e_1,\dots,e_N$, and its exterior algebra (dimension $2^N$). Creation $c_i^\dagger = e_i\wedge-$ and interior annihilation $c_i$ satisfy $\{c_i,c_j\}=0$ and $\{c_i,c_j^\dagger\}=\delta_{ij}$ (**Derived** in prose). Choosing the exterior algebra rather than the symmetric one is the fermionic postulate; identifying modes with spin-½ particles needs the spin-statistics theorem, which is outside this finite setting.
- **A Hamiltonian.** The anticommutation relations constrain the operators, not the dynamics: $H=0$, free hopping $-t\sum c_i^\dagger c_j$ and the Hubbard operator are distinct Hermitian number-conserving operators on the same modes (**Derived** in prose, with the two-site Hubbard matrix computed by hand). Hermiticity, number conservation, the hopping graph, the truncation to one- and two-body terms and the interaction $U$ are admissions in every record below.
- **A presentation.** A basis (occupation, one-body eigenbasis, auxiliary field), a time slicing, and the weights it induces. A sign belongs to a presentation, not to the partition function.

## 2. Where the sign comes from

**The hop sign.** Order the modes. On an occupation bitmask, the hop $c_b^\dagger c_a$ carries the sign $(-1)^{m}$ with $m$ the number of occupied modes strictly between $a$ and $b$, and this equals the product of the Jordan–Wigner parities of the annihilation and the creation step (**Witnessed**: every one of the $2^6$ states and every ordered pair of 6 modes). The general Jordan–Wigner map between spin chains and fermion modes is **Supplied**.

**The path series.** Let $H$ be finite and self-adjoint with $H_{xx}=V_x$ and $H_{xy}=-a_{xy}(-1)^{\varepsilon_{xy}}$, $a_{xy}>0$, $\varepsilon$ symmetric. For $\beta\ge 0$ and $E^\ast\ge\max_x V_x$, put $K=E^\ast I-H$. Then

$$Z=\operatorname{Tr}e^{-\beta H}=e^{-\beta E^\ast}\sum_{m\ge 0}\frac{\beta^m}{m!}\sum_{\text{closed paths of length } m}\ \prod_j K_{x_{j+1}x_j},$$

and every nonzero closed term has sign $(-1)^{\sum\varepsilon}$ along its path (**Derived** in prose). The sign of a term is a property of the supplied magnitudes, parities and basis. Trotter slicing and its error are a separate step.

**The price of a sign.** For weights $W(c)$ in a declared presentation put $\langle\mathrm{Sign}\rangle = Z/Z_{\mathrm{abs}}$ with $Z=\sum\sigma(c)|W(c)|$ and $Z_{\mathrm{abs}}=\sum|W(c)|$; when $Z>0$, $\Delta f=-(\beta N)^{-1}\log\langle\mathrm{Sign}\rangle\ge0$ and $\langle\mathrm{Sign}\rangle=e^{-\beta N\Delta f}$ by definition (**Supplied**, a definition). With $M_s$ independent samples from $|W|/Z_{\mathrm{abs}}$ the sign mean has variance $(1-\langle\mathrm{Sign}\rangle^2)/M_s$, so relative error $\epsilon$ needs $M_s\ge(1-\langle\mathrm{Sign}\rangle^2)/(\epsilon^2\langle\mathrm{Sign}\rangle^2)$ (**Derived** in prose). For example, at $\langle\mathrm{Sign}\rangle = 19/27$ and $\epsilon=1/100$ this is 10,194 samples (**Witnessed**). Exponential decay of $\langle\mathrm{Sign}\rangle$ in $\beta N$ is a hypothesis ($\Delta f$ bounded below uniformly), not a theorem, and the bound concerns direct reweighting with independent samples only. $Z_{\mathrm{abs}}$ is an operational ensemble, not in general a physical bosonic system.

## 3. Diagonal sign gauges

**The criterion.** Multiplying basis vectors by $\pm1$ changes the sign of an off-diagonal entry $H_{xy}$ by $g_xg_y$. A gauge that makes every off-diagonal entry nonpositive exists exactly when every closed cycle of the configuration graph carries an even number of positive entries. For general graphs this is the balance theorem for signed graphs (**Supplied**, Harary 1953). On one three-cycle it is **Derived** in the proof checker: switching preserves the cycle parity, the switched representative is $(+,+,\text{parity})$, a positive switching exists iff the parity is even, and an odd cycle obstructs every switching.

**The normal form.** For a fixed labelled finite graph with a supplied spanning forest, vertex switching has a canonical representative that is zero on the forest and determined by the chord signs; the classes are enumerated without duplicates and there are $2^{|E|-|V|+c}$ of them (**Derived** in the proof checker). This is a normal form for diagonal switching only. It is not a normal form under arbitrary many-body basis changes.

**The occupation basis of the Hubbard model.** With $t=1$ and spin-up modes ordered before spin-down modes (**Witnessed**, every state of each sector, shortest obstruction found by search on the signed double cover):

| Graph | Sector | States | Diagonal gauge |
| --- | --- | ---: | --- |
| 4-site open chain | 2 up, 1 down | 24 | exists |
| 4-site ring | 2 up, 1 down | 24 | none; odd cycle of length 4 |
| 4-site ring | 2 up, 2 down | 36 | none; odd cycle of length 4 |
| 3-leaf star (a tree) | 1 up, 1 down | 16 | exists |
| 3-leaf star (a tree) | 2 up, 1 down | 24 | none; odd cycle of length 6 |

The star has no loop in its site graph. The obstruction comes from the configuration graph: two up fermions exchange places through the centre in six hops, and the exchange carries an odd number of Jordan–Wigner signs. So the absence of spatial cycles does not prevent a many-fermion exchange obstruction (**Witnessed**, this instance). With one fermion of each spin there is no same-spin exchange and the gauge exists.

**A quotient normal form.** For $d_0\in\mathbb Q^{m\times n}$ and $W=\operatorname{im}d_0$, subtracting multiples of the nonzero reduced row-echelon rows of $d_0^{\mathsf T}$ gives a map $N_W$ that is sound, idempotent and complete for $x\sim y\iff x-y\in W$, and does not depend on the generating matrix (**Derived** in prose; the three laws are **Derived** in the proof checker for the fixed integral image $\operatorname{span}(1,2)\subset\mathbb Z^2$). $N_W$ is not a least-ℓ¹ representative: for $\operatorname{span}(1,2)$ and $x=(1,0)$ it returns a vector of ℓ¹ norm 2 while the minimum is 1.

## 4. Cancellation by pairing

### 4.1 The pairing lemma

Let a finite list of configurations carry integer signed weights $f(c)$, and let a map $\tau$ permute the list with $f(\tau c)=-f(c)$. Then $\sum_c f(c)=0$ (**Derived** in the proof checker, for any list and any such $\tau$; added in this draft). Proof: permuting the list does not change the sum, so $\sum f = \sum f\circ\tau = -\sum f$. Earlier records proved only the cancellation of one pair, $w(c)\sigma(c)+w(\tau c)\sigma(\tau c)=0$, and that a weight-preserving sign-reversing involution has no fixed point (**Derived** in the proof checker); summing the pairs was prose.

Two limits (**Derived** in the proof checker). Zero signed sum does not need a pairing: $+2-1-1=0$ with no equal-weight pair. And a cancelling doublet can carry a nonzero observable numerator, $1+(-1)=0$ while $1\cdot1+(-1)(-1)=2$, so an observable survives the reduction only if it is invariant under $\tau$.

### 4.2 Meron clusters

Let a breakup graph $g$ have clusters $C_1,\dots,C_k$; its configurations are the $2^k$ cluster orientations $s\in\{\pm1\}^k$. Two properties are **Supplied** by the cluster model: every configuration of $g$ has the same weight magnitude $W_0(g)>0$, and the sign obeys the character law $\operatorname{sgn}(g,s)=\prod_j s_j^{I_j}$ with $I_j\in\{0,1\}$. A cluster with $I_j=1$ is a meron. Under these,

$$\sum_s\operatorname{sgn}(g,s)=\prod_j\Big(\sum_{s_j=\pm1}s_j^{I_j}\Big)=\begin{cases}0 & \text{if some } I_j=1,\\ 2^k & \text{otherwise,}\end{cases}$$

(**Derived** in the proof checker, for unit weight and any list of flags), and summing over graphs,

$$Z=\sum_g W_0(g)\sum_s\operatorname{sgn}(g,s)=\sum_{g\text{ meron-free}}2^{k(g)}W_0(g)\ \ge 0$$

(**Derived** in the proof checker for any finite list of graphs with natural-number weights; added in this draft). The two supplied properties are where the model enters; they do not follow from the clusters being disjoint.

**The four-site fixture.** Spinless fermions on a periodic chain of four sites, a checkerboard split with four time slices and eight two-site plaquettes, each plaquette broken up horizontally or vertically, at the parameter $q=3$ where both breakup weights equal 1 (**Supplied**, the model). Building every cluster and every orientation and computing each configuration's fermionic exchange sign directly gives (**Witnessed**):

| Quantity | Value |
| --- | ---: |
| Breakup graphs | 256 |
| Configurations | 1,296 |
| Negative configurations | 192 |
| Graphs with a meron cluster | 57 (384 configurations, 192 negative; every orbit sums to 0) |
| Graphs without a meron cluster | 199 (912 configurations, all positive) |
| Configurations violating the character law | 0 |
| Signed sum $Z$ | 912 |
| Average sign | $912/1296=19/27$ |
| Occupation-basis transfer-matrix trace, no clusters | 912 |

So the character law and equal weights hold on every configuration of this fixture, and the reduction and the direct trace agree. This is one fixture; it shows nothing about how the meron-free count grows with size.

### 4.3 When no pairing exists in the chosen basis

**The free triangle.** Three sites, $t=1$, $U=0$, two fermions, $\beta=2$, three Euler slices. The occupation-basis expansion has 27 paths; 6 are negative, all of weight $8/27$, and the positive weights are $4/9$ and $1$, so no negative path has an equal-weight partner (**Witnessed**). If the weight spectra of the negative and positive paths are disjoint, no weight-preserving sign-reversing involution exists (**Derived** in the proof checker). Yet in the one-body eigenbasis $H$ is diagonal with energies $\{-1,-1,2\}$ and $Z=2e^2+e^{-4}$ (**Witnessed**: the power sums $0,6,6$ fix the characteristic polynomial $(x+1)^2(x-2)$). The sign here is a property of the basis, not of the system. Frustration alone does not imply disjoint weight spectra or hardness.

**The four-site ring.** $U=0$, two spin-up fermions, $\beta=3/2$, four Euler slices: all 32 negative paths are matched to disjoint positive paths of exactly equal rational weight within one weight fibre (**Witnessed**). The match is made on enumerated weight fibres, not by a symmetry that preserves spectators, so it does not preserve general observables, and enumerating paths grows exponentially.

## 5. Protected determinant sectors

**The presentation (Supplied).** The particle-hole centred Hubbard interaction $U\sum_i(n_{i\uparrow}-\tfrac12)(n_{i\downarrow}-\tfrac12)$ is decoupled at each site and time slice by a discrete field $s=\pm1$ with $\cosh\lambda=(h+h^{-1})/2=e^{\Delta\tau U/2}$, $h=e^\lambda$, coupled to $n_\uparrow-n_\downarrow$ for $U>0$ and to $n_\uparrow+n_\downarrow-1$ for $U<0$. Each bond carries the factor with diagonal entries $(r+r^{-1})/2$ and off-diagonal entries $(r-r^{-1})/2$, $r=e^{\Delta\tau t/2}$, and the kinetic matrix $T$ is the product over the sorted bonds followed by the same product in reverse. The slice matrices are $B_{\ell\sigma}=zTD_{\ell\sigma}$ with $D$ diagonal in $h^{\pm s}$ and fugacity $z$, $P_\sigma$ is their ordered product, and the field weight is $d_\uparrow d_\downarrow$ with $d_\sigma=\det(I+P_\sigma)$, after a positive global scalar is removed. All inputs $r,h,z$ below are rational, so every entry is exact.

**Half filling on a bipartite graph.** Each bond factor has determinant 1, so $\det T=1$. With $\eta=\pm1$ on the two sublattices, $\eta R_b\eta=R_b^{-1}$ for every bond, and the palindromic order gives $\eta T\eta=T^{-1}$. At $z=1$ this yields $P_\downarrow=\eta(P_\uparrow^{\mathsf T})^{-1}\eta$, hence $d_\downarrow=d_\uparrow/\det P_\uparrow$ with $\det P_\uparrow=h^{\sum s}>0$, and $d_\uparrow d_\downarrow=d_\uparrow^2/\det P_\uparrow\ge0$ (**Derived** in prose). The last step, from the relation and $\det P_\uparrow>0$ to nonnegativity, is **Derived** in the proof checker over any ordered field; the relation itself is a hypothesis there, not derived from the transfer matrices. On the four-site ring with two slices, $r=3/2$, $h=2$, $z=1$: $\det T=1$, and all 256 fields satisfy $\det P_\uparrow>0$ and $d_\downarrow=d_\uparrow/\det P_\uparrow$ exactly, so none has negative weight (**Witnessed**).

**Attractive interaction on any graph.** For $U<0$ the field enters both spins with the same sign, so $P_\uparrow=P_\downarrow$ and the weight is $h^{-\sum s}d_\uparrow^2\ge0$, on every graph, bipartite or not (**Derived** in prose; the step from equal determinants and a nonnegative prefactor to a nonnegative weight is **Derived** in the proof checker). On the triangle with two slices, $r=3/2$, $h=2$, $z=3/2$, all 64 fields have $d_\uparrow=d_\downarrow$ (**Witnessed**).

**Outside both conditions (Witnessed).** Repulsive, four slices, $r=2$, $h=8$:

| Graph | Fugacity | Field mask | $d_\uparrow$ | $d_\downarrow$ |
| --- | --- | ---: | --- | --- |
| 4-site ring (bipartite, doped) | $z=2$ | 15721 | $>0$ | $<0$ |
| triangle (not bipartite) | $z=1$ | 1281 | $>0$ | $<0$ |

Each is one field with negative weight, which is all that is needed to show the protection is conditional. The proof checker holds these two pairs of determinants as stored numbers and checks their signs; this draft recomputes them from the model. Neither witness says how often negative fields occur or how the average sign behaves.

**What protection does not give.** Nonnegative weights remove the sign from the estimator. They do not by themselves give fast mixing, bounded variance of observables, or polynomial cost. The full-Fock trace that should equal the sum of field weights was checked on a two-site bond in the source records; it is not replayed in this draft.

## 6. What does not follow

**The master dichotomy is refuted.** The claim was that every finite quantum system either admits a certified sign-eliminating involution found in polynomial time or is an NP-hard sign obstruction. It fails as stated (**Refuted**): NP-hardness is a property of input families, not of one system; the free triangle has no equal-weight involution in its occupation basis yet is solved by one diagonalization (section 4.3); and zero signed mass need not come from an involution ($+2-1-1$).

**Worst-case hardness (Supplied).** Troyer and Wiese (2005): deciding whether a three-dimensional $\pm J$ Ising spin glass has ground energy below a threshold, which is NP-complete, reduces in polynomial time to estimating the thermal energy of the frustrated quantum model $-\sum J_{ij}\sigma^x_i\sigma^x_j$ at $\beta J\ge N\ln2+\ln(12N)$. A deterministic polynomial estimator for that family would give P = NP; a randomized one, NP ⊆ BPP. This is a statement about a model family under a precision promise. It is not formalized here, is not a reduction to the Hubbard model, and does not make any fixed finite system or every fermionic Hamiltonian intractable.

**Efficient sampling is open.** Canonical sign representatives, finite cancellation and nonnegative determinant weights do not establish an efficient sampler or a general solution (**Open**). A claim of that kind needs a stated model family, input size, transformation cost, estimator variance, normalization and a mixing or sampling bound.

**Two further attempts (2026-11-14).** Both used floating-point arithmetic and so are numerical results, not witnesses in the sense of this paper. First, at half filling on a bipartite graph, sublattice switching sends $K\to-K$ and gives, for every field, a weight proportional to $c^n e^{-\lambda\sum s}\det(I+cB)\det(I+c^{-1}B)$ in the fugacity $c$; on the unit circle $|c|=1$ this is a nonnegative number times one global phase (**Derived**, an algebraic identity; the imaginary-chemical-potential route it gives is known from the literature, **Supplied**). Second, the conjecture that the zeros of the grand partition function in $c$ stay on the negative real axis, which would have turned that route into two-sided bounds at real doping, fails on larger clusters below an ordering temperature, and it fails in the same way for the classical lattice gas at $t=0$, so the cause is charge order, not the fermion sign (numerical). Expanding the intensive free energy over connected clusters removes the volume from the cost but not the temperature: around an ordered reference it works where the order is gapped, which is already sign-free, and fails where a Fermi surface is present (numerical). Neither attempt changes any status in this paper.

**Containerless pushforwards and continuum Coulomb hardness (2026-12-04).** Over nonnegative integer weights, a finite fiber pushforward vanishes if and only if every weight in the fiber is zero (**Derived**), whereas over signed integers nonzero weights can cancel identically while the total unsigned weight remains positive (**Derived**). Extending bipartite obstruction analysis to induced contact graphs, replacing one ferromagnetic two-hop Heisenberg link around a square plaquette by a single antiferromagnetic three-hop link yields an odd nine-cycle that admits no two-coloring and escapes bipartite sign protection, whereas four two-hop links form a two-colorable eight-cycle (**Derived**). Under continuum subspace reduction, projecting a symmetric quadratic form onto a trial subspace supplies only a variational upper bound on its minimum eigenvalue unless a uniform positive lower bound on the orthogonal complement is supplied, in which case exact square completion bounds mixed coupling by a quadratic loss (**Derived**; an explicit two-by-two countermodel shows a positive trial energy alongside negative full-space energy when complement gap protection is absent, **Witnessed**). External continuum results establish that approximating the ground-state energy of clamped-nuclei spinful continuum Coulomb systems with binary or unit nuclear charges is QMA-hard with unit promise gap (**Supplied**), leaving universal sign removal across interacting fermionic families unresolved (**Open**).

## 7. Other records of the stage

These records sit in the same stage because each concerns a sign or a phase in a weight. Most are imported results or targets. The table gives what is in hand.

| Topic | Tag | What is in hand |
| --- | --- | --- |
| Majorana operators $\gamma_{2j-1}=c_j+c_j^\dagger$, $\gamma_{2j}=-i(c_j-c_j^\dagger)$ generate the Clifford algebra; parity is $\prod(-i\gamma_{2j-1}\gamma_{2j})$ | Supplied | The proof checker covers a CAR-conditional family; parity superselection is a physical postulate |
| U(1) Wilson action $\beta_g\sum_p(1-\operatorname{Re}U_p)$ | Derived | Gauge invariant under every local U(1) transformation and nonnegative for $\beta_g\ge0$, for any finite plaquette family (proof checker) |
| $\gamma_5$-hermiticity of the Wilson–Dirac operator; real $\det D_W$; two-flavour square nonnegative | Supplied | A single-flavour determinant can be negative; none of the three is a proof-checker theorem here |
| Chemical potential: $\det D(\mu)^\ast=\det D(-\mu^\ast)$ | Supplied | The conjugation identity is in the proof checker for finite matrices; it shows $\det D(\mu)$ is in general complex at real $\mu\ne0$ |
| Imaginary chemical potential: $\det D(i\mu_I)$ real; two flavours nonnegative | Supplied | Real-determinant and staggered positivity lemmas in the proof checker for finite bipartite blocks; continuation to real $\mu$ is extrapolation |
| $\theta$-term: weight $e^{-i\theta Q}$ nonreal for generic $\theta$ | Supplied | Only a four-index Gaussian-integer table is checked |
| SU(2) adjoint fermions: $\det D_{\mathrm{adj}}$ real | Supplied | The 3×3 adjoint representation of unit quaternions and its determinant are in the proof checker; reality is not positivity, and one Majorana flavour gives a Pfaffian whose sign can change |
| Witten index $\operatorname{Tr}(-1)^Fe^{-\beta H}=n_B(0)-n_F(0)$ | Supplied | Pairing is supplied by a shared spectral list, not derived from a supercharge |
| Kitaev honeycomb: fluxes commute with $H$; quadratic in each flux sector | Supplied | One gauge-controlled hopping block is checked; no lattice, projection or flux sum |
| Laughlin quasihole exchange phase $\pi/m$ | Supplied | Only the algebraic non-uniqueness of exchange roots is checked, which does not refute the result |
| Fibonacci anyons: $d_\tau=(1+\sqrt5)/2$, dense braid group | Supplied | A source sentence calling $d_\tau$ rational is false and is not used |
| X-cube degeneracy $2^{2L_x+2L_y+2L_z-3}$; fracton mobility | Supplied | No stabilizer computation here; no sign consequence |
| Lineons confined to one hinge cannot exchange without collision | Witnessed (as recorded) | The order-preservation and collision lemmas on one hinge are in the proof checker; no fermionic fracton Hamiltonian or path weights exist, so no sign-free claim follows |
| Regge deficit action $\sum_hA_h\varepsilon_h$ | Supplied | Algebraic deficit identities only; convergence to Einstein–Hilbert is from the literature |
| Finite-group flat connections on the 4D Pachner pairs | Derived | Normalized counts agree for every finite group on the 1–5, 2–4 and 3–3 pairs and every fixed flat boundary (proof checker); untwisted model only |
| Lattice anomaly inflow, Wess–Zumino supersymmetry, Nicolai map, triality projection, BF 2-group signs, cobordism sign, discrete Wheeler–DeWitt positivity, CDT positivity, spin-foam positivity | Open | See section 8 |

## 8. Open records

1. Efficient sampling: a stated model family with input size, cost, variance and mixing bounds.
2. Lattice anomaly inflow on a finite slab. One tested candidate does not realize it, as expected: on open Wilson slabs the gauge change acts by a diagonal similarity, so every determinant tested is gauge invariant by construction.
3. A finite-lattice Wess–Zumino model with an exact supersymmetry algebra. Only the $\mathbb Z_2$-graded block algebra is checked.
4. A lattice Nicolai map whose Jacobian is the fermion determinant.
5. Centre projection of fractional-triality quark paths.
6. Postnikov-class control of 2-group sign anomalies in BF theory. Only a $\mathbb Z_2$ cochain model with one non-coboundary is checked.
7. A cobordism-intrinsic sign. Only switching on one three-cycle is classified.
8. Nonnegativity of a discrete Wheeler–DeWitt operator. Only a declared integer constraint model with a kernel projector is checked.
9. A sign-free positive transfer matrix from the CDT foliation.
10. Nonnegative spin-foam weights from Dirac–Kähler fermions.

## 9. What this paper establishes

On finite graphs, in exact arithmetic: the fermion sign is a property of a presentation; a diagonal gauge removes it exactly when configuration cycles are even, and many-fermion exchange can make a cycle odd on a tree; a sign-reversing permutation of the paths cancels their sum, and the meron reduction follows from two supplied model properties, which hold on every configuration of the four-site fixture; particle-hole and spin symmetry protect the auxiliary-field weights under the stated conditions and fail outside them on explicit fields. It does not establish a sampler, a scaling law or a hardness result for any family. The added fiber-pushforward, nine-cycle non-bipartite contact, and Schur-complement results remain exact algebraic boundaries on finite models, while continuum Coulomb ground-state QMA-hardness with binary or unit nuclear charges is recorded as an external supplied ceiling.
