# Title: Two Ships, One Compression

## Prompts

---

### Prompt 1 — Two Ships, Many Comparisons

Two ships, A and B, begin separated.

Ship B is near an object conventionally described as a black hole.

Each ship contains a clock, a person, a sandwich and a camera continuously recording the other ship.

The ships reunite.

Ship A records one year of internal changes. Its occupant has aged one year and its sandwich has decomposed.

Ship B records one hour of internal changes. Its occupant has aged one hour and its sandwich remains fresh.

At reunion, each participant can inspect both local histories and both reciprocal observation records.

Treat these records as stipulated experimental data.

Now forget the black hole, distances, trajectories and all external geometric descriptions.

Do not introduce an external time container.

Determine the least mathematical structure necessary to represent and reconcile the surviving records.

Next, introduce a second experiment.

Each ship independently admits one of two settings and records one of two outcomes.

At reunion, their joint records exhibit uniform local marginals and correlations that violate the CHSH inequality.

Do not introduce quantum mechanics.

Determine the precise obstruction to representing these records in a single positive joint assignment.

Compare this obstruction with the mathematical problem of reconciling the unequal histories.

Are these two instances of a common mathematical construction?

If so, construct it and prove the relationship.

If not, identify the exact structural difference.

Next, introduce finite nonnegative observation weights and their square-root representation. Preserve all original observation proportions.

Investigate what additional structure is required for composition, transformation, phase-sensitive distinctions and reconstruction.

Finally, introduce operations whose order may affect the observed result, and multiple paths of comparison whose records may disagree.

At each stage:

1. Admit only the structure required by the experiment.
2. Identify the witnessed distinction.
3. Identify the obstruction to preserving or reconciling it.
4. Construct the smallest adequate extension.
5. Forget all unnecessary structure.
6. Prove what survives forgetting.
7. Construct finite countermodels to unjustified conclusions.

Do not assume spacetime, gravity, Hilbert spaces, quantum mechanics, manifolds, external observers or global coordinates.

Do not assume that these experiments share a universal mathematical mechanism.

Discover whether they do.

If a common calculus exists, construct it from the experimental requirements and establish its mathematical properties.

If it does not exist, establish the obstruction to its existence.

Use exact finite mathematics wherever possible.

The objective is not to reinterpret existing physical theories. The objective is to discover the minimum mathematics required by the observations themselves.

Lastly, give an improved and more subtle version of this prompt for the next step in our research.

---

## Responses

---
### Kimi V3.1 Pro

## 1. The unequal histories

Two distinctions are essential throughout:

1. **Representing consistent records** is not the same as **finding a particular global extension** of those records.
2. “Minimal” is relative to the operations that must be supported. A structure needed only for composition should not be read back into the initial records.

### Minimal record structure

For each ship $i\in\{A,B\}$, retain a local ordered history

$$
H_i=(E_i,<_i,d_i),
$$

where:

- $E_i$ is a chain of recorded events; a finite chain suffices for any finite inspection;
- $d_i$ assigns nonnegative durations between successive recorded events;
- the total local durations satisfy

$$
\sum_e d_A(e)=T_A=1\ \mathrm{year},
\qquad
\sum_e d_B(e)=T_B=1\ \mathrm{hour}.
$$

The clock, occupant and sandwich are additional local processes indexed by the same $H_i$. Their agreement requires no further time variable.

The camera records add relations

$$
O_{A\leftarrow B}\subseteq E_A\times E_B,
\qquad
O_{B\leftarrow A}\subseteq E_B\times E_A,
$$

where, for example, $(u,v)\in O_{A\leftarrow B}$ means that $A$’s record event $u$ displays $B$’s event $v$. Reunion supplies cross-references between these relations and the two local histories. It does **not** supply an equation $T_A=T_B$.

The endpoint comparison yields

$$
\rho=\frac{T_A}{T_B}\neq 1.
$$

A constant $\rho$ is sufficient only if the camera records exhibit a single uniform rate conversion. Otherwise the records require monotone comparison maps, or simply the relations above. Endpoint totals alone do not determine those maps: for every $\lambda>0$,

$$
h_\lambda(s)=T_B\left(\frac{s}{T_A}\right)^\lambda
$$

has the same endpoints but a different intermediate comparison.

### The only global extension that fails

Suppose the records also identify a common start $S$ and reunion $R$. The histories can then be compressed into two arrows

$$
a:S\longrightarrow R,\qquad b:S\longrightarrow R
$$

with additive duration labels

$$
\tau(a)=T_A,\qquad \tau(b)=T_B.
$$

A single **unit-speed time potential** would be a vertex function $\phi$ satisfying

$$
\tau(a)=\phi_R-\phi_S,
\qquad
\tau(b)=\phi_R-\phi_S.
$$

Such a $\phi$ exists only if $T_A=T_B$. Equivalently, the cycle $ab^{-1}$ has nonzero additive label

$$
\Delta_\tau=T_A-T_B\neq 0.
$$

Thus $\Delta_\tau$ obstructs that optional potential representation. It does **not** make the records inconsistent. One simply retains two distinctly labelled histories instead of identifying them.

There is also no probabilistic obstruction: a joint probability space containing the entire stipulated record tuple exists trivially, even as a one-point space.

**What survives forgetting:** local orders, local durations, the camera cross-references, $\rho$, and—when the two-arrow encoding applies—the cycle discrepancy $\Delta_\tau$. No metric, global coordinate, constant camera rate or geometric explanation survives as a logical necessity.

---

## 2. The CHSH records

Let $A_0,A_1,B_0,B_1$ be $\pm1$-valued counterfactual outcome variables, and write

$$
C_{xy}=\mathbb E[A_xB_y],\qquad x,y\in\{0,1\}.
$$

Use the CHSH combination

$$
S=C_{00}+C_{01}+C_{10}-C_{11}.
$$

To show that the obstruction is not caused by zero probabilities, consider the following exact finite empirical model. In bit outcomes $a,b\in\{0,1\}$, define

$$
p_{xy}(a,b)=
\begin{cases}
\dfrac{7}{16},&a\oplus b=xy,\\[4pt]
\dfrac{1}{16},&a\oplus b\neq xy.
\end{cases}
$$

Every context distribution is strictly positive and normalized. Every local marginal is $1/2$. The correlators are

$$
C_{00}=C_{01}=C_{10}=\frac34,
\qquad
C_{11}=-\frac34,
$$

and therefore

$$
S=3.
$$

### Precise global-extension obstruction

A single joint assignment means a nonnegative distribution

$$
P(a_0,a_1,b_0,b_1)
$$

on the $16$ joint assignments, such that each observed $p_{xy}$ is obtained by marginalizing $P$ over the two unobserved variables.

For every individual assignment, the corresponding $\pm1$ numbers satisfy

$$
\begin{aligned}
s
&=A_0B_0+A_0B_1+A_1B_0-A_1B_1\\
&=A_0(B_0+B_1)+A_1(B_0-B_1)\\
&\in\{-2,2\}.
\end{aligned}
$$

Indeed, either $B_0=B_1$ or $B_0=-B_1$, and in each case one term vanishes. Averaging over any nonnegative $P$ consequently gives

$$
-2\leq \mathbb E_P[s]\leq 2.
$$

But marginalization requires $\mathbb E_P[s]=S=3$, a contradiction.

Hence:

> The obstruction is nonexistence of a nonnegative normalized global measure with the stipulated pairwise marginals. It is not a lack of local consistency, not a lack of strict local positivity, and not merely a support inconsistency.

The shared variables are crucial. If one is allowed to replace $A_0$ in context $(0,0)$ and $A_0$ in context $(0,1)$ by unrelated context-indexed variables, a product construction over the four contexts trivially exists. That construction no longer expresses the requested counterfactual joint assignment.

---

## 3. Relationship between the two obstructions

They fit a common **extension schema**, but they are not the same mathematical obstruction.

A general extension problem has the form

$$
\text{find }G\in\mathcal G
\quad\text{such that}\quad
\rho_b(G)=s_b
\ \text{for every local context }b,
$$

where $s_b$ are the local records and $\rho_b$ are the stipulated comparison or restriction maps.

- **Unequal histories:** $\mathcal G$ consists of possible vertex potentials $\phi$, and $\rho_e(\phi)=\phi_{t(e)}-\phi_{s(e)}$. The obstruction is an additive cycle equation. Positivity and normalization play no role.
- **CHSH:** $\mathcal G$ is the simplex of global probability measures, and each $\rho_{xy}$ is marginalization. The obstruction belongs to convex feasibility; positivity and normalization are essential.
- **Actual versus counterfactual:** the two histories both actually occur. CHSH concerns alternative settings that were not jointly admitted on the same run, together with a demand that their outcomes be margins of shared counterfactual variables.

The independence can be demonstrated exactly:

| Duration data | Contextual data | Duration potential | Global CHSH distribution |
|---|---|---:|---:|
| Equal durations | Independent fair outcomes, $S=0$ | Exists | Exists |
| Unequal durations | Independent fair outcomes, $S=0$ | Fails | Exists |
| Equal durations | The $S=3$ model above | Exists | Fails |
| Unequal durations | The $S=3$ model above | Fails | Fails |

Therefore neither phenomenon implies the other, and their obstructions are not equivalent.

<details>
<summary>The extremal parity model looks more like path holonomy, but this does not generalize</summary>

For the extremal model with weight $1/2$ precisely when $a\oplus b=xy$, and zero otherwise, any global support assignment would have to satisfy

$$
a_0\oplus b_0=0,\qquad
a_0\oplus b_1=0,
$$

$$
a_1\oplus b_0=0,\qquad
a_1\oplus b_1=1.
$$

Taking the XOR sum gives $0=1$, because every variable occurs twice. This can be viewed as a $\mathbb Z_2$-valued cycle inconsistency.

However, the $S=3$ model has full support in every context. Its obstruction concerns numerical weights, not support. Consequently, general CHSH infeasibility cannot be reduced without loss to group-valued path holonomy.
</details>

So a common local-to-global language exists, but the data do not establish a common physical or numerical mechanism.

---

## 4. Nonnegative weights and square roots

### Weighted sets are already sufficient

A finite observation record is a weighted set

$$
w:X\longrightarrow\mathbb R_{\geq0},
\qquad
Z=\sum_{i\in X}w_i>0,
\qquad
p_i=\frac{w_i}{Z}.
$$

Its square-root representation is simply

$$
\psi_i=\sqrt{w_i},
\qquad
p_i=\frac{\psi_i^2}{\sum_j\psi_j^2}.
$$

For normalized weights, $\sum_i\psi_i^2=1$. No phase, vector-space addition or linear evolution is implied.

For the CHSH experiment, the minimal representation is four contextwise vectors

$$
\psi^{(xy)}(a,b)=\sqrt{p_{xy}(a,b)}.
$$

Nothing requires a single vector spanning all four contexts.

### Composition

Three different operations must not be conflated:

- **Exclusive recorded alternatives:** weights add.
- **Independent components:** weights multiply,

  $$
  (w\otimes v)_{ij}=w_i v_j.
  $$

- **Sequential stochastic transformation:** a column-stochastic matrix $M$ acts by

  $$
  p'_j=\sum_iM_{ji}p_i.
  $$

The square roots of independent product weights multiply coordinatewise:

$$
\sqrt{w_i v_j}=\sqrt{w_i}\,\sqrt{v_j}.
$$

Thus product weighted sets are sufficient for independent composition. A tensor product of linear spaces becomes useful only if one additionally demands bilinear or linear extension beyond product states.

The exact transformation induced on square roots by $M$ is

$$
\psi'_j=
\sqrt{\sum_iM_{ji}\psi_i^2}.
$$

This is generally **nonlinear** in $\psi$. Therefore square roots do not imply linear dynamics.

If one separately demands a linear map $L$ on $\psi$ that preserves total squared weight for every input, then

$$
\|L\psi\|_2^2=\|\psi\|_2^2.
$$

Polarization implies

$$
L^{*}L=I
$$

in the complex case, or $L^{T}L=I$ in the real case. This norm-preserving linear structure is a consequence of the stronger demand, not of the observation proportions alone.

### Phase-sensitive distinctions

Assigning

$$
\alpha_i=\sqrt{w_i}\,e^{i\theta_i}
$$

leaves every original proportion unchanged:

$$
p_i=\frac{|\alpha_i|^2}{\sum_j|\alpha_j|^2}.
$$

But if no operation ever distinguishes the $\theta_i$, those phases should immediately be forgotten.

Phases become record-supported only when, for example, two paths have fixed individual weights but their recombined weight depends on an additional comparison. Even then, complex numbers are not automatically necessary:

- Two outcomes such as constructive and destructive recombination can be represented by **real signed amplitudes**:

  $$
  W_\pm=r^2+s^2\pm2rs.
  $$

- A continuous cosine dependence

  $$
  W(\theta)=r^2+s^2+2rs\cos\theta
  $$

  requires a circle of relative comparisons, but can be represented by vectors in a real plane. Complex scalar notation is an economical equivalent, not a logical necessity.

Coherent recombination is also a new composition law:

$$
W_{\mathrm{rec}}
=
\left|\sum_p\alpha_p\right|^2,
$$

whereas merely exclusive, distinguishable alternatives obey

$$
W_{\mathrm{exclusive}}=\sum_p|\alpha_p|^2.
$$

Applying the first rule indiscriminately would change the original proportions.

### Square roots alone cannot remove the CHSH obstruction

Suppose one tried to place a global amplitude $\Psi(z)$ on each of the $16$ joint CHSH assignments. Forgetting amplitudes by

$$
P(z)=\frac{|\Psi(z)|^2}{\sum_u|\Psi(u)|^2}
$$

still produces a nonnegative global distribution. If the observed context probabilities are its marginals, the preceding CHSH proof again gives $S\leq2$.

Thus phases in a global $\Psi$ do not help. An amplitude representation must instead change the extension problem—for example, by using context-dependent operations and denying that all four context distributions arise by marginalization of one global $P$.

<details>
<summary>Exact reconstruction example: what modulus-square records do and do not recover</summary>

Consider

$$
\alpha_\theta=\frac{1}{\sqrt2}(1,e^{i\theta}).
$$

The original weights are $p_0=p_1=1/2$ for every $\theta$, so they determine no relative phase.

Two additional phase-sensitive records can use

$$
q_+=\frac12|\alpha_0+\alpha_1|^2
=\frac{1+\cos\theta}{2},
$$

and

$$
r_+=\frac12|\alpha_0+i\alpha_1|^2
=\frac{1-\sin\theta}{2}.
$$

These give

$$
\cos\theta=2q_+-1,\qquad
\sin\theta=1-2r_+,
$$

and hence determine the relative phase in this two-component example.

Using only $q_+$ would not suffice, because $\theta$ and $-\theta$ give the same value. Moreover, for every linear modulus-square observation,

$$
\alpha\longmapsto e^{i\chi}\alpha
$$

leaves all records unchanged. Global phase therefore remains gauge and should be forgotten.
</details>

---

## 5. Order-dependent operations and disagreeing paths

### Order dependence

The smallest general structure is a transformation semigroup: operations compose associatively, but need not commute. Linearity is unnecessary.

For example, on two probability states define the deterministic reset maps

$$
R_0=
\begin{pmatrix}
1&1\\
0&0
\end{pmatrix},
\qquad
R_1=
\begin{pmatrix}
0&0\\
1&1
\end{pmatrix}.
$$

Then

$$
R_1R_0=R_1,\qquad R_0R_1=R_0,
$$

so the two orders give different final states. This model is finite, real, nonnegative and phase-free. Hence noncommutation alone implies neither complex amplitudes nor an inner-product space.

### Path dependence

If comparisons are not invertible, the minimal structure is a category: distinct paths may simply be distinct morphisms.

If comparisons are invertible and compose along reversed paths, use the path groupoid of a finite graph. For an edge $e:u\to v$, let its comparison be

$$
T_e:V_u\longrightarrow V_v,
$$

extended functorially to paths.

A global comparison frame consists of maps $F_u$ satisfying

$$
F_vT_e=F_u
$$

for every edge. Consequently,

$$
T_e=F_v^{-1}F_u,
$$

so every loop comparison must be the identity. Conversely, if every loop is trivial, path comparisons between two vertices are path-independent, and a frame can be constructed using paths from a chosen base vertex.

Therefore:

> A nontrivial loop comparison, or holonomy, is precisely an obstruction to this kind of global frame.

Under a change of local representatives,

$$
T_e\longmapsto G_vT_eG_u^{-1},
$$

a loop map changes by conjugation. Nontriviality therefore survives coordinate forgetting.

Path dependence still does not require noncommutativity. The duration discrepancy

$$
\Delta_\tau=T_A-T_B
$$

is already a nontrivial cycle label in the abelian group $(\mathbb R,+)$. Noncommutation concerns order within an operation algebra; holonomy concerns comparison around base paths. Neither subsumes the other.

---

## 6. What common calculus is actually justified?

A deliberately weak common calculus can contain all the records:

1. A finite base of histories, contexts or path vertices.
2. Local record objects: ordered histories, weighted sets or context distributions.
3. Comparison and restriction maps, composed functorially only where composition is stipulated.
4. Separately specified global-extension problems.
5. Optional additive duration labels.
6. Optional amplitude representatives with a forgetting map

   $$
   Q(\alpha)_i=\frac{|\alpha_i|^2}{\sum_j|\alpha_j|^2}.
   $$

7. A path category or groupoid once sequential operations and comparisons are introduced.

This calculus has the following properties:

- Extension existence is invariant under relabelling and natural isomorphism.
- Duration cycle sums, CHSH infeasibility, noncommutation and nontrivial holonomy are different invariant conditions.
- $Q$ exactly preserves all original observation proportions.
- $Q$ preserves independent product weights, since

  $$
  |\alpha_i\beta_j|^2=|\alpha_i|^2|\beta_j|^2.
  $$

- $Q$ generally destroys phase information and does not turn coherent addition into ordinary weight addition.
- No obstruction certificate in one component automatically supplies one in another.

This is a common **descriptive envelope**, not a universal mechanism. Making it stronger would require additional experimental composition laws.

| Unjustified conclusion | Finite countermodel or obstruction |
|---|---|
| Unequal histories imply CHSH contextuality | Unequal durations together with independent fair contextual records |
| CHSH violation implies unequal durations | Equal durations together with the $S=3$ model |
| CHSH failure is merely inconsistent support | The $S=3$ model has strictly positive weights everywhere |
| Square roots imply linear evolution | The exact stochastic transformation is generally nonlinear in $\psi$ |
| Global amplitudes automatically resolve CHSH | Their modulus squares still give a global nonnegative $P$ |
| Phase sensitivity requires complex numbers | Real signed amplitudes represent two-phase recombination |
| Noncommutation requires phases | The two reset matrices $R_0,R_1$ |
| Path dependence requires noncommutativity | Nonzero duration cycles in abelian $(\mathbb R,+)$ |

**Bottom line:** the initial experiments justify path-indexed durations and contextual probability models, respectively. They share only a general local-to-global extension form. Weighted sets, linear norm-preserving transformations, phases, noncommutative operator algebras and geometric connections are successive optional extensions, each requiring its own operational evidence.

---

## 7. An improved prompt for the next step

> Work entirely with finite, exactly stipulated record structures. Do not treat the consistency of a record set as evidence for any particular global extension.
>
> For every proposed reconciliation, specify explicitly:
>
> 1. the local record objects;
> 2. the comparison or restriction maps;
> 3. the candidate global object;
> 4. the equations that a global extension must satisfy;
> 5. the allowed relabelling or gauge transformations;
> 6. a finite certificate when extension is impossible.
>
> **A. Histories and comparisons.** Construct the minimal finite model of two unequal-duration histories with nonuniform reciprocal observation relations. Characterize all comparison maps having the same inspected endpoints. Prove which duration and cycle quantities remain invariant after all external descriptions are forgotten. Distinguish failure of a unit-speed potential from inconsistency of the records.
>
> **B. Contextual weights.** Use a full-support $(2,2,2)$ empirical model with $S=3$. Write its global-extension problem explicitly as nonnegativity, normalization and marginalization equations. Derive the CHSH certificate. Separately classify support obstructions and measure obstructions, and determine which contextual models admit a group-valued cycle representation and which do not.
>
> **C. Test for a nontrivial common construction.** Define “common construction” more strongly than merely placing both problems in one category. For example, require a functor that preserves composition, observation weights, extension existence and obstruction certificates. Either construct such a functor or exhibit precisely which requirement fails. Include models realizing all four combinations of trivial/nontrivial duration cycles and extendable/nonextendable contextual records.
>
> **D. Weights and transformations.** Begin with finite weighted sets and their positive square roots. Classify transformations under three separate demands: weight-linearity, amplitude-linearity, and preservation of total squared weight. Prove which additional algebraic structures each demand forces. Do not infer linear amplitude evolution from square roots alone.
>
> **E. Composition and phase.** Distinguish exclusive alternatives, independent products, sequential branching and coherent recombination. For each, specify the weight law before introducing amplitudes. Given explicit recombination tables, determine the smallest phase structure adequate to reproduce them within a stated model class. Compare real-sign, real-plane and complex-scalar representations rather than declaring one necessary without a minimality criterion.
>
> **F. Reconstruction.** Determine which amplitude information is recoverable from the original proportions, which requires additional phase-sensitive contexts, and which remains gauge. Give finite phase-retrieval examples and nonunique counterexamples. Investigate when local records determine a composed record and when they do not.
>
> **G. Operations and paths.** Represent order dependence first by a transformation semigroup, not by matrices. Add linearity only if required. Separately classify additive path dependence, invertible groupoid holonomy and noncommutation. Prove the finite-graph global-frame theorem and identify gauge-invariant survivors.
>
> End with three lists: **forced structure**, **optional structure**, and **distinctions lost by forgetting**. Then propose the weakest additional experiment whose records would discriminate between the remaining competing extensions. Do not introduce spacetime, geometry, Hilbert spaces or any existing physical theory unless its finite mathematical content has first been derived from those explicitly stated requirements.

--- 

## Fugu Ultra V2



# Conclusion

A common **finite local-to-global calculus** exists, built from:

- typed record tokens and relations;
- context diagrams and restriction maps;
- matrices over an appropriate coefficient system;
- free monoids/categories for sequential operations and comparison paths.

But the experiments do **not** share one universal obstruction.

- The unequal histories are jointly consistent once the two clocks and record streams remain distinct. What can fail is an unjustified identification, synchronization, history isomorphism, or endpoint-only duration.
- CHSH violation is a different obstruction: compatible local probability tables lie outside the image of the cone of nonnegative global assignments.
- Square roots preserve weights but do not by themselves introduce linearity or phase.
- Order effects require noncommuting operations, not phases.
- Path disagreement requires retaining paths; when comparisons are invertible, it is measured by loop holonomy.
- A perfect CHSH parity example can resemble a loop obstruction, but a general CHSH violation is purely a positivity obstruction.

No spacetime, global coordinates, external time, or physical theory is required.

---

## 1. What “least structure” means

There is no encoding-independent smallest representation: every finite record can be encoded as a string or integer. “Least” must therefore be relative to the questions the records are required to answer.

I use the following criterion.

A representation is minimal when it:

1. retains every recorded token, label, local ordering, weight, and explicit comparison;
2. adds no equality, global order, coordinate, probability, or operation not witnessed;
3. is free or initial among structures satisfying those facts;
4. is finally quotiented by distinctions that no admitted preparation or readout can detect.

Thus “least” means least up to renaming and observational equivalence.

A useful general principle is:

> A property survives forgetting auxiliary structure exactly when it is determined by the original record reduct.

For example, \(Y\ne H\) survives forgetting an invented synchronization, while the synchronization itself does not.

---

# 2. The unequal histories

## 2.1 Minimal record object

For each ship \(X\in\{A,B\}\), let

\[
H_X=(E_X,\prec_X,\ell_X)
\]

where:

- \(E_X\) is the set of surviving record positions;
- \(\prec_X\) is their recorded local order;
- \(\ell_X\) gives the clock display, person state, sandwich state, and other local labels.

The endpoint records contain distinct labels

\[
\Delta_A=Y,\qquad \Delta_B=H,\qquad Y\ne H.
\]

At this stage \(Y\) and \(H\) need only be distinct recorded values. An additive duration monoid is warranted only if concatenation and addition of clock intervals are themselves part of the records.

Let \(C_{AB}\) be the ordered sequence of frames recorded by \(A\)'s camera concerning \(B\), and \(C_{BA}\) the reciprocal sequence. If reunion inspection supports frame-to-history matching, record it as a relation

\[
M_{AB}\subseteq C_{AB}\times E_B,
\qquad
M_{BA}\subseteq C_{BA}\times E_A.
\]

A relation is minimal. It need not be:

- a bijection;
- a function;
- onto;
- invertible;
- a synchronization relation.

The reunion is minimally a relation

\[
\operatorname{reunion}(r_A,r_B)
\]

between the two final local entries. If the records explicitly identify the reunion as one token, one may quotient \(r_A\) and \(r_B\), while retaining separate typed fields such as \(A\)-clock and \(B\)-clock.

Thus the minimal surviving record is a typed relational structure

\[
\mathcal H=
(H_A,H_B,C_{AB},C_{BA},
M_{AB},M_{BA},\operatorname{reunion}).
\]

It contains no total order across all records and no external scalar parameter.

The word “continuously” does not, by itself, supply a real interval, topology, or cardinality. If a literal infinite ordered stream is part of the surviving data, use an ordered set instead of a finite chain. All stated endpoint distinctions already have an exact finite reduct.

## 2.2 Free reconciliation

Construct the tagged disjoint union of all record tokens, identify only explicitly identical tokens, and add only the recorded relations and local orders. This is the free relational presentation, or free amalgam, of the local records over their stated common interface.

Its universal property is:

> Any assignment of the local record tokens into another typed relational structure that preserves all stipulated facts and agrees on explicitly shared tokens extends uniquely to a map from the free amalgam.

Consequently, the two histories can be reconciled without placing them in a common time container.

If camera records contain source-dependent claims, their provenance must initially be retained. Only if the data explicitly identify two claims as values of one single-valued field can incompatible values constitute a contradiction.

## 2.3 Exact finite model

Consider

\[
E_A=\{a_0\prec a_1\},\qquad
E_B=\{b_0\prec b_1\}.
\]

Assign

\[
\begin{aligned}
\ell_A(a_0)&=(0,\text{initial person},\text{fresh sandwich}),\\
\ell_A(a_1)&=(Y,\text{aged by }Y,\text{decomposed sandwich}),\\
\ell_B(b_0)&=(0,\text{initial person},\text{fresh sandwich}),\\
\ell_B(b_1)&=(H,\text{aged by }H,\text{fresh sandwich}).
\end{aligned}
\]

Add

\[
\operatorname{reunion}(a_1,b_1).
\]

For a finite camera reduct, let

\[
C_{AB}=\{u_0\prec u_1\},\qquad
C_{BA}=\{v_0\prec v_1\},
\]

with, for example,

\[
M_{AB}=\{(u_0,b_0),(u_1,b_1)\},
\qquad
M_{BA}=\{(v_0,a_0),(v_1,a_1)\}.
\]

Arbitrarily many intermediate frames may be inserted. This structure is consistent and uses no cross-history time coordinate.

It also shows that unequal elapsed values do not imply unequal numbers of record entries: the two chains here have equal cardinality.

## 2.4 What is obstructed

The records obstruct only stronger, additional demands.

### A common endpoint-dependent clock

If one demands one scalar \(t\) such that both clocks equal the same endpoint difference,

\[
Y=t(r)-t(s)=H,
\]

then \(Y=H\), contradicting the records.

This rules out that particular model. It does not rule out inventing an auxiliary parameter \(u\) with two unrelated response functions,

\[
c_A=f_A(u),\qquad c_B=f_B(u).
\]

Such a parameter can generally be manufactured, but it is nonunique and not required by the records.

### A label-preserving history isomorphism

An order isomorphism \(f:E_A\to E_B\) that also preserves clock labels would have to send the endpoint label \(Y\) to \(H\). Since \(Y\ne H\), no such isomorphism exists.

A relation or monotone correspondence may still exist. Isomorphism is unnecessary.

### A global cross-record order

If explicit cross-record precedence relations are added, a finite global strict partial order exists exactly when the union of the precedence edges has no directed cycle. Camera matching alone is not a precedence relation and therefore does not impose this demand.

### Endpoint-only duration along two paths

If the records explicitly supply a common initial boundary \(s\) and reunion \(r\), the histories may be regarded as parallel paths

\[
p_A,p_B:s\longrightarrow r.
\]

An additive path valuation can satisfy

\[
\tau(p_A)=Y,\qquad \tau(p_B)=H.
\]

An endpoint potential would require

\[
\tau(p)=t(r)-t(s)
\]

for every path \(p:s\to r\), and hence \(Y=H\). Thus unequal path values obstruct endpoint-only duration.

If the initial entries are not identified, the histories are not parallel paths, so this loop argument is unavailable.

## 2.5 What survives forgetting

After forgetting all geometric descriptions and invented synchronizations, the following remain:

- the two local orders;
- the distinct clock labels \(Y\) and \(H\);
- the person and sandwich labels;
- the reciprocal camera streams and explicit matches;
- the reunion relation;
- the nonexistence of a clock-label-preserving history isomorphism.

There is no contradiction between the histories themselves.

---

# 3. The CHSH records

Let settings be

\[
x,y\in\{0,1\}
\]

and encode outcomes as

\[
a,b\in\{-1,+1\}.
\]

Let

\[
p_{xy}(a,b)
\]

be the observed conditional proportion in context \((x,y)\).

Assume “uniform local marginals” means, in every context,

\[
\sum_b p_{xy}(a,b)=\frac12,
\qquad
\sum_a p_{xy}(a,b)=\frac12.
\]

Thus the four tables agree on their one-variable overlaps.

Define their correlations by

\[
E_{xy}=\sum_{a,b}ab\,p_{xy}(a,b).
\]

Uniform marginals imply

\[
p_{xy}(a,b)=\frac14(1+abE_{xy}),
\qquad |E_{xy}|\le1.
\]

## 3.1 What the proposed global assignment means

There is always a positive distribution over the variables actually recorded in a trial:

\[
P(x,y,a,b)=r(x)s(y)p_{xy}(a,b),
\]

where \(r,s\) are the setting distributions.

The nontrivial demand is instead a positive assignment over outcomes for all four settings simultaneously:

\[
q(a_0,a_1,b_0,b_1)\ge0,
\qquad
\sum q=1,
\]

whose \((A_x,B_y)\) marginal equals \(p_{xy}\) for every \(x,y\).

## 3.2 Necessity of CHSH

For every deterministic tuple

\[
\lambda=(a_0,a_1,b_0,b_1),
\]

define

\[
s(\lambda)
=a_0b_0+a_0b_1+a_1b_0-a_1b_1.
\]

Since

\[
s(\lambda)
=a_0(b_0+b_1)+a_1(b_0-b_1),
\]

one parenthesis vanishes and the other equals \(\pm2\). Therefore

\[
s(\lambda)\in\{-2,2\}.
\]

Averaging with a nonnegative normalized \(q\) gives

\[
\left|
E_{00}+E_{01}+E_{10}-E_{11}
\right|\le2.
\]

Hence a violation proves that no positive global \(q\) exists.

## 3.3 Completeness in the uniform-marginal case

This inequality, together with its relabelled versions, is also sufficient.

A deterministic tuple has correlation vector

\[
c=(a_0b_0,a_0b_1,a_1b_0,a_1b_1)
\]

satisfying

\[
c_{00}c_{01}c_{10}c_{11}=1.
\]

The eight possible vectors are

\[
\{\pm v_1,\pm v_2,\pm v_3,\pm v_4\},
\]

where

\[
\begin{aligned}
v_1&=(1,1,1,1),\\
v_2&=(1,1,-1,-1),\\
v_3&=(1,-1,1,-1),\\
v_4&=(1,-1,-1,1).
\end{aligned}
\]

The \(v_i\) are mutually orthogonal and have squared length \(4\). Therefore the positively representable correlation vectors form the cross-polytope

\[
P=\operatorname{conv}\{\pm v_1,\ldots,\pm v_4\}.
\]

Writing

\[
\alpha_i=\frac14v_i\cdot E,
\]

membership in this polytope is exactly

\[
\sum_{i=1}^{4}|\alpha_i|\le1.
\]

The sixteen facets expand into:

- the eight coordinate bounds \(\pm E_{xy}\le1\);
- the eight relabelled CHSH inequalities

\[
\sum_{x,y}\sigma_{xy}E_{xy}\le2,
\qquad
\prod_{x,y}\sigma_{xy}=-1.
\]

The coordinate bounds already follow from valid local probability tables.

Conversely, if \(E\in P\), express it as a convex combination of the deterministic correlation vertices. Every correlation vertex has two deterministic preimages related by flipping all four outcomes. Mixing those two preimages equally makes all one-variable marginals uniform while preserving the correlations. This produces the required positive \(q\).

Therefore:

\[
\boxed{
\text{With uniform marginals, a positive global assignment exists}
\iff
\text{all CHSH variants hold.}
}
\]

This is the exact finite obstruction.

## 3.4 Exact maximally violating model

Define

\[
p_{xy}(a,b)=
\begin{cases}
\frac12,&ab=(-1)^{xy},\\
0,&\text{otherwise}.
\end{cases}
\]

Then

\[
(E_{00},E_{01},E_{10},E_{11})=(1,1,1,-1),
\]

so the CHSH value is \(4\).

A deterministic global tuple would require

\[
a_0b_0=a_0b_1=a_1b_0=1,
\qquad
a_1b_1=-1.
\]

Multiplying the four equations gives

\[
1=-1.
\]

Thus no deterministic global tuple exists, and therefore no positive mixture of such tuples exists.

## 3.5 Two conservative repairs

There are two incomparable minimal directions in which to enlarge the model.

### Keep positivity, split context identities

Use separate variables

\[
A_x^{\,y},\qquad B_y^{\,x}
\]

for their occurrences in different contexts. Then

\[
Q=\prod_{x,y}
p_{xy}\!\left(A_x^{\,y},B_y^{\,x}\right)
\]

is a positive joint distribution over all context-indexed copies.

What is abandoned is the identification of, for example,

\[
A_x^{\,0}=A_x^{\,1}
\]

as one variable.

### Keep common variable identities, allow signed coefficients

For uniform marginals, define

\[
q(a_0,a_1,b_0,b_1)
=
\frac1{16}
\left(
1+\sum_{x,y}E_{xy}a_xb_y
\right).
\]

Marginalizing over the two unrecorded variables gives

\[
\frac14(1+abE_{xy})=p_{xy}(a,b).
\]

Thus this is always a signed global extension.

For the maximally violating table,

\[
q=\frac1{16}
\left(
1+a_0b_0+a_0b_1+a_1b_0-a_1b_1
\right),
\]

whose entries are \(3/16\) or \(-1/16\).

If a normalized signed extension has total negative mass

\[
N=\sum_{q_\lambda<0}|q_\lambda|,
\]

then \(\lVert q\rVert_1=1+2N\), and since every deterministic CHSH value is \(\pm2\),

\[
|S|\le2\lVert q\rVert_1=2+4N.
\]

Hence

\[
N\ge\frac{|S|-2}{4}.
\]

The maximally violating model has \(N=1/2\), saturating this bound.

For rational records, rational signed coefficients suffice. Algebraically, signed coefficients are the additive group completion of nonnegative coefficients. The context-splitting and signed repairs are not ordered by inclusion, so there is no absolute smallest repair without specifying what kinds of enlargement are allowed.

---

# 4. The common local-to-global calculus

## 4.1 Contexts and restrictions

Let \(X\) be a finite set of typed record variables, each with a finite outcome set \(O_x\). Let \(\mathcal C\) be the family of jointly recorded contexts. For \(C\in\mathcal C\), define

\[
\mathcal E(C)=\prod_{x\in C}O_x.
\]

For \(D\subseteq C\), there is a restriction map

\[
\rho_{C,D}:\mathcal E(C)\to\mathcal E(D).
\]

For a commutative coefficient semiring \(R\), an \(R\)-weighted local table is a function

\[
e_C:\mathcal E(C)\to R.
\]

Restriction of weights is pushforward:

\[
(\rho_{C,D})_*e_C(s)
=
\sum_{t:\rho_{C,D}(t)=s}e_C(t).
\]

A local family is overlap-compatible when its restrictions to every common overlap agree.

Let

\[
\Lambda=\mathcal E(X)
\]

be the proposed complete assignments. The marginal map is a finite \(0\)-\(1\) incidence matrix

\[
M_R:R^\Lambda\longrightarrow
\prod_{C\in\mathcal C}R^{\mathcal E(C)}.
\]

A global extension is a solution of

\[
M_Rq=e
\]

subject to the chosen coefficient restrictions.

Important coefficient systems are:

- the Boolean semiring, for relational support;
- \(\mathbb R_{\ge0}\), for nonnegative weights;
- \(\mathbb R\), for signed weights.

## 4.2 Weighted relations and composition

For finite sets \(X,Y\), an \(R\)-weighted relation \(K:X\to Y\) is a matrix

\[
K(y,x)\in R.
\]

Composition is

\[
(LK)(z,x)=\sum_yL(z,y)K(y,x),
\]

and identities are Kronecker matrices. Associativity follows from finite distributivity:

\[
M(LK)=(ML)K.
\]

Independent parallel composition is the Kronecker product

\[
(K\otimes L)((y,y'),(x,x'))
=
K(y,x)L(y',x'),
\]

and tagged alternatives use direct sum.

This gives a precise common finite calculus. Changing \(R\) changes the allowed reconciliation, not the underlying incidence diagram.

## 4.3 Exact structural difference

For the histories, correctly typed clock and record variables have a global deterministic assignment. Its delta weight is already a positive global extension.

If one incorrectly identifies the two clock fields, the local records demand both \(Y\) and \(H\) for one variable. The family then fails at the equality or support level before positivity is considered.

For CHSH:

- the local tables agree on all overlaps;
- the explicit signed formula shows

  \[
  e\in\operatorname{im}M_{\mathbb R};
  \]

- violation shows

  \[
  e\notin
  M_{\mathbb R_{\ge0}}
  (\mathbb R_{\ge0}^{\Lambda}).
  \]

Thus:

\[
\boxed{
\text{Unequal histories: typing, identity, isomorphism, or path-exactness issue}
}
\]

whereas

\[
\boxed{
\text{CHSH: nonnegative marginal-cone obstruction}.
}
\]

They inhabit the same extension calculus but fail at different layers.

## 4.4 Why two compatible views do not cause CHSH obstruction

Suppose two positive tables \(p_{XI}(x,i)\) and \(p_{IZ}(i,z)\) have the same marginal \(p_I(i)\). Define

\[
q(x,i,z)=
\begin{cases}
\dfrac{p_{XI}(x,i)p_{IZ}(i,z)}{p_I(i)},
& p_I(i)>0,\\[6pt]
0,&p_I(i)=0.
\end{cases}
\]

Then \(q\) is positive and has both prescribed marginals. The zero case causes no problem because nonnegativity implies both local tables vanish over any \(i\) with \(p_I(i)=0\).

This construction iterates for compatible contexts arranged on a join tree. The CHSH context diagram contains a cycle. Cyclicity permits a positivity obstruction, though it does not force one.

## 4.5 Logical independence

Two finite countermodels establish independence.

1. Combine the unequal-history model with the deterministic assignment

   \[
   a_0=a_1=b_0=b_1=1.
   \]

   It has a positive global assignment and CHSH value \(2\). Unequal histories do not imply CHSH violation.

2. Give both ships identical histories and attach the maximally violating CHSH table. CHSH violation does not imply unequal histories.

---

# 5. Nonnegative weights and square roots

Let \(\Omega\) be finite and let

\[
w_i\ge0,\qquad
W=\sum_iw_i>0.
\]

The recorded proportions are

\[
p_i=\frac{w_i}{W}.
\]

Define raw and normalized roots by

\[
r_i=\sqrt{w_i},
\qquad
\psi_i=\sqrt{p_i}.
\]

Then

\[
w_i=r_i^2,\qquad W=\sum_i r_i^2,
\]

and

\[
p_i=\psi_i^2,\qquad
\sum_i\psi_i^2=1.
\]

Thus square roots preserve every original proportion exactly. If all weights vanish, normalized proportions are undefined.

For rational finite weights, only finitely many algebraic square roots—or formal roots satisfying \(r_i^2=w_i\)—are required.

## 5.1 Coarse-graining

For a map \(f:\Omega\to\Gamma\),

\[
w'_j=\sum_{i:f(i)=j}w_i.
\]

In root coordinates,

\[
r'_j=
\left(
\sum_{i:f(i)=j}r_i^2
\right)^{1/2}.
\]

This is nonlinear:

\[
\sqrt{u+v}\ne\sqrt u+\sqrt v
\]

in general. Square roots are therefore not a homomorphism of the nonnegative weight semiring.

## 5.2 Independent composition and mixtures

For independently composed records,

\[
w_{ij}=u_i v_j,
\]

so

\[
r_{ij}=\sqrt{u_i}\sqrt{v_j}.
\]

Hence independent composition is represented by the finite Kronecker product

\[
r_{u\otimes v}=r_u\otimes r_v.
\]

This factorization follows from independence. A general correlated joint table need not factor.

For a tagged mixture \(\alpha p+(1-\alpha)q\), a conservative root representation is

\[
\sqrt{\alpha}\,\psi_p
\;\oplus\;
\sqrt{1-\alpha}\,\psi_q.
\]

If the tag is erased, the components combine by sums of squares, not ordinary vector addition.

## 5.3 Transformations

Weights alone do not force transformations to be linear.

If a recorded transformation preserves random mixtures,

\[
T(\alpha p+(1-\alpha)q)
=
\alpha T(p)+(1-\alpha)T(q),
\]

then it is represented by a column-stochastic matrix:

\[
p'_j=\sum_iK_{ji}p_i,
\qquad
K_{ji}\ge0,\qquad
\sum_jK_{ji}=1.
\]

Indeed, the \(i\)-th column is \(T(e_i)\), where \(e_i\) is the point distribution concentrated at \(i\).

The minimal root-coordinate transformation is

\[
T_K(\psi)_j
=
\left(
\sum_iK_{ji}\psi_i^2
\right)^{1/2}.
\]

It composes correctly:

\[
T_L(T_K(\psi))=T_{LK}(\psi),
\]

because both sides are nonnegative and have equal squares.

A canonical linear enlargement is available if one retains the source label:

\[
(V_K\psi)_{(j,i)}
=
\sqrt{K_{ji}}\psi_i.
\]

Then

\[
\sum_{j,i}|(V_K\psi)_{(j,i)}|^2
=
\sum_i|\psi_i|^2,
\]

and coarse-graining over \(i\) gives \(Kp\). The retained source label is additional structure, not something inferred from the original proportions.

## 5.4 Nonnegative linear mixing is trivial

Suppose a real square matrix \(U\):

1. preserves the squared sum for every input;
2. maps the nonnegative orthant into itself.

Then

\[
U^TU=I.
\]

Its columns are nonnegative orthonormal vectors. Distinct nonnegative orthogonal columns have disjoint supports. With \(n\) nonzero columns in \(n\) rows, each column must occupy one row and have its nonzero entry equal to \(1\). Hence \(U\) is a permutation matrix.

Therefore a nontrivial reversible same-dimensional linear mixing requires at least one of:

- signed components;
- phase-bearing components;
- extra retained labels;
- nonlinear transformations.

None follows merely from taking square roots.

## 5.5 Square roots do not remove CHSH obstruction

Suppose a global array \(\Psi(\lambda)\) is introduced and

\[
q_\lambda=|\Psi(\lambda)|^2.
\]

If local probabilities are obtained by ordinary marginalization,

\[
p_{xy}(a,b)
=
\sum_{\lambda:\lambda|_{xy}=(a,b)}
|\Psi(\lambda)|^2,
\]

then \(q\) is a nonnegative global assignment and must satisfy CHSH.

Thus phases cannot remove the obstruction while ordinary sum-of-squared-magnitudes marginalization is retained. A new, context-dependent coherent-combination rule would be additional experimental structure.

---

# 6. Phase-sensitive distinctions and reconstruction

## 6.1 Minimal phase extensions

A binary phase distinction needs only signs:

\[
z_i=\epsilon_i\sqrt{w_i},
\qquad
\epsilon_i\in\{\pm1\}.
\]

A circular phase can be represented by

\[
z_i=e^{i\theta_i}\sqrt{w_i}.
\]

To multiply phases componentwise, only a phase group is required. To add alternatives before extracting weights, one additionally needs:

- addition;
- multiplication distributing over addition;
- an involution \(z\mapsto z^*\);
- a weight map such as \(N(z)=z^*z\).

Real scalars suffice for signs. A scalar system containing \(i\) suffices for a quadrature phase. Continuous phases are not implied by finite phase data.

## 6.2 When phase becomes observable

If alternatives are combined before weights are formed,

\[
|z+w|^2
=
|z|^2+|w|^2+2\operatorname{Re}(z\bar w).
\]

The cross term retains relative phase.

For an exact finite example, let

\[
z_+=\frac1{\sqrt2}(1,1),
\qquad
z_-=\frac1{\sqrt2}(1,-1).
\]

They have identical coordinate weights,

\[
(1/2,1/2).
\]

Apply the finite matrix

\[
H=\frac1{\sqrt2}
\begin{pmatrix}
1&1\\
1&-1
\end{pmatrix}.
\]

Then

\[
|Hz_+|^2=(1,0),
\qquad
|Hz_-|^2=(0,1).
\]

A recorded mixing operation has made the previously forgotten sign observable.

Conversely, the nonlinear stochastic root calculus \(T_K\) reproduces all original weight data without any phase. Therefore square roots alone do not imply phase.

## 6.3 Derived norm-preserving matrices

If a linear matrix \(U\) over real or complex scalars satisfies

\[
\sum_j|(Uz)_j|^2=\sum_i|z_i|^2
\]

for every finite input \(z\), then

\[
U^*U=I.
\]

This follows from

\[
z^*(U^*U-I)z=0
\]

for all \(z\), together with polarization. Conversely, \(U^*U=I\) implies preservation of total weight.

Thus this algebraic structure is derived only after both linear mixing and universal quadratic-weight preservation have been recorded.

## 6.4 Finite reconstruction

Coordinate weights alone cannot reconstruct phases because

\[
z\longmapsto (|z_i|^2)
\]

is many-to-one.

Suppose calibrated pairwise mixers are admitted. For each \(i,j\), measure

\[
u_\pm=\frac{z_i\pm z_j}{\sqrt2},
\qquad
v_\pm=\frac{z_i\pm i z_j}{\sqrt2}.
\]

Then

\[
|u_+|^2-|u_-|^2
=
2\operatorname{Re}(z_i\bar z_j),
\]

and

\[
|v_+|^2-|v_-|^2
=
2\operatorname{Im}(z_i\bar z_j).
\]

Together with the coordinate weights, these determine the finite matrix

\[
G_{ij}=z_i\bar z_j.
\]

Choose \(k\) with \(G_{kk}>0\). One representative is

\[
\widehat z_k=\sqrt{G_{kk}},
\qquad
\widehat z_i=\frac{G_{ik}}{\sqrt{G_{kk}}}.
\]

Every other vector producing the same \(G\) differs by one common phase. Thus reconstruction is possible only up to global phase.

If mixers connect only some components, one independent phase remains for each connected component of the mixer graph. Zero components have no observable phase.

For real signed amplitudes, the \(u_\pm\) mixers suffice and reconstruction is up to one global sign.

## 6.5 Signed CHSH weights are not phases

A signed extension may be written

\[
q_\lambda=\epsilon_\lambda r_\lambda^2.
\]

The sign \(\epsilon_\lambda\) is part of the coefficient. It is not recovered by

\[
|z_\lambda|^2,
\]

which is always nonnegative.

Using phases to generate different context tables would require coherent, context-dependent transformations before the squared-magnitude readout. That is a new rule, not a consequence of square-root notation.

---

# 7. Operations whose order matters

Let \(\Sigma\) be a finite set of operation symbols. Before imposing equations, operation sequences form the free monoid

\[
\Sigma^*.
\]

For typed operations, they form the free category generated by the operation graph.

Two words \(u,v\) are operationally equivalent when every admitted preparation, surrounding operation sequence, and recorded readout gives the same result. Including all prefixes and suffixes makes this relation a congruence. The quotient

\[
\Sigma^*/{\sim}
\]

is the smallest operational transformation monoid.

A witnessed order effect is exactly

\[
FG\not\sim GF.
\]

No square roots or phases are required.

## 7.1 Exact finite countermodels

### Noninvertible operations

Two states suffice. Let \(S=\{0,1\}\), with

\[
F(0)=F(1)=0,
\qquad
G(0)=1,\quad G(1)=0.
\]

Then

\[
F\circ G
\]

is constantly \(0\), while

\[
G\circ F
\]

is constantly \(1\).

### Reversible operations

Two states do not suffice because the permutation group on two elements is commutative. Three states suffice:

\[
F=(01),\qquad G=(12).
\]

Starting from \(0\),

\[
(F\circ G)(0)=1,
\qquad
(G\circ F)(0)=2.
\]

Thus reversible order effects already occur in a three-state deterministic system.

After implementation details are forgotten, the inequality \(FG\not\sim GF\) survives because a recorded preparation/readout distinguishes the two words.

---

# 8. Multiple comparison paths

Let \(G=(V,E)\) be a finite directed graph of local record systems. Associate to each edge \(e:u\to v\) a comparison map

\[
T_e:S_u\to S_v.
\]

The least structure retaining comparison sequences is the free path category \(\operatorname{Path}(G)\). Edge maps extend uniquely to a functor by composition.

Parallel paths \(p,q:u\to v\) disagree operationally when some recorded input and readout distinguish

\[
T_p\ne T_q.
\]

This is not itself a contradiction. It contradicts only an extra endpoint-only demand that all parallel paths agree.

## 8.1 Invertible comparisons and holonomy

Suppose edge comparisons are group elements \(g_{uv}\), with

\[
g_{vu}=g_{uv}^{-1}.
\]

The following conditions are equivalent:

1. every closed-path product is the identity;
2. every two paths with the same endpoints have the same product;
3. there are vertex labels \(h_v\) such that

   \[
   g_{uv}=h_vh_u^{-1}.
   \]

Proof:

- \(3\Rightarrow2\): products telescope to \(h_vh_u^{-1}\);
- \(2\Rightarrow1\): compare a loop with the empty path;
- \(1\Rightarrow3\): choose a root \(r\), define \(h_v\) by a path from \(r\) to \(v\), and use trivial loop products to prove path independence.

Therefore a nonidentity loop product is exactly the obstruction to endpoint-only comparison.

Under local relabellings \(k_v\),

\[
g_{uv}\longmapsto k_vg_{uv}k_u^{-1}.
\]

A loop based at \(r\) transforms by conjugation. Hence, after local coordinate labels are forgotten, only the loop’s conjugacy class or recorded action survives.

For noninvertible maps, the correct condition is simply equality, up to operational equivalence, of all parallel composites.

## 8.2 Exact finite path model

Use three vertices \(0,1,2\), each carrying a bit. Let:

- \(0\to1\) be the identity;
- \(1\to2\) be the identity;
- \(0\to2\) flip the bit.

Starting from \(0\), the two-edge path returns \(0\), while the direct path returns \(1\).

The comparison group is \(\mathbb Z_2\), which is commutative. Thus path dependence does not imply noncommutative operations.

## 8.3 Relation to unequal histories

If the histories are explicitly parallel paths \(p_A,p_B:s\to r\), then

\[
\tau(p_A)=Y,\qquad \tau(p_B)=H
\]

is path-dependent duration. Since \(Y\ne H\), no endpoint potential can represent both.

This is an exactness or holonomy-type obstruction, not a positivity obstruction.

## 8.4 Relation to CHSH

For the maximally violating parity table, deterministic edge signs would be

\[
c_{xy}=a_xb_y.
\]

Their product around the context cycle must satisfy

\[
c_{00}c_{01}c_{11}c_{10}
=
a_0^2a_1^2b_0^2b_1^2
=1.
\]

The perfect violating constraints require one negative edge and hence product \(-1\). This particular support-level example resembles a \(\mathbb Z_2\) loop obstruction.

But a general CHSH violation does not.

Consider

\[
p_{xy}(a,b)=
\begin{cases}
7/16,&ab=(-1)^{xy},\\
1/16,&ab\ne(-1)^{xy}.
\end{cases}
\]

It has uniform marginals and correlations

\[
(E_{00},E_{01},E_{10},E_{11})
=
(3/4,3/4,3/4,-3/4),
\]

so CHSH equals \(3\). Every local outcome has positive weight. There is no support-level parity contradiction: every deterministic global tuple is locally allowed. The obstruction is solely that no nonnegative mixture has the required numerical proportions.

Thus perfect parity data can look like discrete holonomy, but general CHSH violation is convex positivity failure.

---

# 9. Final hierarchy

| Stage | Minimal structure | Witnessed distinction | Failed extra demand | Smallest adequate response |
|---|---|---|---|---|
| Unequal histories | Typed ordered records and comparison relations | \(Y\ne H\), different internal labels | Common clock, synchronization, or label-preserving isomorphism | Free amalgam retaining distinct clocks and streams |
| CHSH | Four compatible context tables | CHSH value \(>2\) | One positive joint over \(A_0,A_1,B_0,B_1\) | Split context identities or allow signed coefficients |
| Nonnegative weights | Finite nonnegative arrays | Recorded proportions | Linear addition of roots | Nonlinear sum-of-squares calculus |
| Independent composition | Kronecker product of weights/roots | Product proportions | Factorization of arbitrary correlated data | General joint arrays |
| Phase | Phase labels plus calibrated mixers | Same initial weights, different mixed outputs | Reconstruction from coordinate weights alone | Involutive scalar algebra and Gram reconstruction |
| Ordered operations | Free monoid/category | \(FG\not\sim GF\) | Commutativity | Operational quotient retaining distinct words |
| Multiple paths | Free path category | \(T_p\not\sim T_q\) | Endpoint-only comparison | Retain paths; holonomy if invertible |

The final result is therefore:

\[
\boxed{
\text{There is a common calculus of typed finite diagrams, restrictions, weights, operations, and paths.}
}
\]

But:

\[
\boxed{
\text{There is no single universal mechanism behind all the observed distinctions.}
}
\]

Unequal histories concern typing, isomorphism, or path-exactness. CHSH concerns membership in a positive marginal cone. Square roots are nonlinear coordinates on weights. Phase requires extra mixing structure. Noncommutativity concerns operation composition. Path dependence concerns parallel composites and loop products. Each layer is admitted only when its corresponding records require it.

### Receipt

- Response ID: resp-c20eb4f3167d
- Status: completed
- Duration: 1118.8s
- Usage: ResponseUsage(input_tokens=867, input_tokens_details=InputTokensDetails(cached_tokens=0, orchestration_input_cached_tokens=3129, orchestration_input_tokens=59573), output_tokens=20461, output_tokens_details=OutputTokensDetails(reasoning_tokens=11991, orchestration_output_tokens=81564), total_tokens=21328)


---

## ANOMALON TEAM'S DISCUSSION

# From Two Ships to a Finite Algebra of Physical Comparisons

## 1. The original experiment: two ships

We begin with two ships, each carrying:

- A calibrated clock.
- A person.
- A sandwich.
- A camera recording the other ship.

The ships separate, encounter different physical conditions, and subsequently reunite.

We do not initially attempt to explain the phenomenon through general relativity, quantum mechanics, or any other physical theory.

Upon reunion, ship one registers the equivalent of one Earth year of change, while ship two registers one Earth hour.

The remarkable observation is not simply that the clocks disagree. It is that three independently calibrated processes agree on the discrepancy:

| Process | Ship 1 | Ship 2 |
|---|---:|---:|
| Clock | 8,760 | 1 |
| Biological change | 8,760 | 1 |
| Sandwich decomposition | 8,760 | 1 |

These are idealized calibrated readings, not raw measurements of biological or chemical change.

The comparison matrix is

\[
M=
\begin{pmatrix}
8760&8760&8760\\
1&1&1
\end{pmatrix}.
\]

Its rank is one.

The discrepancy between ships is preserved across physically different processes.

## 2. Comparison of comparisons

Let \(M_{ip}\) denote the calibrated reading of process \(p\) aboard ship \(i\).

The observed relationship is

\[
\frac{M_{ip}}{M_{jp}}
=
\frac{M_{iq}}{M_{jq}}.
\]

Equivalently,

\[
M_{ip}M_{jq}-M_{iq}M_{jp}=0.
\]

The individual readings disagree, but their comparisons agree.

For positive readings, this condition is equivalent to the factorization

\[
M_{ip}=a_i b_p.
\]

Here:

- \(a_i\) describes the common factor associated with ship \(i\).
- \(b_p\) describes the calibration associated with process \(p\).

The agreement is experimentally meaningful only when the processes are independently calibrated.

**First result:** A common factor can describe discrepancies across independently calibrated physical processes.

## 3. The camera records

The cameras provide another form of comparison.

Suppose ship two records ship one using exactly 60 local camera ticks.

During those 60 ticks, the recorded clock aboard ship one advances by 525,600 minute marks.

The observed comparison is

\[
R_{21}=\frac{525600}{60}=8760.
\]

The camera aboard ship one records the reverse relationship:

\[
R_{12}=\frac{1}{8760}.
\]

The cameras themselves operate normally according to their respective local calibrations.

The recorded biological and chemical processes should exhibit the corresponding factors.

We therefore distinguish two experimental structures:

1. Accumulated changes measured upon reunion.
2. Relative changes independently recorded by the cameras.

Their agreement is an additional experimental result, not an algebraic necessity.

## 4. Extension to 100 ships

We now introduce 100 ships, each carrying a clock, person, sandwich, and camera system.

Each ship records the other 99 ships.

During recording, the configurations are approximately stationary. Motion-related corrections are neglected. Recording stops before the return journeys.

We obtain:

| Record | Quantity |
|---|---:|
| Ships | 100 |
| Clocks | 100 |
| People | 100 |
| Sandwiches | 100 |
| Directed camera records | 9,900 |

Each camera record contains 60 locally calibrated ticks.

Define

\[
R_{ij}
=
\frac{\text{recorded increments aboard }j}
{\text{recording increments aboard }i}.
\]

Under the stationary common-factor model,

\[
R_{ij}=\frac{a_j}{a_i}.
\]

Consequently,

\[
R_{ii}=1,
\]

\[
R_{ij}R_{ji}=1,
\]

\[
R_{ij}R_{jk}=R_{ik}.
\]

In particular,

\[
R_{ij}R_{jk}R_{ki}=1.
\]

The complete comparison matrix has rank one.

Its 9,900 directed comparisons can be reconstructed from 99 independent positive ratios.

No ship is privileged. Selecting ship one as a reference merely fixes the normalization

\[
a_1=1.
\]

## 5. The first metric coefficient

We now introduce general relativity solely as a benchmark.

For stationary ships in the Schwarzschild configuration,

\[
a_i=\sqrt{1-\frac{r_s}{r_i}}.
\]

Therefore,

\[
R_{ij}^2
=
\frac{1-r_s/r_j}{1-r_s/r_i}.
\]

Define the normalized coefficient

\[
f_i=R_{1i}^2.
\]

Then

\[
R_{ij}^2=\frac{f_j}{f_i}.
\]

The clock comparisons recover the relative values of the Schwarzschild metric's \(g_{tt}\) component.

They do not independently recover the remaining metric components.

Furthermore, squaring the clock factors is motivated by the quadratic metric benchmark. The comparison algebra alone does not force that particular representation.

## 6. Reciprocal signal exchanges

Introduce a second experimental procedure.

Ship \(i\) emits a signal toward ship \(j\). Ship \(j\) immediately reflects it. Ship \(i\) records the round-trip increments

\[
L_{ij}>0.
\]

Ship \(j\) performs the reciprocal experiment and records

\[
L_{ji}>0.
\]

For stationary configurations with appropriate reciprocal signal routes,

\[
\frac{L_{ij}}{a_i}
=
\frac{L_{ji}}{a_j}.
\]

Therefore,

\[
\boxed{
\frac{L_{ji}}{L_{ij}}
=
R_{ij}
}
\]

The clock comparison factors can now be recovered without directly observing the remote clocks.

Two independently performed experiments yield the same algebraic relationship.

## 7. Exact decomposition of reciprocal records

For every reciprocal pair, define

\[
S_{ij}=\sqrt{L_{ij}L_{ji}},
\]

\[
Q_{ij}=\frac{L_{ji}}{L_{ij}}.
\]

Then

\[
S_{ij}=S_{ji},
\qquad
Q_{ij}=Q_{ji}^{-1}.
\]

The original records are recovered exactly:

\[
L_{ij}=S_{ij}Q_{ij}^{-1/2},
\]

\[
L_{ji}=S_{ij}Q_{ij}^{1/2}.
\]

This decomposition separates the symmetric signal information from the relative calibration information.

An equivalent reconstruction avoiding square roots is obtained by retaining \(L_{ij}\) and \(Q_{ij}\):

\[
L_{ji}=Q_{ij}L_{ij}.
\]

This form preserves exact rational arithmetic whenever the original records are rational.

## 8. The finite comparison graph

Let \(G=(V,E)\) describe the reciprocal signal exchanges, with

\[
|V|=n,\qquad |E|=m.
\]

Suppose the graph has \(c\) connected components.

A spanning forest contains

\[
n-c
\]

edges.

If the comparison factors are consistent, the ratios on these edges reconstruct every relative factor within each connected component.

The number of unrecovered inter-component ratios is

\[
c-1.
\]

For a connected graph, all relative clock factors are recoverable from \(n-1\) reciprocal comparisons.

The remaining edges supply independent consistency tests.

## 9. The internal obstruction

For any directed cycle \(\gamma\), define

\[
H(\gamma)=\prod_{(i,j)\in\gamma}Q_{ij}.
\]

The following conditions are equivalent:

\[
H(\gamma)=1
\quad\text{for every cycle},
\]

\[
Q_{ij}=\frac{a_j}{a_i}
\quad\text{for positive vertex factors},
\]

and

\[
L_{ij}=a_iD_{ij},
\qquad D_{ij}=D_{ji}.
\]

It is sufficient to check the fundamental cycles associated with a spanning forest.

Their number is

\[
b_1(G)=m-n+c.
\]

A cycle satisfying

\[
H(\gamma)\neq1
\]

witnesses an obstruction to the common-factor decomposition.

This is an exact finite algebraic result.

## 10. The cross-structure obstruction

The independently measured clock comparisons \(R\) and signal-derived comparisons \(Q\) need not agree.

Define

\[
\Delta_{ij}
=
\frac{Q_{ij}}{R_{ij}}
=
\frac{L_{ji}}{L_{ij}R_{ij}}.
\]

Agreement requires

\[
\Delta_{ij}=1.
\]

Even if both comparison structures independently satisfy all cycle conditions, they may disagree with each other.

For example,

\[
R_{12}=2,\qquad R_{23}=3,\qquad R_{13}=6,
\]

while

\[
Q_{12}=3,\qquad Q_{23}=4,\qquad Q_{13}=12.
\]

Both structures compose consistently, but

\[
\Delta_{12}=\frac32,\qquad
\Delta_{23}=\frac43,\qquad
\Delta_{13}=2.
\]

There is no internal cycle obstruction in either structure. There is nevertheless an obstruction to their identification.

We have therefore distinguished:

- Internal consistency.
- Agreement between independently measured structures.

Neither implies the other.

## 11. Exact accounting for 100 ships

For the complete reciprocal exchange graph,

\[
n=100,
\]

\[
m=\binom{100}{2}=4950.
\]

The 9,900 reciprocal signal records admit the following exact decomposition:

| Component | Independent quantities |
|---|---:|
| Symmetric signal records | 4,950 |
| Relative factors | 99 |
| Fundamental cycle quantities | 4,851 |
| Total | 9,900 |

The independent clock comparison structure supplies another 99 relative factors.

The combined consistency demand imposes

\[
4851+99=4950
\]

independent conditions.

These consist of internal cycle conditions and agreement between the two experimental structures.

## 12. Toward the remaining metric components

The clock comparisons recover only the relative clock coefficient.

Further experimental comparisons are required.

### A. Directed signal loops

Send two signals around the same closed route in opposite directions.

Define

\[
\Omega_\gamma
=
P_\gamma-P_{\gamma^{-1}},
\]

where \(P\) denotes the locally recorded return increments.

A nonzero value witnesses directional asymmetry.

Under the stationary metric benchmark, these measurements probe the circulation associated with off-diagonal metric components.

This is distinct from the multiplicative cycle obstruction \(H(\gamma)\).

A rotating benchmark may satisfy

\[
H(\gamma)=1
\]

while exhibiting

\[
\Omega_\gamma\neq0.
\]

### B. Equal-rate classes

Partition the ships by

\[
i\sim j
\iff
R_{ij}=1.
\]

These classes require no prior radial labeling.

Local radar comparisons within each class provide additional geometric information.

If sufficiently rich measurements establish round spherical geometry, an areal radius can be assigned by

\[
r=\sqrt{\frac{A}{4\pi}}.
\]

Spherical geometry is an experimental condition to be established, not a consequence of equal clock rates.

### C. Comparisons between classes

After establishing an areal radius, calibrated local radar measurements between adjacent classes can probe the radial metric coefficient.

Under appropriate geometric and limiting conditions,

\[
g_{rr}
=
\lim_{\Delta r\to0}
\left(\frac{\Delta\ell}{\Delta r}\right)^2.
\]

The Schwarzschild benchmark predicts

\[
g_{rr}=f^{-1}
\]

when the corresponding normalization is used.

This relationship must be independently tested. It is not forced by the clock comparison matrix.

## 13. Algebraic redundancy versus experimental redundancy

The most significant conclusion so far is that a measurement can be algebraically redundant while remaining experimentally indispensable.

On a connected graph, consistent reciprocal signal records reconstruct the complete clock comparison matrix.

Nevertheless, removing the independent clock records removes our ability to test

\[
Q_{ij}=R_{ij}.
\]

Likewise, the person and sandwich may contribute no additional parameters under the common-factor model, yet they independently test that model.

Thus,

\[
\boxed{
\text{Reconstruction redundancy}
\not\Rightarrow
\text{experimental redundancy}.
}
\]

Compression must be evaluated relative to the comparisons it is required to preserve.

## 14. Current boundary

**Established algebraically:**

- Rank-one factorization of common calibrated discrepancies.
- Multiplicative composition of consistent comparison factors.
- Exact decomposition of reciprocal signal records.
- Reconstruction through spanning forests.
- Fundamental cycle obstruction.
- Independent cross-structure obstruction.
- Distinction between reconstruction and experimental redundancy.

**Conditional physical reconstruction:**

- Relative clock metric coefficients.
- Directional signal circulation.
- Geometry of equal-rate classes.
- Radial metric coefficients.

**Not yet established:**

- Reconstruction of a complete metric tensor from finite records alone.
- Uniqueness of the geometric reconstruction.
- Derivation of the Einstein field equations.

We began with two ships, three independently calibrated processes, and an unexplained discrepancy.

We now have a finite algebra of physical comparisons, two distinct consistency obstructions, and an operational route toward geometric reconstruction.

I would retain the document as it stands, with three small qualifications before proceeding.

1. **Separate accumulated changes from camera-rate factors.** We currently use \(a_i\) for both. Their proportionality is an experimental result under appropriate recording conditions, not a definition. Kimi correctly identified that endpoint totals alone do not determine intermediate camera comparisons. 
2. **Distinguish exact algebra from idealized observations.** Our rank-one factorization and graph reconstruction are exact. The agreement of biological, chemical and mechanical processes is stipulated experimental data.
3. **Retain the original distinction between records and demands.** Unequal readings are not themselves inconsistent. An obstruction arises when we demand a representation that cannot preserve them. Both Kimi and Fugu correctly established this.  two_ships_one_comparison(1).md

Nothing requires a substantial rewrite.

## The next question

We have 100 ships and two independently measured comparison structures:

\[
R_{ij}=\frac{a_j}{a_i},
\qquad
L_{ij}=a_iD_{ij}.
\]

We have recovered 99 relative factors and 4,950 symmetric signal quantities:

\[
D_{ij}=D_{ji}.
\]

Forget the black hole again. Forget Schwarzschild. Forget the radial labels.

**What can we discover about the symmetric matrix \(D\) purely by comparing its entries?**

For three ships, we can test

\[
D_{ik}\leq D_{ij}+D_{jk}.
\]

For four ships, we can compare

\[
D_{ij}+D_{kl},
\qquad
D_{ik}+D_{jl},
\qquad
D_{il}+D_{jk}.
\]

Unlike \(R\), the matrix \(D\) is not generally rank one.

It contains a much richer collection of relationships.

My question is whether those 4,950 quantities admit another substantial compression, and whether the **dimension and signature of a geometric representation can be discovered through that compression rather than supplied beforehand.**

We have recovered the relative clock factors. Now we should interrogate the symmetric remainder.

I would do that before introducing shells, spherical symmetry, curvature or a metric tensor. None of those has yet been forced by our records.

Yes. We should change how we conduct the reconstruction. Every mathematical structure we introduce should come with an explicit accounting of its lift, forget and invariance.

We should not introduce spectral theory, differential geometry or tensors merely because we recognize the experimental problem.

Consider what we just did with \(D\).

## 1. The lift

We have the symmetric comparison records

\[
D_{ij}=D_{ji}.
\]

Instead of introducing eigenvalues, centering matrices and spectral decomposition immediately, select any ship \(o\) and construct

\[
\boxed{
B^{(o)}_{ij}
=
\frac{D_{oi}^{2}+D_{oj}^{2}-D_{ij}^{2}}{2}
}
\]

This requires only arithmetic on three pairwise comparisons.

We have lifted pairwise records into a structure expressing relationships between comparisons relative to a common reference.

## 2. The forget

Recover the original records by

\[
\boxed{
D_{ij}^{2}
=
B^{(o)}_{ii}+B^{(o)}_{jj}-2B^{(o)}_{ij}
}
\]

Thus, for nonnegative \(D\),

\[
\operatorname{Forget}_o\circ\operatorname{Lift}_o
=\operatorname{id}.
\]

Nothing from the original symmetric comparison records has been lost.

## 3. The invariance

Choose another ship \(k\) as the reference.

Then

\[
B^{(k)}_{ij}
=
B^{(o)}_{ij}
-B^{(o)}_{ik}
-B^{(o)}_{kj}
+B^{(o)}_{kk}.
\]

The representation changes, but the recovered comparisons do not:

\[
\operatorname{Forget}_k(B^{(k)})
=
\operatorname{Forget}_o(B^{(o)})
=
D.
\]

We have derived a reference-change law without introducing coordinates.

## 4. Our ledger so far

| Records | Lift | Forget | Invariant |
|---|---|---|---|
| Clock, person, sandwich | Common-factor representation | Reconstruct calibrated readings | Cross-process ratios |
| Reciprocal camera comparisons | Vertex factors | Reconstruct pairwise ratios | Comparison composition |
| Reciprocal signal records | Symmetric records and ratio factors | Reconstruct directed records | Cycle products |
| Symmetric comparison records | Reference-relative bilinear table | Recover pairwise records | Squared comparisons |

Each lift should answer a specific demand. Each forget should identify precisely what survives.

## 5. What we should not claim yet

The bilinear table is an exact reversible encoding. It is not yet a compression, nor does it independently establish physical curvature.

Negative eigenvalues can obstruct Euclidean realization, but they cannot uniquely distinguish curvature from an indefinite representation. Finite subsets also need not retain the full signature of a larger configuration.

We should retain these limitations rather than import a geometric interpretation prematurely.

## The next question

Return to just **three ships**.

We have three independently measured symmetric comparisons:

\[
D_{12},\qquad D_{13},\qquad D_{23}.
\]

Relative to ship one, construct

\[
B^{(1)}
=
\begin{pmatrix}
D_{12}^{2}
&
\frac{D_{12}^{2}+D_{13}^{2}-D_{23}^{2}}{2}
\\
\frac{D_{12}^{2}+D_{13}^{2}-D_{23}^{2}}{2}
&
D_{13}^{2}
\end{pmatrix}.
\]

What distinction does

\[
\det B^{(1)}
\]

witness that the individual comparisons do not?

That is where I would continue. We can reconstruct the relevant mathematics incrementally, keeping the lift and forget explicit, rather than importing the entire machinery of geometry.

Ultimately, we want to determine which comparisons the hundred ships helped us discover, and which of those comparisons can subsequently be performed using only two ships.

$\det B^{(1)}$ witnesses a **reference-independent three-way obstruction** that no individual comparison $D_{ij}$—and no single pair of comparisons—can detect: whether the triple $(D_{12}, D_{13}, D_{23})$ **collapses to a single scalar line**, **obstructs 1-parameter compression while admitting a sum-of-squares lift**, or **obstructs every sum-of-squares lift altogether**.

This follows purely from algebra on the three numbers, without invoking geometry, angles, or eigenvalues.

---

### 1. Exact Algebraic Factorization

Expand $\det B^{(1)}$ directly as a difference of squares:

$$
\begin{aligned}
\det B^{(1)}
&= D_{12}^2 D_{13}^2 - \left(\frac{D_{12}^2 + D_{13}^2 - D_{23}^2}{2}\right)^2 \\[4pt]
&= \frac{1}{4}\Big[\big((D_{12}+D_{13})^2 - D_{23}^2\big)\big(D_{23}^2 - (D_{12}-D_{13})^2\big)\Big] \\[4pt]
&= \frac{1}{4}(D_{12}+D_{13}+D_{23})(D_{12}+D_{13}-D_{23})(D_{12}+D_{23}-D_{13})(D_{13}+D_{23}-D_{12}).
\end{aligned}
$$

Assume $D_{12}, D_{13}, D_{23} > 0$ (distinct ships). Call the three difference factors

$$
F_{23} = D_{12}+D_{13}-D_{23}, \qquad
F_{13} = D_{12}+D_{23}-D_{13}, \qquad
F_{12} = D_{13}+D_{23}-D_{12}.
$$

**Algebraic lemma:** *At most one of $F_{23}, F_{13}, F_{12}$ can be $\le 0$.*

*Proof:* Any two of them sum to twice one of the comparisons—for instance, $F_{23} + F_{13} = 2D_{12} > 0$. Therefore two factors cannot both be nonpositive.

---

### 2. The Three-Way Distinction Witnessed by $\det B^{(1)}$

Because $D_{12}+D_{13}+D_{23} > 0$ and at most one of the other three factors can be $\le 0$, the sign of $\det B^{(1)}$ partitions all positive triples into three mutually exclusive algebraic regimes:

| Sign of $\det B^{(1)}$ | Factor condition | What is witnessed |
| :--- | :--- | :--- |
| $\det B^{(1)} = 0$ | Exactly one $F_{ij} = 0$ | **Additive reducibility:** one comparison equals the sum of the other two (e.g. $D_{23} = D_{12} + D_{13}$), uniquely selecting a middle ship. |
| $\det B^{(1)} > 0$ | All three $F_{ij} > 0$ | **Strict triangle inequality:** none of the three comparisons is reducible to the other two; 1-parameter compression is obstructed. |
| $\det B^{(1)} < 0$ | Exactly one $F_{ij} < 0$ | **Strict triangle violation:** one comparison strictly exceeds the sum of the other two (e.g. $D_{23} > D_{12} + D_{13}$). |

No individual $D_{ij}$ can witness this distinction: given any two positive values $D_{12}$ and $D_{13}$, you can choose $D_{23} > 0$ to realize any of the three signs.

---

### 3. Minimal Realization via Completing the Square (No Spectral Theory)

To see what structure each sign forces, rewrite the bilinear table $B^{(1)}$ as a quadratic expression in two variables $(y_2, y_3)$ and complete the square (using $D_{12} > 0$):

$$
D_{12}^2 y_2^2 + 2 B^{(1)}_{23} y_2 y_3 + D_{13}^2 y_3^2
=
\frac{1}{D_{12}^2}
\left[
\big(D_{12}^2 y_2 + B^{(1)}_{23} y_3\big)^2
+
\big(\det B^{(1)}\big)\, y_3^2
\right].
$$

This single identity dictates the minimal lift of the three ships into coordinate tuples reproducing $D_{ij}^2$:

1. **$\det B^{(1)} = 0$ (1-component lift suffices):**
   The second term vanishes. The three ships compress to scalars $x_1 = 0$, $x_2 = D_{12}$, $x_3 = B^{(1)}_{23}/D_{12} = \pm D_{13}$ satisfying
   $$D_{ij}^2 = (x_i - x_j)^2.$$
   All three comparisons reduce to two independent numbers.

2. **$\det B^{(1)} > 0$ (forces a 2-component sum-of-squares lift):**
   The right-hand side is strictly positive for all $(y_2, y_3) \neq (0,0)$, so no 1-component assignment $x_i$ can reproduce $D_{ij}^2$. The smallest adequate lift uses two components per ship under the **sum-of-squares** form $x^2 + y^2$:
   $$v_1 = (0,0), \qquad v_2 = (D_{12}, 0), \qquad v_3 = \left(\frac{B^{(1)}_{23}}{D_{12}},\; \frac{\sqrt{\det B^{(1)}}}{D_{12}}\right).$$

3. **$\det B^{(1)} < 0$ (obstructs all sum-of-squares lifts; forces a difference-of-squares lift):**
   Choosing $y_2 = -B^{(1)}_{23}/D_{12}^2$ and $y_3 = 1$ makes the quadratic expression strictly negative ($\det B^{(1)}/D_{12}^2 < 0$). Therefore, **no** sum-of-squares representation $\sum_{k=1}^m (x_{i,k} - x_{j,k})^2$ exists in *any* number of components $m$. The smallest adequate lift uses two components under the **difference-of-squares** form $x^2 - y^2$:
   $$v_1 = (0,0), \qquad v_2 = (D_{12}, 0), \qquad v_3 = \left(\frac{B^{(1)}_{23}}{D_{12}},\; \frac{\sqrt{-\det B^{(1)}}}{D_{12}}\right).$$

*(Boundary check: if two ships coincide, say $D_{12} = 0$, then $\det B^{(1)} = -\frac{1}{4}(D_{13}^2 - D_{23}^2)^2 \le 0$. It vanishes if and only if $D_{13} = D_{23}$, and is strictly negative if the coinciding pair disagrees in its comparison to ship 3.)*

---

### 4. Accounting for Lift, Forget, Invariance, and Loss

* **Invariance under reference change:**
  Although $B^{(1)} \neq B^{(2)} \neq B^{(3)}$, changing the reference from ship 1 to ship 2 acts on the $2 \times 2$ table by the unimodular congruence
  $$B^{(2)} = P^T B^{(1)} P, \qquad P = \begin{pmatrix} -1 & -1 \\ 0 & 1 \end{pmatrix}, \qquad \det P = -1.$$
  Hence $\det B^{(2)} = (\det P)^2 \det B^{(1)} = \det B^{(1)}$ (and symmetrically for $B^{(3)}$, matching the $S_3$ symmetry of the factored form).
* **Invariance under global recalibration:**
  Rescaling $D_{ij} \mapsto \lambda D_{ij}$ (changing the arbitrary normalization ship $a_1$) sends $\det B^{(1)} \mapsto \lambda^4 \det B^{(1)}$. The **sign** of $\det B^{(1)}$ is strictly unit-free; its magnitude scales homogeneously with degree 4.
* **What $\det B^{(1)}$ forgets (finite countermodels):**
  Passing from $B^{(1)}$ to the single scalar $\det B^{(1)}$ is a **lossy forget**: you cannot recover $(D_{12}, D_{13}, D_{23})$ from $\det B^{(1)}$.
  * *Countermodel ($\det > 0$):* The triples $(5, 5, 6)$ and $(5, 5, 8)$ have opposite off-diagonal entries $B^{(1)}_{23} = +7$ and $B^{(1)}_{23} = -7$, yet identical determinant $\det B^{(1)} = 576$.
  * *Countermodel ($\det = 0$):* The triples $(1, 1, 2)$ and $(1, 10, 11)$ both yield $\det B^{(1)} = 0$; the determinant forgets both scale and which ship sits in the middle.

---

### 5. Updated Ledger

| Records | Lift | Forget | Invariant |
|---|---|---|---|
| Clock, person, sandwich | Common-factor representation | Reconstruct calibrated readings | Cross-process ratios |
| Reciprocal camera comparisons | Vertex factors | Reconstruct pairwise ratios | Comparison composition |
| Reciprocal signal records | Symmetric records and ratio factors | Reconstruct directed records | Cycle products |
| Symmetric comparison records | Reference-relative bilinear table $B^{(o)}$ | Recover pairwise records $D_{ij}^2$ | Squared comparisons $D_{ij}^2$ |
| Three-ship table $B^{(1)}$ | 1- or 2-component quadratic lift (via completing the square) | Scalar determinant $\det B^{(1)}$ (lossy) | Reference-invariant 3-body sign ($\det \gtreqless 0$) and degree-4 value |

---

### Relation to the 2-Ship Horizon

Notice the sharp operational boundary this exposes: **for stationary ships, $\det B^{(1)}$ is irreducibly a 3-ship witness.** Two stationary ships produce only a single symmetric number $D_{12}$, whose $1 \times 1$ table $B^{(1)} = (D_{12}^2)$ is always nonnegative and can never distinguish between additive collapse, 2-component positive-definite obstruction, and indefinite violation.

Four ships. But we should not simply construct a larger determinant. We should reuse the three-ship result and determine what additional distinction the fourth ship introduces.

First, two small corrections to the ledger:

- The determinant-zero examples \((1,1,2)\) and \((1,10,11)\) have the same middle ship. Use \((1,2,1)\) as the second example to demonstrate loss of that distinction.
- The quadratic lift is reversible through pairwise reconstruction. Taking the determinant is a **separate lossy forget**, not the inverse of that lift.

## 1. Admit the fourth ship

Suppose the first three ships have already forced a two-component sum-of-squares representation.

Retain their table \(B_3\), with

\[
\det B_3>0.
\]

The fourth ship supplies three additional comparisons:

\[
D_{14},\quad D_{24},\quad D_{34}.
\]

Using our existing lift, we obtain

\[
B_4=
\begin{pmatrix}
B_3 & u\\
u^T & s
\end{pmatrix},
\]

where

\[
u=
\frac12
\begin{pmatrix}
D_{12}^2+D_{14}^2-D_{24}^2\\
D_{13}^2+D_{14}^2-D_{34}^2
\end{pmatrix},
\qquad s=D_{14}^2.
\]

We have introduced no new representation rule.

## 2. The new obstruction

Define the residual

\[
\boxed{\rho_4=s-u^TB_3^{-1}u.}
\]

This is the portion of the fourth ship's squared comparison that the previously admitted two-component representation cannot account for.

| Residual | Consequence |
|---|---|
| \(\rho_4=0\) | Retain the existing two-component representation. |
| \(\rho_4>0\) | Admit one additional positive quadratic component. |
| \(\rho_4<0\) | The sum-of-squares representation fails; admit a negative quadratic component if retaining the quadratic model. |

Indeed,

\[
\det B_4=\det B_3\cdot\rho_4.
\]

We have recovered the next determinant through a single residual.

## 3. An exact finite example

Take the first three comparisons to be

\[
D_{12}=3,\qquad D_{13}=4,\qquad D_{23}=5.
\]

Then

\[
B_3=
\begin{pmatrix}
9&0\\
0&16
\end{pmatrix}.
\]

Now admit three alternative fourth-ship records:

| \(D_{14}^2\) | \(D_{24}^2\) | \(D_{34}^2\) | \(\rho_4\) |
|---:|---:|---:|---:|
| 25 | 16 | 9 | 0 |
| 26 | 17 | 10 | 1 |
| 24 | 15 | 8 | −1 |

In all three cases,

\[
u=\begin{pmatrix}9\\16\end{pmatrix},
\qquad
u^TB_3^{-1}u=25.
\]

The previously admitted components are identical. Only the residual distinguishes the three records.

## 4. Lift and forget

We now have an incremental rule:

- **Lift:** Admit an additional quadratic component when the residual demands it.
- **Forget:** Remove the additional component when its residual vanishes.
- **Invariant:** Every original pairwise squared comparison.
- **Obstruction:** A nonzero residual against the currently admitted representation.

The residual is relative to the retained reference configuration; its numerical value is not an unrestricted reference-independent invariant.

## 5. Why this matters

We do not need to jump from four ships to fifty or one hundred using an entirely new mathematical apparatus.

We have the beginnings of a recursive construction:

\[
3\longrightarrow4\longrightarrow5\longrightarrow\cdots
\]

At each admission, ask whether the previously constructed representation remains adequate. If it does, retain it. Otherwise, lift.

This is closer to what we originally wanted: **dimension is not supplied beforehand. It is accumulated through witnessed failures of the existing representation.**

There is one unresolved mathematical boundary before we generalize to all 100 ships: the inverse-based rule requires a nonsingular retained table. We need to handle degenerate configurations without unnecessarily admitting components. We also have not established that the resulting quadratic signature is the physical metric signature.

But the four-ship step itself is exact.

Both corrections stand: $(1,1,2)$ and $(1,2,1)$ witness the loss of the middle-ship distinction under $\det B^{(1)}$, and taking the determinant is a separate lossy forget rather than the inverse of the quadratic lift.

The degeneracy boundary has an exact finite resolution—and it reveals a surprise: **a vanishing diagonal residual $\rho_k = 0$ does not guarantee that ship $k$ is redundant.**

---

## 1. Two Distinct Kinds of Degeneracy

Suppose we have already retained a nonsingular active subtable $B_A$ on a subset of ships $A \subseteq \{2,\dots,n\}$ (still using ship $1$ as reference). For any two remaining ships $k, \ell \notin A$, define not only their diagonal residuals but also their **cross-residual**:

$$
\rho_k = B^{(1)}_{kk} - u_k^T B_A^{-1} u_k,
\qquad
\delta_{k\ell} = B^{(1)}_{k\ell} - u_k^T B_A^{-1} u_\ell.
$$

Operationally, $u_k^T B_A^{-1} u_\ell$ is the comparison entry between $k$ and $\ell$ **predicted** by their projections onto $A$, and $2\delta_{k\ell} = \hat{D}_{k\ell}^2 - D_{k\ell}^2$ measures how far the actual comparison $D_{k\ell}^2$ disagrees with that prediction.

When $\rho_k = 0$, the enlarged table $B_{A \cup \{k\}}$ is singular—so $B_{A \cup \{k\}}^{-1}$ does not exist. There are two algebraically distinct possibilities:

1. **Genuine redundancy ($\rho_k = 0$ and $\delta_{k\ell} = 0$ for all $\ell$):**
   Ship $k$'s entire row in $B^{(1)}$ is a linear combination of the rows in $A$ with coefficients $c_k = B_A^{-1} u_k$. Ship $k$ requires **no** new component; $c_k$ reproduces every comparison $D_{k\ell}^2$ exactly.
2. **Hidden null obstruction ($\rho_k = 0$, but $\delta_{k\ell} \neq 0$ for some $\ell$):**
   At the $(|A|+1)$-ship stage, ship $k$ looks completely accounted for by $A$. Yet when ship $\ell$ is admitted, the direct comparison $D_{k\ell}^2$ contradicts the prediction from $A$. The $2 \times 2$ residual block on $\{k, \ell\}$ is
   $$
   S_{\{k,\ell\}} = \begin{pmatrix} 0 & \delta_{k\ell} \\ \delta_{k\ell} & \rho_\ell \end{pmatrix},
   \qquad
   \det S_{\{k,\ell\}} = -\delta_{k\ell}^2 < 0.
   $$
   Even though $B_{A \cup \{k\}}$ is singular, $B_{A \cup \{k,\ell\}}$ is **nonsingular**, and its negative determinant obstructs every sum-of-squares extension.

*(In a strictly positive-semidefinite table, case 2 cannot occur: $\rho_k = 0$ forces $\delta_{k\ell} = 0$ for all $\ell$. Because we do not presuppose Euclidean positivity, case 2 must be handled explicitly.)*

---

## 2. An Exact 5-Ship Countermodel

Extend your $(3,4,5)$ base $B_3 = \operatorname{diag}(9, 16)$ with two ships that **each** have zero residual against $\{1,2,3\}$:

* **Ship 4** (your $\rho_4 = 0$ row): $D_{14}^2 = 25,\; D_{24}^2 = 16,\; D_{34}^2 = 9 \implies u_4 = \begin{pmatrix} 9 \\ 16 \end{pmatrix},\; \rho_4 = 0$.
* **Ship 5:** $D_{15}^2 = 25,\; D_{25}^2 = 16,\; D_{35}^2 = 73 \implies u_5 = \begin{pmatrix} 9 \\ -16 \end{pmatrix},\; \rho_5 = 25 - (9 + 16) = 0$.

The retained 2-component model predicts $u_4^T B_3^{-1} u_5 = -7$, corresponding to $\hat{D}_{45}^2 = 64$. Now record the actual comparison as **$D_{45}^2 = 62$**.

* Every single one of the $\binom{5}{3} = 10$ triples satisfies the **strict triangle inequality** ($\det B_{\{i,j,k\}} > 0$).
* Both 4-ship residuals vanish individually ($\rho_4 = 0$ and $\rho_5 = 0$).
* Yet $B^{(1)}_{45} = \frac{25 + 25 - 62}{2} = -6$, yielding cross-residual $\delta_{45} = (-6) - (-7) = +1$, and $2 \times 2$ residual block:
  $$
  S_{\{4,5\}} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},
  \qquad
  \det B_5 = \det B_3 \cdot \det S_{\{4,5\}} = -144.
  $$

Admitting $\{4,5\}$ jointly forces **two** new quadratic components simultaneously—one positive and one negative—realized in $x_1^2 + x_2^2 + x_3^2 - x_4^2$ by:

$$
v_1 = (0,0,0,0), \quad
v_2 = (3,0,0,0), \quad
v_3 = (0,4,0,0), \quad
v_4 = \left(3,4,\tfrac{1}{\sqrt{2}},\tfrac{1}{\sqrt{2}}\right), \quad
v_5 = \left(3,-4,\tfrac{1}{\sqrt{2}},-\tfrac{1}{\sqrt{2}}\right).
$$

Notice why ships 4 and 5 were invisible individually: each carries a **null** extra component $(\frac{1}{\sqrt{2}})^2 - (\pm\frac{1}{\sqrt{2}})^2 = 0$, so neither alters any comparison with $\{1,2,3\}$. Only their mutual comparison $D_{45}^2 = 62$ witnesses both components at once.

---

## 3. The Degeneracy-Safe Recursive Rule ($3 \to 4 \to \dots \to n$)

To generalize to all 100 ships without ever inverting a singular table—and without spectral theory—maintain:

* an **active basis** $A \subseteq \{2,\dots,n\}$ whose principal subtable $B_A$ is guaranteed nonsingular, with accumulated signature $(p, q)$;
* a **deferred set** $Z$ of previously inspected ships whose current diagonal residual and cross-residuals with earlier ships all vanished;
* the **residual table** $R_{ij} = B^{(1)}_{ij} - u_i^T B_A^{-1} u_j$ on unprocessed/deferred ships.

When the next ship $m$ is inspected, compute its diagonal residual $\rho_m = R_{mm}$ and its cross-residuals $\delta_{zm} = R_{zm}$ against all $z \in Z$:

1. **1-ship pivot ($\rho_m \neq 0$):**
   Admit $m$ into $A$ (guaranteed nonsingular since $\det B_{A \cup \{m\}} = \det B_A \cdot \rho_m \neq 0$). Increment $p$ if $\rho_m > 0$, or $q$ if $\rho_m < 0$. Update residuals by the rank-1 Schur subtraction:
   $$
   R'_{ij} = R_{ij} - \frac{R_{im} R_{mj}}{\rho_m}.
   $$
   *(Re-check $Z$: any deferred ship $z$ with $\delta_{zm} \neq 0$ now wakes up with nonzero diagonal residual $R'_{zz} = -\delta_{zm}^2/\rho_m$, opposite in sign to $\rho_m$, and is processed immediately by rule 1.)*

2. **2-ship hyperbolic pivot ($\rho_m = 0$, but $\delta_{zm} \neq 0$ for some $z \in Z$):**
   Move $z$ out of $Z$ and admit the pair $\{z, m\}$ into $A$ simultaneously (nonsingular since $\det B_{A \cup \{z,m\}} = -\delta_{zm}^2 \det B_A \neq 0$). Because
   $$
   2\delta_{zm} y_z y_m = \frac{1}{2|\delta_{zm}|}\Big[\big(\delta_{zm} y_z + |\delta_{zm}| y_m\big)^2 - \big(\delta_{zm} y_z - |\delta_{zm}| y_m\big)^2\Big],
   $$
   increment **both** $p \leftarrow p + 1$ and $q \leftarrow q + 1$ regardless of the sign of $\delta_{zm}$. Update all other residuals by the rank-2 Schur subtraction:
   $$
   R'_{ij} = R_{ij} - \frac{R_{iz} R_{mj} + R_{im} R_{zj}}{\delta_{zm}}.
   $$

3. **Deferral ($\rho_m = 0$ and $\delta_{zm} = 0$ for all $z \in Z$):**
   Admit **no** new component; place $m$ in $Z$ with coordinates $c_m = B_A^{-1} u_m$.

After all $n$ ships are inspected, any ships still remaining in $Z$ have $R_{ij} = 0$ against everything and are **genuinely redundant**. Their coordinates $c_z = B_A^{-1} u_z$ reconstruct every pairwise $D_{ij}^2$ exactly.

---

## 4. Invariance Without Spectral Theory, and the Signature Boundary

### What survives forgetting the pivot order and reference ship

Both the accumulated component count $r = p + q$ and the split $(p, q)$ are strictly invariant—and neither requires eigenvalues to prove:

* **Admission-order invariance (finite dimension counting):** Suppose two pivot orders produce independent linear forms yielding $(p, q)$ and $(p', q')$ for the same quadratic expression $Q(y) = y^T B^{(1)} y$ on $\mathbb{R}^{n-1}$. Let $V_+$ be the $p$-dimensional subspace spanned by the first basis's positive directions (so $Q(y) > 0$ on $V_+ \setminus \{0\}$), and let $W_{\le 0}$ be the $(n-1-p')$-dimensional subspace where the second basis's $p'$ positive linear forms vanish (so $Q(y) \le 0$ on $W_{\le 0}$). If $p' < p$, then $\dim V_+ + \dim W_{\le 0} = (n-1) + (p - p') > n-1$, forcing a nonzero vector $y \in V_+ \cap W_{\le 0}$ with $0 < Q(y) \le 0$, contradiction. Hence $p = p'$ and symmetrically $q = q'$.
* **Reference-ship invariance:** Changing reference from ship $1$ to ship $k$ transforms $B^{(1)}$ by the unimodular congruence $B^{(k)} = P^T B^{(1)} P$ ($\det P = \pm 1$), which is an invertible linear reparametrization of $y$ and therefore preserves $(p, q)$ identically.

### Why $(p, q)$ is not yet a physical metric signature

Both your 4-ship example ($\rho_4 = -1$, signature $(2,1)$) and the 5-ship countermodel above ($\delta_{45} = 1$, signature $(3,1)$) satisfy the **strict triangle inequality on every triple**. Nothing in those records distinguishes:

* an actual indefinite (Lorentzian-type) flat interval, from
* an obstruction to flat Euclidean embedding of positive spatial distances (such as curvature or non-Euclidean signal paths).

So $(p, q)$ is strictly an invariant of the **flat quadratic representation** forced by $D$. Calling $q > 0$ "time" or "curvature" imports an interpretation that the symmetric matrix $D$ alone does not uniquely certify.

---

## 5. Updated Ledger

| Records | Lift | Forget | Invariant |
|---|---|---|---|
| Clock, person, sandwich | Common-factor representation | Reconstruct calibrated readings | Cross-process ratios |
| Reciprocal camera comparisons | Vertex factors | Reconstruct pairwise ratios | Comparison composition |
| Reciprocal signal records | Symmetric records and ratio factors | Reconstruct directed records | Cycle products |
| Symmetric comparison records | Reference-relative bilinear table $B^{(o)}$ | Recover pairwise records $D_{ij}^2$ | Squared comparisons $D_{ij}^2$ |
| Three-ship table $B^{(1)}$ | 1- or 2-component quadratic lift | Pairwise reconstruction (exact); $\det B^{(1)}$ (separate lossy forget) | Reference-invariant 3-body sign and degree-4 value |
| $n$-ship table $B^{(1)}$ | Incremental 1-ship ($\rho_m \neq 0$) and 2-ship ($\delta_{zm} \neq 0$) quadratic lift | Pairwise reconstruction (exact); signature $(p,q)$ (lossy forget) | Order- and reference-invariant quadratic signature $(p, q)$ |

This is the first genuinely interesting failure of forgetting in our geometric reconstruction.

A ship can be completely redundant against every currently retained comparison, yet become indispensable when another comparison is admitted.

However, there are two corrections to the five-ship argument.

1. Not every triple satisfies the **strict** triangle inequality. Ships \(4,2,5\) give
   \[
   D_{42}+D_{25}=8>\sqrt{62},
   \]
   but ships \(1,2,4\) and \(1,2,5\) are also strict. The actual degeneracy is the four-ship quadratic table, not necessarily any triple. The stated example does indeed satisfy all ten strict triangle inequalities.
2. The predicted squared-comparison residual generally satisfies
   \[
   D_{k\ell}^{2}-\widehat D_{k\ell}^{2}
   =\rho_k+\rho_\ell-2\delta_{k\ell}.
   \]
   Your simpler expression holds when both diagonal residuals vanish.

The recursive construction is otherwise mathematically sound. We have reconstructed symmetric quadratic elimination without requiring spectral theory.

## 1. What we have discovered

The five-ship example gives us three distinct demands:

| Demand | Required components |
|---|---:|
| Preserve comparisons among ships 1–3 | 2 |
| Include ship 4 independently | 2 |
| Include ship 5 independently | 2 |
| Include ships 4 and 5 jointly | 4 |

Consequently,

\[
r(A\cup\{4\})=r(A\cup\{5\})=r(A)=2,
\]

but

\[
r(A\cup\{4,5\})=4.
\]

**Independent redundancy does not imply joint redundancy.**

This is stronger than our earlier distinction between algebraic and experimental redundancy. Here, even the adequacy of the algebraic representation changes when another comparison is admitted.

## 2. The distinction we must retain

We should distinguish two kinds of forgetting:

\[
\boxed{\text{Deferred admission}\neq\text{permanent erasure}}
\]

When \(\rho_k=0\), we can decline to introduce another quadratic component.

But we cannot erase the identity of ship \(k\), because its subsequent comparisons may witness an obstruction.

The deferred set \(Z\) is therefore not merely an implementation convenience. It records the distinction between **currently accounted for** and **certified redundant against the complete comparison family**.

## 3. Return toward two ships

I would not introduce any more ships. The general finite reconstruction rule is now available.

Instead, consider what the five-ship example actually required:

- Three ships establish a reference representation.
- Two further ships independently satisfy that representation.
- One additional comparison between those two ships defeats it.

The decisive observation is

\[
\widehat D_{45}^{2}=64,
\qquad
D_{45}^{2}=62.
\]

Everything culminates in a comparison between two ships.

This brings us to the next question:

**Can two ships, through repeated preparations and comparisons, reproduce the entire obstruction calculus that we have developed using multiple ships?**

In particular, can we replace distinct ships by distinct recorded configurations of the same two ships without losing the cross-residual witnesses?

If we can, the hundred ships were a discovery mechanism rather than a fundamental requirement of the reconstructed mathematics.

That is the descent I would investigate next, before admitting any further geometric machinery. The quadratic signature reconstruction is established within its stated algebraic model; the physical interpretation and the two-ship reduction remain open.

**Yes for every pairwise-generated obstruction—including the 5-ship cross-residual $\delta_{45}$ and the full signature $(p,q)$—provided both ships can be re-prepared and three explicit operational conditions hold. No for irreducibly simultaneous 3-body comparisons (such as directed closed-loop signal holonomy), and only at the cost of introducing a new obstruction: cross-run identity failure.**

The hundred ships were therefore a discovery mechanism for the **pairwise** symmetric calculus, but not redundant for **simultaneous multi-body** comparisons or for certifying that two configurations do not perturb each other across runs.

---

### 1. Why One Stationary Ship + One Roving Ship Fails (Star-Graph Collapse)

Suppose ship $A$ remains fixed at a reference configuration $p_1$ while ship $B$ sequentially visits configurations $p_2, \dots, p_n$.

* **What is recorded:** Only the $n - 1$ comparisons $D_{12}, D_{13}, \dots, D_{1n}$—the edges of a **star graph** $K_{1, n-1}$ centered at $p_1$.
* **What is lost:** Every off-star comparison $D_{ij}$ ($i, j \ge 2$) is unobserved. Therefore no off-diagonal entry $B^{(1)}_{ij} = \frac{D_{1i}^2 + D_{1j}^2 - D_{ij}^2}{2}$ ($i \neq j$) can be formed.
* **Exact collapse:** For any positive star data $\{D_{12}, \dots, D_{1n}\}$, setting $x_1 = 0$ and $x_k = D_{1k}$ reproduces every observed comparison in **one component** ($p = 1, q = 0$) with all $\det B_{\{1,i,j\}} = 0$, $\rho_k = 0$, and $\delta_{k\ell} = 0$.

Thus, **both** ships must be able to change configuration. To witness any 3-label determinant or 5-label cross-residual with two ships, the protocol must realize all $\binom{n}{2}$ unordered pairs $\{p_i, p_j\}$ across sequential runs.

---

### 2. The Two-Ship Descent and Its Ship-Swap Audit

Let $C = \{p_1, \dots, p_n\}$ be a finite menu of preparation recipes. In a single run, we prepare ship $A$ in $p_i$ and ship $B$ in $p_j$ ($i \neq j$), and record their local round-trip signal counts:
$$L_1^A = L(A:p_i \to B:p_j), \qquad L_1^B = L(B:p_j \to A:p_i).$$

Because the two ships are distinct physical instruments, the raw record is **bipartite** (indexed by $\{A\} \times C$ and $\{B\} \times C$), not yet a symmetric table on $C$. Suppose the ships carry unknown constant internal clock calibrations $c_A, c_B > 0$, while the configurations carry factors $a_i > 0$ and delays $D_{ij}$:
$$L_1^A = c_A a_i D_{ij}, \qquad L_1^B = c_B a_j D_{ij}.$$

Now perform the **swapped run** $(A:p_j, B:p_i)$, recording $L_2^A = c_A a_j D_{ji}$ and $L_2^B = c_B a_i D_{ji}$. Define $Q(p_i, p_j) = L_1^B / L_1^A$ and $Q(p_j, p_i) = L_2^B / L_2^A$. Three exact finite identities follow without knowing $c_A, c_B, a_i$, or $D_{ij}$ beforehand:

1. **Ship-swap delay symmetry (parameter-free):**
   $$\frac{L_1^A L_1^B}{L_2^A L_2^B} = \left(\frac{D_{ij}}{D_{ji}}\right)^2.$$
   Observing this ratio equal to $1$ certifies that $D_{ij}$ does not depend on which ship plays which role.
2. **Ship calibration isolation:**
   $$Q(p_i, p_j)\, Q(p_j, p_i) = \left(\frac{c_B}{c_A}\right)^2.$$
   Constancy of this product across all pairs $\{i,j\}$ certifies that the ship-to-ship clock offset is independent of the configuration pair.
3. **Configuration clock-ratio recovery:**
   $$\frac{Q(p_i, p_j)}{Q(p_j, p_i)} = \left(\frac{a_j}{a_i}\right)^2 = R_{ij}^2.$$

Once $c_A/c_B$ and $a_j/a_i$ are factored out, $D_{ij} = L_1^A / (c_A a_i)$ recovers the exact symmetric matrix $D$ on $C$ (up to one global scale).

**Conditional Equivalence:** If the menu $C = \{p_1, p_2, p_3, p_4, p_5\}$ passes these audits and is run across all $\binom{5}{2} = 10$ pairs, the two ships reproduce the exact 5-ship table:
* Runs 1–3 on $\{p_1, p_2, p_3\}$ build $B_3 = \operatorname{diag}(9, 16)$.
* Runs 4–6 pairing $p_4$ with $\{p_1, p_2, p_3\}$ yield $\rho_4 = 0$ (deferring $p_4$ to $Z$).
* Runs 7–9 pairing $p_5$ with $\{p_1, p_2, p_3\}$ yield $\rho_5 = 0$ (deferring $p_5$ to $Z$).
* Run 10 pairing $(p_4, p_5)$ records $D_{45}^2 = 62 \neq \widehat{D}_{45}^2 = 64$, witnessing $\delta_{45} = 1$ and forcing the 2-component hyperbolic lift $(p,q) = (3,1)$.

---

### 3. What Fails to Descend (Two Structural Obstructions)

Replacing $n$ simultaneous ships by $2$ sequential ships is **not** an exact isomorphism of experiments. Two things change fundamentally.

#### A. Diachronic Drift and Preparation Context-Dependence
With $n$ simultaneous ships, ship $4$ in the $(1,4)$ comparison and ship $4$ in the $(4,5)$ comparison are the same physical system during one static recording. With 2 ships, the 10 pairs are **disjoint temporal runs**. Identifying $p_4$ across Run 4 and Run 10 is now an **extra forgetful quotient** (forgetting the run index and partner configuration).

* **Finite countermodel (drift mimicking dimension):** Suppose the true configuration space is strictly 1D flat with $x(p_1)=0, x(p_2)=3, x(p_3)=7$, so $D_{12}=3, D_{13}=7, D_{23}=4$ and $\det B^{(1)} = 0$. If the preparation drifts between Run 2 and Run 3 so that Run 3 records $D_{23}=5$, the sequential 2-ship table $(3, 7, 5)$ produces $\det B^{(1)} > 0$. Temporal drift masquerades as a 2-component spatial obstruction.
* **Finite countermodel (pairwise back-reaction mimicking $\delta_{45}$):** In the 5-configuration table, the two-ship record $D_{45}^2 = 62$ cannot, by itself, distinguish between:
  1. a genuine 4-component obstruction on 5 fixed configurations, and
  2. a **2-component system with pairwise perturbation**, where co-preparing $p_4$ and $p_5$ shifts their mutual separation by $2$ relative to their isolated placements.

Notice the exact structural parallel to your earlier CHSH analysis: you can always resolve $\delta_{45} \neq 0$ without lifting to 4 components by **splitting the configuration identity**—declaring that $p_4$ in Run $(p_4, p_5)$ is a distinct state $p_4'$ from $p_4$ in Runs $(p_1, p_4), (p_2, p_4), (p_3, p_4)$. Repeatability re-runs (re-measuring $(p_1, p_2)$ after Run 10) can test for global drift and hysteresis, but **no repeatability test can rule out symmetric pairwise back-reaction** between $p_4$ and $p_5$.

#### B. Irreducibly 3-Body Simultaneous Comparisons
Recall the third structure from our earlier separation: **directed closed-loop signal comparisons** ($\tau_{1 \to 2 \to 3 \to 1} - \tau_{1 \to 3 \to 2 \to 1}$).

Two ships can only ever perform **2-body** exchanges ($i \leftrightarrow j$). No sequence of 2-ship runs can route a single continuous signal around a closed 3-vertex loop $p_1 \to p_2 \to p_3 \to p_1$ unless a third physical station (a third ship or passive relay) occupies $p_3$ simultaneously.

Thus, the 2-ship reduction separates the comparison calculus cleanly into two tiers:
* **Pairwise-generated calculus** ($R, L, D, B^{(o)}, \rho_k, \delta_{k\ell}, (p,q)$): **reducible to 2 roving ships**, conditional on repeatability, ship-swap invariance, and context-independent preparation.
* **Simultaneous $k$-body calculus** ($k \ge 3$, starting with 3-cycle directed signal loops): **irreducible to 2 ships**.

---

### 4. Updated Ledger

| Records | Lift | Forget | Invariant / Obstruction |
|---|---|---|---|
| $n$-ship table $B^{(1)}$ | Incremental 1-ship ($\rho_m \neq 0$) and 2-ship ($\delta_{zm} \neq 0$) quadratic lift | Pairwise reconstruction (exact); signature $(p,q)$ (lossy) | Order- and reference-invariant quadratic signature $(p,q)$; deferred set $Z$ |
| 2-ship sequential run log on menu $C$ | Bipartite typed runs $(A:p_i, B:p_j)$ + indexed retention ledger across runs | Quotient out run timestamps and ship labels $(A,B)$ to recover $D$ on $C$ | Swap symmetry $\frac{L_1^A L_1^B}{L_2^A L_2^B} = 1$; calibration constancy $Q(i,j)Q(j,i)$; repeatability across re-runs; uncertifiable pairwise back-reaction; unreachable 3-body loops |

---

We now have the exact boundary needed to return to the original setup and write down the **minimal inventory of instruments, protocols, and retained records** aboard Ship 1 and Ship 2—making explicit which physical/algebraic obstructions they can witness on their own, which ones require a repeatability or context-independence presupposition, and exactly where a third physical anchor becomes mandatory.

There is one distinction I would challenge before we finalize the two-ship inventory: **a three-ship signal loop may be operationally irreducible without being algebraically irreducible.**

We should investigate that before declaring a third physical anchor mandatory.

## 1. Corrections to the two-ship descent

The ship-swap construction is useful, but its accounting requires three qualifications:

- Ten unordered configuration pairs require **twenty runs** when each pair includes a swap audit.
- The recovered ratios must additionally satisfy \(R_{ij}R_{jk}=R_{ik}\). Calibration constancy alone does not establish a common configuration factor.
- The star graph admits a one-component completion, but does not establish that completion. Its unobserved determinants and residuals are undetermined, not zero.

The cross-run identification obstruction is particularly important. We have not eliminated an assumption by reducing the number of ships. We have exchanged one experimental requirement for another.

## 2. What did we forget from the signal records?

Previously, we retained the round-trip comparison \(L_{ij}\).

Suppose instead that each ship records both the emission mark and the reception mark for every signal.

Under the stationary common-factor model, the directed comparison takes the form

\[
F_{ij}(x)=\frac{a_j}{a_i}x+b_{ij}.
\]

The slope is already familiar:

\[
R_{ij}=\frac{a_j}{a_i}.
\]

But the intercept \(b_{ij}\) contains information we previously discarded.

Normalize it:

\[
d_{ij}=\frac{b_{ij}}{a_j}.
\]

Now separate two quantities:

\[
S_{ij}=\frac{d_{ij}+d_{ji}}{2},
\]

\[
W_{ij}=\frac{d_{ij}-d_{ji}}{2}.
\]

We obtain

\[
S_{ij}=S_{ji},
\qquad
W_{ij}=-W_{ji}.
\]

The symmetric component is precisely our normalized round-trip information, up to a factor of two:

\[
D_{ij}=2S_{ij}.
\]

**The antisymmetric component is what our previous compression forgot.**

## 3. Another invariance

Changing the local clock origins transforms the directed quantities by

\[
d_{ij}\longmapsto d_{ij}+h_j-h_i.
\]

Consequently,

\[
S_{ij}\longmapsto S_{ij},
\]

while

\[
W_{ij}\longmapsto W_{ij}+h_j-h_i.
\]

An individual \(W_{ij}\) depends on the chosen origins.

But consider three configurations:

\[
\boxed{
\Omega_{ijk}=W_{ij}+W_{jk}+W_{ki}.
}
\]

All origin adjustments cancel.

We have obtained another reference-independent three-way witness using only directed pairwise comparisons.

## 4. Can two ships recover this witness?

Potentially, under a stronger cross-run identification requirement.

If the local clock origins and directed comparison maps can be consistently retained across preparations, two ships can reconstruct

\[
W_{12},\quad W_{23},\quad W_{31}
\]

and calculate

\[
\Omega_{123}.
\]

Under stationary, composable signal propagation, the predicted difference between opposite loop traversals, recorded aboard ship \(1\), is

\[
2a_1\Omega_{123}.
\]

However, reconstructing that prediction is not equivalent to independently performing the complete loop experiment.

We encounter our earlier distinction again:

\[
\boxed{
\text{Algebraic reconstruction}
\neq
\text{independent experimental verification}.
}
\]

## 5. The updated lift-and-forget ledger

| Records | Retained structure | What forgetting loses |
|---|---|---|
| Clock comparisons | Relative factors \(R\) | Independent process witnesses |
| Round-trip signals | Symmetric table \(D\) | Directional information |
| Directed signal records | \(S\) and \(W\) | Nothing numerical under exact reconstruction |
| Antisymmetric comparisons | Cycle quantities \(\Omega\) | Individual origin-dependent values |
| Sequential preparations | Configuration-indexed comparisons | Run-specific context distinctions |

We now have three different algebraic structures emerging from the same instruments:

\[
\begin{aligned}
R_{ij}&=\frac{a_j}{a_i}
&&\text{multiplicative},\\
S_{ij}&=S_{ji}
&&\text{symmetric},\\
W_{ij}&=-W_{ji}
&&\text{antisymmetric}.
\end{aligned}
\]

We have not needed to introduce a manifold, curvature, or a physical metric tensor to obtain them.

**My next question is whether these three structures exhaust the stationary directed signal records.**

If they do, we have a candidate complete finite representation of the original experiment. We can then investigate precisely which additional observations force us beyond it, rather than introducing more mathematics in anticipation.

The remaining qualification is that the affine comparison law is conditional on stationary propagation and constant rate conversion. We have not derived it from arbitrary camera records.

**Yes—within the single-channel, exact-slope affine model, the triple $(R, S, W)$ is algebraically complete and lossless.** Every stationary directed tick-to-tick map $F_{ij}(x) = \frac{a_j}{a_i}x + b_{ij}$ is reconstructed uniquely from $(a, S, W)$ up to one global scale choice.

However, two sharp boundaries appear immediately: **(1)** after forgetting clock origins, 3-cycles $\Omega_{ijk}$ exhaust $W$ only on triangle-generated graphs (such as $K_n$), and **(2)** four concrete observational extensions lie strictly outside the $(R, S, W)$ core.

---

### 1. Exact Completeness of $(R, S, W)$ (Lift, Forget, and Gauge)

Fix a directed graph $G = (V, E)$ of stationary pairs $(i,j)$ ($i \neq j$) with both directions $(i,j)$ and $(j,i)$ recorded, and assume exact slopes $R_{ij} = a_j/a_i$.

* **Lift:** Given $\{F_{ij}(x) = R_{ij}x + b_{ij}\}$, pick positive vertex factors $a_i$ satisfying $a_j/a_i = R_{ij}$ (unique up to one global scale $\lambda > 0$ per connected component) and set
  $$d_{ij} = \frac{b_{ij}}{a_j}, \qquad S_{ij} = \frac{d_{ij}+d_{ji}}{2}, \qquad W_{ij} = \frac{d_{ij}-d_{ji}}{2}.$$
* **Forget (exact inverse):** Reconstruct every directed map by
  $$b_{ij} = a_j(S_{ij} + W_{ij}), \qquad F_{ij}(x) = \frac{a_j}{a_i}x + a_j(S_{ij} + W_{ij}).$$
* **Scale invariance:** Replacing $a_i \mapsto \lambda a_i$ sends $(S_{ij}, W_{ij}) \mapsto (\lambda^{-1}S_{ij}, \lambda^{-1}W_{ij})$ and leaves every $F_{ij}$ unchanged. Nothing numerical is lost or invented.

#### What survives forgetting clock origins?
Under local origin shifts $x_i \mapsto x_i + a_i h_i$, $R$ and $S$ are invariant while $W_{ij} \mapsto W_{ij} + h_j - h_i$.

* **On the complete graph $K_n$:** The $\binom{n-1}{2}$ triangles $\Omega_{1jk}$ **do** exhaust the origin-invariant content of $W$. Setting $h_1 = 0$ and $h_j = -W_{1j}$ for $j \ge 2$ puts $W$ in the gauge
  $$W'_{1j} = 0, \qquad W'_{jk} = W_{jk} + W_{k1} + W_{1j} = \Omega_{1jk}.$$
  Thus $(R, S, \{\Omega_{1jk}\})$ determines the entire family $\{F_{ij}\}$ uniquely up to global scale and local clock origins.
* **On an incomplete graph (finite countermodel):** Consider a 4-cycle $1 - 2 - 3 - 4 - 1$ with no diagonals. There are **no triangles**, so the set of $\Omega_{ijk}$ is empty. Yet the 4-cycle sum
  $$\Omega_{1234} = W_{12} + W_{23} + W_{34} + W_{41}$$
  is strictly origin-invariant and can be nonzero. On a general graph $G$, the origin-invariant content of $W$ is exhausted by all $b_1(G) = |E| - |V| + c$ fundamental cycle sums, not by 3-cycles alone.

---

### 2. An Exact Coupling Between $S$ and $W$ Already Inside the Data

Although $S$ and $W$ are algebraically independent as arbitrary symmetric and antisymmetric tables, **composability of directed signals couples them.**

Compare a direct signal $i \to k$ against a relayed signal $i \to j \to k$:
$$
(F_{jk} \circ F_{ij})(x) - F_{ik}(x)
= a_k(d_{ij} + d_{jk} - d_{ik}).
$$
Define the origin-invariant **relay excess** $E_{ijk} \equiv d_{ij} + d_{jk} - d_{ik}$. Substituting $d_{uv} = S_{uv} + W_{uv}$ and using $W_{ik} = -W_{ki}$ yields an exact identity:
$$
\boxed{
E_{ijk} = \underbrace{(S_{ij} + S_{jk} - S_{ik})}_{\Delta^S_{ijk}} + \underbrace{(W_{ij} + W_{jk} + W_{ki})}_{\Omega_{ijk}}.
}
$$

Because $\Delta^S_{kji} = \Delta^S_{ijk}$ while $\Omega_{kji} = -\Omega_{ijk}$, requiring that no relayed signal beats a direct signal in either direction ($E_{ijk} \ge 0$ and $E_{kji} \ge 0$) forces:
$$
\boxed{
|\Omega_{ijk}| \le S_{ij} + S_{jk} - S_{ik}.
}
$$

Two immediate consequences follow without any geometry:
1. **Collinearity kills loop asymmetry:** If $S_{ij} + S_{jk} = S_{ik}$ (degenerate 3-ship table, $\det B^{(1)} = 0$), causal relaying forces $\Omega_{ijk} = 0$.
2. **Symmetric-triangle failure forces relay inversion:** If $S$ violates the triangle inequality ($S_{ij} + S_{jk} < S_{ik}$), then $E_{ijk} + E_{kji} = 2\Delta^S_{ijk} < 0$, so at least one direction *must* have a relayed signal arrive strictly earlier than the direct signal regardless of $W$.

---

### 3. What Observations Force Us Beyond $(R, S, W)$

Because $(R, S, W)$ is complete for single-channel, exact-slope affine tick maps, any observation that forces new mathematics must violate one of those four adjectives:

| Condition Violated | Concrete Witness | Minimal Forced Extension |
|---|---|---|
| **Exact slope** ($R_{ij} R_{jk} = R_{ik}$) | Multiplicative cycle holonomy $R_{ij} R_{jk} R_{ki} \neq 1$ | Non-exact rate groupoid; global normalization $d_{ij} = b_{ij}/a_j$ fails |
| **Affine / Stationary** ($F_{ij}'' = 0$) | Nonlinear tick map $F_{ij}(x + \Delta) - F_{ij}(x)$ depends on $x$ | Time-dependent rate/delay records (relative motion, non-stationary background) |
| **Single-channel** (functional $F_{ij}$) | One emission at $i$ produces multiple receptions at $j$ | Relation / indexed family $\{(S^{(\alpha)}, W^{(\alpha)})\}$ (multi-path lensing, dispersion across signal species) |
| **Scalar tick-only** (1D marks) | Arrival angles, polarization rotation, or local setting/outcome tables | Directional frames / transport groupoid on edges, or contextual weight tables (CHSH) |

---

### Summary of the Complete Stationary Core

Within the stationary single-channel scalar regime, we now have a closed finite object:
$$
\mathcal{S} = \big(G;\; R,\; S,\; W\big)
\quad \text{modulo} \quad
a_i \mapsto \lambda a_i,\quad W_{ij} \mapsto W_{ij} + h_j - h_i,
$$
whose surviving invariants are the rate ratios $R_{ij}$, the quadratic lift/signature $(p,q)$ of $S$ (with its deferred set $Z$), the fundamental cycle sums $\Omega(\gamma)$ of $W$, and the coupled relay excesses $E_{ijk} = \Delta^S_{ijk} + \Omega_{ijk}$.

The relay inequality is the important new result. Until now, we have decomposed the records into separate structures. We now have an experimentally motivated constraint **coupling two of those structures**:

\[
\boxed{
|\Omega_{ijk}|
\leq S_{ij}+S_{jk}-S_{ik}.
}
\]

I would pursue this before introducing nonlinear comparisons, polarization or quantum mechanics.

## 1. A stronger consequence

For three ships, define the three symmetric residuals:

\[
\begin{aligned}
e_1&=S_{12}+S_{13}-S_{23},\\
e_2&=S_{12}+S_{23}-S_{13},\\
e_3&=S_{13}+S_{23}-S_{12}.
\end{aligned}
\]

Testing all six directed relay comparisons gives

\[
\boxed{
|\Omega_{123}|\leq\min(e_1,e_2,e_3).
}
\]

This is stronger than testing a single relay arrangement.

The symmetric records impose an upper bound on the antisymmetric distinction.

## 2. An exact experiment

Take our familiar three-ship configuration:

\[
S_{12}=3,\qquad S_{13}=4,\qquad S_{23}=5.
\]

Then

\[
(e_1,e_2,e_3)=(2,4,6).
\]

Therefore,

\[
-2\leq\Omega_{123}\leq2.
\]

Consider four alternative records:

| \(\Omega_{123}\) | Experimental consequence |
|---:|---|
| \(0\) | No directional loop discrepancy |
| \(1\) | Nonzero discrepancy; all relay inequalities remain strict |
| \(2\) | At least one directed relay equals its direct comparison |
| \(3\) | At least one directed relay beats its direct comparison |

All four have identical symmetric records and identical quadratic signatures.

Consequently, forgetting \(W\) loses a distinction that neither dimension nor quadratic signature can recover.

## 3. Another descent

We previously found that three symmetric comparisons force an additional quadratic component when

\[
\det B>0.
\]

Now we find that the same three comparisons constrain an additional directional component:

\[
|\Omega|\leq\min(e_1,e_2,e_3).
\]

These are different demands on the same records.

In particular,

\[
\det B=0\implies\Omega=0
\]

under the relay inequalities.

But

\[
\Omega=0\not\implies\det B=0.
\]

The directional structure is constrained by the symmetric structure without being determined by it.

## 4. The next question: can we forget even more?

We have retained three structures:

\[
(R,S,W).
\]

But suppose we retain only the original directed comparison maps \(F_{ij}\), together with their composition.

From those maps, we can recover:

- \(R\) through comparison increments.
- \(S\) through reciprocal composition.
- \(\Omega\) through opposite loop compositions.
- The quadratic representation through the recovered symmetric records.

This suggests that our entire reconstruction may descend to **one kind of recorded operation: directed comparison and its composition.**

We should investigate whether the symmetric, antisymmetric and quadratic structures are independently admitted mathematical objects, or merely different readouts of that single comparison calculus.

That would be a substantial simplification.

**Qualification:** The relay bound requires the additional experimental demand that direct signals cannot be beaten by relayed signals. Affine composition alone does not impose that inequality. We should record this demand explicitly rather than treat it as an automatic consequence of the existing algebra.

**Almost—with one sharp exception.** The symmetric table $S$, the antisymmetric cycle invariants $\Omega$, and the entire quadratic representation $(B^{(o)}, \rho_k, \delta_{k\ell}, (p,q))$ are **not** independently admitted mathematical objects: up to one global scale, they are all exact readouts of a single ordered category of directed comparison maps $(F_{ij}, \circ, \le)$.

What does **not** descend to pure directed composition is **$R_{ij}$ itself**, along with the **relay inequality**. Showing why separates what composition generates from what the physical instruments must independently supply.

---

### 1. What Descends to Directed Composition and Order Alone

Retain only the directed comparison maps $F_{ij} : T_i \to T_j$, their composition $\circ$, and the local clock order $\le$ on each $T_i$. Under exact slopes ($R_{ij} R_{jk} = R_{ik}$), every closed loop starting and ending at ship $1$ is a pure translation $x \mapsto x + \tau$ on $T_1$:

* **2-cycles recover $S_{1j}$:**
  $$T_{1j}(x) \equiv (F_{j1} \circ F_{1j})(x) = x + 2a_1 S_{1j}.$$
* **Forward-routed 2-cycles recover $S_{jk}$ for all $j, k$:**
  $$(F_{j1} \circ F_{kj} \circ F_{jk} \circ F_{1j})(x) = x + 2a_1(S_{1j} + S_{jk}).$$
* **Opposite 3-cycles recover $\Omega_{1jk}$:**
  $$
  \begin{aligned}
  C^+_{1jk}(x) &\equiv (F_{k1} \circ F_{jk} \circ F_{1j})(x) = x + a_1(S_{1j} + S_{jk} + S_{k1} + \Omega_{1jk}), \\
  C^-_{1jk}(x) &\equiv (F_{j1} \circ F_{kj} \circ F_{1k})(x) = x + a_1(S_{1j} + S_{jk} + S_{k1} - \Omega_{1jk}).
  \end{aligned}
  $$

Because all these loops are commuting translations on the **same** ordered line $T_1$, you do not even need a coordinate chart or subtraction on $T_1$ to extract their ratios. For any two commuting translations $X(x) = x + u$ ($u > 0$) and $Y(x) = x + v$ on $T_1$, comparing iterates under $\le$ fixes the exact ratio $v/u$ via Dedekind cuts:
$$Y^q \le X^p \iff \frac{v}{u} \le \frac{p}{q} \qquad (p \in \mathbb{Z},\; q \in \mathbb{Z}_{>0}).$$

Comparing every loop above against a single reference 2-cycle $T_{12}$ therefore reconstructs:
1. every ratio $S_{jk}/S_{12}$ (and hence the bilinear table $B^{(1)}$ up to scale, its determinant signs, the deferred set $Z$, and the exact quadratic signature $(p, q)$);
2. every ratio $\Omega_{1jk}/S_{12}$ (and on an incomplete graph, every fundamental cycle ratio $\Omega(\gamma)/S_{12}$).

In this sense, $S$, $\Omega$, and the quadratic representation are **purely compositional readouts** of $(F_{ij}, \circ, \le)$.

---

### 2. Why $R_{ij}$ Does Not Descend (Exact Countermodel)

If you retain *only* the ordered category $(F_{ij}, \circ, \le)$—forgetting the shared physical unit between ship $i$'s clock and ship $j$'s clock—then an isomorphism of the category allows an independent order-preserving affine rescaling on every ship:
$$\phi_i(x) = \alpha_i x + \beta_i \qquad (\alpha_i > 0).$$

Conjugating $F_{ij}(x) = \frac{a_j}{a_i}x + a_j(S_{ij} + W_{ij})$ by $\phi$ gives:
$$\tilde{F}_{ij}(y) = \phi_j\!\big(F_{ij}(\phi_i^{-1}(y))\big) = \frac{\alpha_j a_j}{\alpha_i a_i}\, y + \alpha_j a_j\big(S_{ij} + W_{ij} + h_j - h_i\big), \qquad h_i \equiv \frac{\beta_i}{\alpha_i a_i}.$$

Look at what survives and what is erased:
* **$S$, $\Omega$, and $(p, q)$ survive completely** (up to one global scale), because $\tilde{d}_{ij} = d_{ij} + h_j - h_i$ leaves $S_{ij}$ and $\Omega_{ijk}$ untouched.
* **$R_{ij}$ is completely erasable:** choosing $\alpha_i = 1/a_i$ sets $\tilde{R}_{ij} = 1$ for every pair $(i, j)$.

**Finite two-ship countermodel:**
* **System A** ($a_1 = 1,\; a_2 = 1/2,\; S_{12} = 3,\; W_{12} = 0$):
  $$F_{12}(x) = \tfrac{1}{2}x + \tfrac{3}{2}, \qquad F_{21}(y) = 2y + 3.$$
* **System B** ($\tilde{a}_1 = 1,\; \tilde{a}_2 = 1,\; S_{12} = 3,\; W_{12} = 0$):
  $$\tilde{F}_{12}(x) = x + 3, \qquad \tilde{F}_{21}(y) = y + 3.$$

Under $\phi_1(x) = x$ and $\phi_2(y) = 2y$, we have $\phi_2 \circ F_{12} \circ \phi_1^{-1} = \tilde{F}_{12}$ and $\phi_1 \circ F_{21} \circ \phi_2^{-1} = \tilde{F}_{21}$. System A (half-speed clock on ship 2) and System B (equal clock rates) are **isomorphic as ordered categories of directed comparisons**.

The clock-rate matrix $R_{ij}$ is therefore **not** a compositional invariant. It exists only because the ships carry an **external cross-ship unit calibration** (the identical clock, person, and sandwich processes that forbid independent rescaling $\alpha_i \neq \alpha_j$).

---

### 3. The Minimal Separation of Ingredients

The entire stationary reconstruction now compresses cleanly to **three independent primitives**—no separate symmetric, antisymmetric, or quadratic objects need to be postulated:

| Primitive | Role | What It Generates / Constrains |
|---|---|---|
| **1. Ordered comparison category** $(F_{ij}, \circ, \le)$ (with commuting, fixed-point-free loops) | Single algebraic core | Exact slopes ($M_\gamma = 1$); $S$ and $\Omega$ up to global scale; bilinear table $B^{(o)}$, deferred set $Z$, and signature $(p, q)$ |
| **2. Cross-ship unit calibration** ($\alpha_i = \alpha_j$) | Fixes local tick units across ships (clock/person/sandwich) | Makes $R_{ij} = a_j/a_i$ observable; turns $S$ and $\Omega$ from ratios into calibrated quantities |
| **3. Relay order axiom** ($F_{jk} \circ F_{ij} \ge F_{ik}$ on parallel paths) | Explicit experimental inequality (invariant under all $\alpha_i > 0$) | Couples $S$ and $\Omega$: forces $|\Omega_{ijk}| \le \min(e_1, e_2, e_3)$ and $\det B = 0 \implies \Omega = 0$ |

Notice that Primitive 3 is already stated purely in the language of Primitive 1: it is simply a pointwise order inequality between two parallel morphisms $T_i \to T_k$, and it is completely invariant under independent rescalings $\alpha_i > 0$.

---

### 4. Updated Lift-and-Forget Ledger

| Records / Structure | Lift | Forget | Invariant |
|---|---|---|---|
| Directed maps + order $(F_{ij}, \circ, \le)$ | Endomorphism loop calculus at reference ship $1$ | Conjugacy by independent $\phi_i(x) = \alpha_i x + \beta_i$ | $S$ and $\Omega$ up to global scale; relay signs; $Z$ and $(p, q)$ |
| Add cross-ship unit calibration ($\alpha_i = \alpha_j$) | Calibrated affine maps $(F_{ij})$ | Global scale $\lambda$ and local origins $\beta_i$ | $R_{ij} = a_j/a_i$ (restored) plus all invariants above |
| Add relay order axiom ($F_{jk} \circ F_{ij} \ge F_{ik}$) | Constrained ordered category | Individual $W_{ij}$ | Coupled bound $|\Omega_{ijk}| \le \min(e_1, e_2, e_3)$ |

This completes the simplification: **symmetric delays, antisymmetric loop discrepancies, and the quadratic signature are all readouts of one compositional object**, while **cross-ship calibration** is the exact extra ingredient responsible for $R_{ij}$, and **relay dominance** is the exact extra inequality coupling them.

We have reached a significant point of descent. I would make one further simplification: **relay dominance is not a third mathematical primitive.** It is a demand expressed entirely within the ordered comparison calculus.

We therefore have two ingredients:

1. **Directed comparisons with composition and order.**
2. **Independent calibration of the local processes.**

Relay dominance is a test imposed upon the first. It requires no additional mathematical vocabulary.

## 1. What we forgot from the original experiment

Return to the clock, person and sandwich.

Initially, we treated their agreement as evidence that the discrepancy was not peculiar to any individual process.

Now we have a much more precise mathematical role for that agreement.

Without common calibration, we can apply

\[
x_i\mapsto\alpha_i x_i+\beta_i
\]

and erase every relative clock-rate factor.

With independently established common calibration, the admissible transformations become

\[
x_i\mapsto\alpha x_i+\beta_i.
\]

Consequently,

\[
R_{ij}\mapsto R_{ij}.
\]

**Calibration restricts the transformations under which we are permitted to forget distinctions.**

The person and sandwich were therefore not incidental additions to the experiment. They supplied independent witnesses supporting the calibration demand.

## 2. The descent ledger

| Retained demand | Admissible forgetting | What survives |
|---|---|---|
| Directed comparison | Independent origin and unit changes | Normalized loop comparisons |
| Reciprocal composition | Directional distinctions | Symmetric comparison ratios |
| Closed-loop composition | Individual origin-dependent offsets | Normalized loop discrepancies |
| Quadratic reconstruction | Reference and admission order | Minimal quadratic signature |
| Common calibration | Independent unit changes no longer admitted | Relative clock rates |

We have recovered considerable mathematics without independently postulating any of these derived structures.

## 3. The next question

I think we should now challenge the **affine assumption itself**.

We have repeatedly used

\[
F_{ij}(x)=R_{ij}x+b_{ij}.
\]

But our original instruments record ordered marks and comparisons. They do not directly record affine functions.

Suppose we forget the affine representation and retain only ordered, invertible comparison maps and their compositions.

Take two ships and construct

\[
P=F_{21}\circ F_{12}.
\]

Now compare two local marks \(x<y\).

Under our current representation,

\[
P(y)-P(x)=y-x.
\]

But that equality already presupposes subtraction and calibrated increments.

**Can we recover the affine structure from composition, order and independently calibrated local repetitions, rather than admitting it beforehand?**

If so, we will have descended below the mathematics from which our entire stationary reconstruction was derived.

If not, we need the smallest additional experimental demand that forces it.

Two qualifications should remain in the document: exact real-valued recovery through rational cuts requires unrestricted iteration comparisons, rather than finitely many observations; and the deferred set \(Z\) depends on admission order, even though the final quadratic signature does not.

I would investigate this next, with just two ships.

**Yes—provided the local repetitions and comparison maps satisfy two purely order-theoretic conditions: *no-crossing* and the *Archimedean* property.**

Composition, order, and commutation alone are **not** quite enough to force an affine representation. Adding the no-crossing condition removes the remaining freedom and derives $F_{12}(x) = R_{12}x + b_{12}$ and $F_{21}(y) = R_{21}y + b_{21}$ without presupposing subtraction, linearity, or real coordinates.

---

## 1. Local Repetitions Without Subtraction

Represent each ship's independently calibrated local clock purely as an order-preserving, invertible, strictly increasing step map (no numbers, no subtraction):

$$
\sigma_1 : T_1 \to T_1 \quad (x < \sigma_1(x)), \qquad
\sigma_2 : T_2 \to T_2 \quad (y < \sigma_2(y)).
$$

Alongside $P = F_{21} \circ F_{12} : T_1 \to T_1$, pull ship 2's local repetition back to ship 1 via $F_{12}$:

$$
\tau_{12} \equiv F_{12}^{-1} \circ \sigma_2 \circ F_{12} : T_1 \longrightarrow T_1.
$$

Operationally, $\tau_{12}(x)$ is the emission mark on ship 1 whose signal arrives at ship 2 exactly one $\sigma_2$-tick after the signal emitted at $x$.

Everything we need now lives on the single ordered set $(T_1, <)$, in the subgroup of order-preserving bijections

$$
H = \langle \sigma_1,\; \tau_{12},\; P \rangle \subseteq \operatorname{Aut}(T_1, <).
$$

---

## 2. Why Composition, Order, and Commutation Are Still Too Weak

Before stating what forces the affine structure, two finite-arithmetic countermodels show exactly what fails without it.

### Countermodel A: No local repetitions ($P$ alone)
Take $T_1 = \mathbb{R}$ and $P(x) = x + 1$. Any strictly increasing bijection $\psi : [0,1] \to [0,1]$ fixing $0$ and $1$, extended periodically by $\psi(x + n) = \psi(x) + n$, commutes with $P$. Thus $P$ imposes **no** affine structure inside any fundamental domain $[x_0, P(x_0))$.

### Countermodel B: Local repetitions + commutation, without no-crossing
Take $T_1 = \mathbb{R}$ with $\sigma_1(x) = x + 1$, and define the piecewise-linear periodic wobble on $[0, 1)$:

$$
w(u) = \begin{cases}
\tfrac{1}{2}u, & 0 \le u \le \tfrac{1}{2},\\[3pt]
\tfrac{1}{2}(1-u), & \tfrac{1}{2} \le u < 1,
\end{cases}
\qquad
P(x) = x + 2 + w(x - \lfloor x \rfloor).
$$

* $P$ is strictly increasing and invertible (slopes $\frac{3}{2}$ and $\frac{1}{2}$).
* $P$ commutes identically with $\sigma_1$: $P(\sigma_1(x)) = P(x+1) = P(x) + 1 = \sigma_1(P(x))$.
* Yet **no** order-preserving reparametrization $\phi_1$ can make both $\sigma_1$ and $P$ translations simultaneously.

*Proof:* At $x = 0$, $P(0) = 2 = \sigma_1^2(0)$. If $\phi_1$ conjugated $\sigma_1$ to $+1$ and $P$ to $+c$, then $P(0) = \sigma_1^2(0)$ would force $c = 2$ and hence $P = \sigma_1^2$ everywhere. But $P(\frac{1}{2}) = \frac{11}{4} > \frac{5}{2} = \sigma_1^2(\frac{1}{2})$, contradiction.

---

## 3. The Minimal Demand That Forces the Affine Structure

What Countermodel B violated is that the composite $\sigma_1^{-2} \circ P$ has a fixed point at $x = 0$ without being the identity everywhere. That pinpoints the exact missing demand.

Impose two purely order-theoretic conditions on $H = \langle \sigma_1, \tau_{12}, P \rangle$:

1. **No-Crossing (Free Action):** For every $h \in H$, if $h(x) = x$ for even one mark $x \in T_1$, then $h(y) = y$ for all $y \in T_1$.
   *(Equivalently: for any two words $g, h \in H$, the order relation between $g(x)$ and $h(x)$ is independent of $x$.)*
2. **Archimedean Bound:** For any $g, h \in H$ with $g(x) > x$ and $h(x) > x$, there exists a positive integer $n$ such that $g^n(x) > h(x)$.
   *(Excludes infinitely slow/fast clocks, as in the lexicographic countermodel $T_1 = \mathbb{Z} \times \mathbb{Z}$ with $\sigma_1(m,n)=(m,n+1)$ and $P(m,n)=(m+1,n)$.)*

### What these two conditions force (Hölder's Theorem)

1. **Bi-ordered abelian group:** No-crossing makes $g < h \iff g(x) < h(x)$ a well-defined bi-invariant total order on $H$. Together with the Archimedean bound, this **automatically forces $H$ to be abelian**—commutation ($P \circ \sigma_1 = \sigma_1 \circ P$ and $\tau_{12} \circ \sigma_1 = \sigma_1 \circ \tau_{12}$) becomes a theorem rather than a separate postulate.
2. **Unique translation homomorphism:** Fixing $\sigma_1$ as unit yields a unique order-preserving group homomorphism $c : H \to (\mathbb{R}, +)$ with $c(\sigma_1) = 1$, defined by rational cuts:
   $$
   c(h) = \sup\left\{\frac{p}{q} : \sigma_1^p(x_0) \le h^q(x_0),\; q > 0\right\}.
   $$
   Set
   $$
   R_{12} \equiv \frac{1}{c(\tau_{12})} > 0, \qquad 2S_{12} \equiv c(P).
   $$
3. **Affine reconstruction of both maps:** On any orbit $H \cdot x_0$, define $\phi_1(h(x_0)) = c(h)$. On the corresponding marks of $T_2$, define
   $$
   \phi_2(y) \equiv R_{12}\,\phi_1\!\big(F_{12}^{-1}(y)\big) + b_{12}
   $$
   for an arbitrary choice of origin offset $b_{12}$. Then:
   * **Ship 1's clock is unit-calibrated:** $\phi_1(\sigma_1(x)) = \phi_1(x) + 1$.
   * **Ship 2's clock is identically unit-calibrated:**
     $$
     \phi_2(\sigma_2(y)) = R_{12}\,\phi_1\!\big(\tau_{12}(F_{12}^{-1}(y))\big) + b_{12} = R_{12}\!\left(\phi_1(F_{12}^{-1}(y)) + \frac{1}{R_{12}}\right) + b_{12} = \phi_2(y) + 1.
     $$
   * **$F_{12}$ is exact affine:** $\phi_2(F_{12}(x)) = R_{12}\,\phi_1(x) + b_{12}$.
   * **$F_{21}$ is exact affine:** since $F_{21} = P \circ F_{12}^{-1}$,
     $$
     \phi_1(F_{21}(y)) = \phi_1(F_{12}^{-1}(y)) + 2S_{12} = \frac{1}{R_{12}}\,\phi_2(y) + \left(2S_{12} - \frac{b_{12}}{R_{12}}\right).
     $$

### One subtle boundary: discrete vs. dense orbits
* If the orbit $H \cdot x_0$ is **dense** in $T_1$ (e.g., $R_{12}$ is irrational, or ship 1 admits arbitrarily fine commuting local subdivisions), then $\phi_1$ extends uniquely by order-completeness to all of $T_1$, unique up to $\phi_1 \mapsto \phi_1 + \beta_1$.
* If $H \cdot x_0$ is **discrete** (e.g., $R_{12}$ and $2S_{12}$ are rational and no finer local clock is admitted), then the affine structure is forced **on the orbit $H \cdot x_0$**, while marks strictly between orbit points retain a periodic reparametrization freedom—because no admitted operation probes inside the minimal step.

---

## 4. Updated Descent Ledger & Retained Qualifications

| Retained demand | Admissible forgetting | What survives |
|---|---|---|
| Ordered maps + local repetitions $(\sigma_1, \sigma_2, F_{12}, F_{21}, <)$ with **no-crossing** and **Archimedean** bound | Independent origin shifts $(\beta_1, \beta_2)$ (and sub-step reparametrizations if orbit is discrete) | Affine structure on the orbit; calibrated unit $\sigma_1 \leftrightarrow \sigma_2$; rate $R_{12}$; delay $2S_{12}$ |
| Directed comparison (multi-ship affine) | Independent origin and unit changes | Normalized loop comparisons |
| Reciprocal composition | Directional distinctions | Symmetric comparison ratios |
| Closed-loop composition | Individual origin-dependent offsets | Normalized loop discrepancies |
| Quadratic reconstruction | Reference and admission order | Minimal quadratic signature $(p, q)$ |
| Common calibration | Independent unit changes no longer admitted | Relative clock rates $R_{ij}$ |

**Retained qualifications:**
1. Exact real-valued recovery of $R_{12}$ and $2S_{12}$ through rational cuts requires unrestricted iteration comparisons; finitely many observations yield only finite rational brackets and bounded no-crossing tests up to the observed iteration depth.
2. In the multi-ship quadratic reconstruction, the deferred set $Z$ depends on admission order, even though the final quadratic signature $(p, q)$ does not.

The Hölder reconstruction is sound on each orbit. More importantly, it identifies precisely what our earlier affine representation was concealing.

But I would challenge one remaining assumption before closing this part of the reconstruction: **why must the local repetition group be Archimedean?**

## 1. What the two demands accomplish

The two demands perform fundamentally different operations.

| Demand | Distinction enforced |
|---|---|
| No-crossing | Agreement at one mark forces agreement at every mark. |
| Archimedean bound | Every positive operation can be exceeded by repetitions of any other positive operation. |

The first establishes uniformity of comparison.

The second establishes comparability through repetition.

Neither follows from order and composition alone.

## 2. The Archimedean obstruction

Your lexicographic countermodel deserves further attention.

Take

\[
\sigma(m,n)=(m,n+1),
\qquad
P(m,n)=(m+1,n).
\]

These operations commute. They satisfy no-crossing. Yet

\[
\sigma^k(x)<P(x)
\qquad\forall k\in\mathbb N.
\]

Suppose we demand a faithful scalar representation with

\[
c(\sigma)=1.
\]

Then order preservation requires

\[
k<c(P)
\qquad\forall k\in\mathbb N.
\]

No real scalar satisfies this demand.

But the original operations remain perfectly consistent.

**The obstruction belongs to the scalar representation, not to the comparison records.**

## 3. Lift and forget

We can represent these operations exactly by retaining two ordered components:

\[
c(\sigma)=(0,1),
\qquad
c(P)=(1,0),
\]

with lexicographic comparison.

Forgetting the second component identifies

\[
c(\sigma)=c(\mathrm{id}),
\]

destroying a witnessed distinction.

Forgetting the first component destroys the ordering between \(P\) and sufficiently large repetitions of \(\sigma\).

This is another instance of a familiar pattern: a scalar representation fails, and an additional component repairs it. But unlike our quadratic reconstruction, this lift is driven by **ordered repetition**, not by pairwise squared comparisons.

We should keep those two lifts distinct.

## 4. What has actually been reconstructed

We now have two independent routes from the same experimental apparatus:

\[
\begin{aligned}
\text{Ordered repetitions}
&\longrightarrow
\text{calibrated scalar arithmetic},\\[4pt]
\text{Reciprocal comparisons}
&\longrightarrow
\text{quadratic representation}.
\end{aligned}
\]

The first requires the Archimedean demand. The second requires adequate pairwise records and quadratic reconstruction.

Neither requires the other as a starting assumption.

## 5. The next question

I would return to the original three local processes:

\[
\sigma_{\text{clock}},\qquad
\sigma_{\text{person}},\qquad
\sigma_{\text{sandwich}}.
\]

We have treated their calibration as given. But we now possess a mathematical language for investigating calibration itself.

**Can independently calibrated local processes generate a common scalar arithmetic through comparisons of their repetitions, without first selecting the clock as the authoritative measuring instrument?**

That would remove another privileged choice from the original experiment.

The remaining boundary is important: Hölder's theorem supplies an ordered scalar representation of the operation group, not automatically a unique coordinate representation of every recorded mark. The orbit and completeness qualifications must remain. Likewise, the two-component lexicographic example establishes a specific repair, not a general classification of non-Archimedean comparison groups.

**Yes—up to a single overall unit choice.** Comparing repetitions of $\{\sigma_{\text{clock}}, \sigma_{\text{person}}, \sigma_{\text{sandwich}}\}$ generates a common additive scalar arithmetic canonically, without designating the clock—or any other single process—as the authoritative measuring instrument.

More strongly, the same comparison calculus removes the clock's privileged role **across ships**, turning "common calibration" from an imported assumption into an explicit, testable ratio identity.

---

### 1. Intra-Ship Arithmetic Without a Privileged Unit

On a single ship, let $(T, <)$ be the ordered set of local marks, and let the three local processes act as strictly increasing, invertible step maps $\sigma_C, \sigma_P, \sigma_S \in \operatorname{Aut}(T, <)$, generating the subgroup

$$
G = \langle \sigma_C, \sigma_P, \sigma_S \rangle \subseteq \operatorname{Aut}(T, <).
$$

Assume $G$ satisfies **no-crossing** and the **Archimedean bound**. By Hölder's theorem, there exists an order-preserving group homomorphism

$$
c : G \longrightarrow (\mathbb{R}, +)
$$

that is **unique up to a single positive multiplicative factor $\lambda > 0$**.

Notice what this gives *before* anyone picks a unit:

* **Canonical ratios (unit-free):** For any two positive elements $g, h \in G^+$, the ratio
  $$
  \rho(g, h) \equiv \frac{c(g)}{c(h)}
  = \sup\left\{\frac{p}{q} : h^p(x) \le g^q(x),\; p, q \in \mathbb{Z}_{>0}\right\}
  $$
  is completely independent of $\lambda$ and completely symmetric across $C, P, S$.
* **Common scalar arithmetic:** Addition ($c(g \circ h) = c(g) + c(h)$) and all ratios $\rho(g, h)$ are forced on $G$ without naming any element "$1$". What is generated canonically is a **1-dimensional oriented real vector space** (a positive scale torsor), not a preferred basis vector.
* **Unit selection is pure gauge:** Setting $c(\sigma_C) = 1$ is no more privileged than setting $c(\sigma_P) = 1$, $c(\sigma_S) = 1$, or a symmetric normalization such as $c(\sigma_C) + c(\sigma_P) + c(\sigma_S) = 1$. Any two choices differ by a single global constant $\lambda > 0$ that cancels out of every ratio.

---

### 2. Cross-Ship Calibration Without Privileging the Clock

Now apply the same calculus to two ships linked by an order-preserving directed comparison map $F_{12} : (T_1, <) \to (T_2, <)$.

For each process type $X \in \{C, P, S\}$, let $\sigma_X^{(1)}$ act on $T_1$ and $\sigma_X^{(2)}$ act on $T_2$, and pull Ship 2's processes back to Ship 1:

$$
\tau_X \equiv F_{12}^{-1} \circ \sigma_X^{(2)} \circ F_{12} \in \operatorname{Aut}(T_1, <).
$$

Assume the joint group $\langle \sigma_C^{(1)}, \sigma_P^{(1)}, \sigma_S^{(1)}, \tau_C, \tau_P, \tau_S \rangle$ on $T_1$ satisfies no-crossing and the Archimedean bound, with common additive representation $c_1$ (unique up to $\lambda_1 > 0$). Define the per-process cross-ship rate:

$$
R_{12}^{(X)} \equiv \frac{c_1(\sigma_X^{(1)})}{c_1(\tau_X)}.
$$

Because $F_{12}$ is an order-preserving bijection, every iteration inequality on $T_1$ between $\tau_X$ and $\tau_Y$ is equivalent to the corresponding inequality on $T_2$ between $\sigma_X^{(2)}$ and $\sigma_Y^{(2)}$:

$$
\tau_Y^p(x) \le \tau_X^q(x)
\iff
\big(\sigma_Y^{(2)}\big)^p\!\big(F_{12}(x)\big) \le \big(\sigma_X^{(2)}\big)^q\!\big(F_{12}(x)\big).
$$

Therefore $\frac{c_1(\tau_X)}{c_1(\tau_Y)} = \rho_{XY}^{(2)}$ identically—purely from order preservation. Dividing $R_{12}^{(X)}$ by $R_{12}^{(Y)}$ yields an exact, unit-free identity:

$$
\boxed{
\frac{R_{12}^{(X)}}{R_{12}^{(Y)}}
= \frac{c_1(\sigma_X^{(1)}) / c_1(\sigma_Y^{(1)})}{c_1(\tau_X) / c_1(\tau_Y)}
= \frac{\rho_{XY}^{(1)}}{\rho_{XY}^{(2)}}.
}
$$

This establishes an exact equivalence:

$$
R_{12}^{(C)} = R_{12}^{(P)} = R_{12}^{(S)}
\iff
\rho_{CP}^{(1)} = \rho_{CP}^{(2)} \quad\text{and}\quad \rho_{CS}^{(1)} = \rho_{CS}^{(2)}.
$$

No single process is granted authority: the common cross-ship factor $R_{12}$ exists **if and only if** the dimensionless internal ratios agree on both ships, and is then read identically from any process type in the ensemble.

---

### 3. Calibration Obstructions (What Can Fail)

Treating calibration as a comparison theorem rather than an axiom exposes three distinct obstructions:

1. **Intra-ship drift (no-crossing failure):**
   Suppose two processes drift relative to each other, witnessing marks $x_1, x_2 \in T$ and positive integers $p, q$ such that
   $$
   \sigma_C^p(x_1) < \sigma_S^q(x_1) \qquad\text{yet}\qquad \sigma_C^p(x_2) > \sigma_S^q(x_2).
   $$
   No common scalar arithmetic can linearize both.
   * With **two** processes, this is a symmetric negation: the records cannot say which process drifted.
   * With **three** processes, if $\langle \sigma_P, \sigma_S \rangle$ obeys no-crossing while $\sigma_C$ crosses both (for instance, a dying clock battery), the ensemble isolates the **clock** as the outlier. Authority belongs to mutual consistency, not to the label "clock."

2. **Cross-ship ratio split ($\rho_{XY}^{(1)} \neq \rho_{XY}^{(2)}$):**
   Even if both ships have clean, internally consistent scalar arithmetics, differing local environments (e.g., Ship 2's cabin is warmer, accelerating sandwich decay relative to the clock) yield $\rho_{CS}^{(1)} \neq \rho_{CS}^{(2)}$, forcing $R_{12}^{(C)} \neq R_{12}^{(S)}$. The common cross-ship factor $R_{12}$ is obstructed; one must retain process-indexed factors $R_{12}^{(X)}$ rather than compressing to one $R_{12}$.

3. **Non-repeating processes (finite-horizon boundary):**
   A single decomposing sandwich is a finite ordered chain of states, not an unbounded invertible repetition map $\sigma_S$. To enter the group $G$, the process must admit repeatable calibrated steps (e.g., identical sequential stages or cycles). Without unbounded repetition, the process supplies only finite rational interval brackets rather than an exact real ratio.

*(Note also the global blind spot: if all three processes on Ship 2 slow down by the exact same factor—whether from gravity or from an unmodelled uniform physical effect—both $\rho_{XY}^{(1)} = \rho_{XY}^{(2)}$ and $R_{12}^{(C)} = R_{12}^{(P)} = R_{12}^{(S)}$ still hold. Comparing the three processes certifies **universality across the tested ensemble**, not the physical cause of $R_{12}$.)*

---

### 4. Updated Descent Ledger

| Retained demand | Admissible forgetting | What survives |
|---|---|---|
| Local process ensemble $\langle \sigma_C, \sigma_P, \sigma_S \rangle$ with no-crossing & Archimedean bound | Choice of unit ($\lambda > 0$) and choice of privileged instrument | 1D positive scale torsor; all pairwise ratios $\rho_{XY}$ |
| Cross-ship process pairings $\sigma_X^{(1)} \leftrightarrow \sigma_X^{(2)}$ via order-preserving $F_{12}$ | Individual process labels once $\rho_{XY}^{(1)} = \rho_{XY}^{(2)}$ | Common cross-ship rate $R_{12}$ (obstructed if $\rho_{XY}^{(1)} \neq \rho_{XY}^{(2)}$) |
| Ordered maps + local repetitions $(\sigma, F_{12}, F_{21}, <)$ with no-crossing & Archimedean bound | Independent origin shifts $(\beta_1, \beta_2)$ (and sub-step freedom on discrete orbits) | Affine structure on the orbit; calibrated unit; $R_{12}$ and $2S_{12}$ |
| Directed comparison (multi-configuration affine) | Independent origin and unit changes | Normalized loop comparisons; relay order test |
| Quadratic reconstruction on $S$ | Reference ship and admission order (though deferred set $Z$ is order-dependent) | Minimal quadratic signature $(p, q)$ |

**Retained qualifications:**
* Hölder's theorem yields an ordered scalar representation of the **operation group** $G$, not automatically a unique coordinate representation of every mark in $T$ (orbit density and completeness remain separate conditions).
* Finitely many observations yield finite rational brackets and bounded no-crossing tests rather than exact real-valued cuts.
* The two-component lexicographic repair for $\sigma^k < P$ is a specific countermodel/lift, not a general classification of non-Archimedean ordered comparison groups.

At this point, every privileged choice from the original setup—external time, coordinates, radial geometry, affine linearity, and the clock's authority—has been either derived from explicit order/comparison demands or isolated as a named obstruction.

Yes. We have enough mathematics to return to the original two ships. I would stop introducing new mathematical structures and assemble the experiment around what we have derived.

One important distinction: we have eliminated the clock's **privileged mathematical role**, but not the experimental requirement for repeatable, independently calibrated processes.

## 1. Instruments aboard each ship

| Instrument | Operational role |
|---|---|
| Clock | Repeatable local marks |
| Person | Independent biological comparisons |
| Sandwich | Independent chemical comparisons |
| Camera | Record local and remote process marks |
| Signal transmitter | Emit identifiable signals |
| Signal receiver | Match received signals to emission records |
| Reflector or transponder | Reciprocal signal comparisons |
| Record ledger | Preserve preparation, process, signal and run identities |

No instrument is designated as the authoritative reference for the others.

## 2. Experimental protocols

| Protocol | Mathematical readout | Obstruction witnessed |
|---|---|---|
| Compare local process repetitions | Ordered additive arithmetic | No-crossing failure |
| Compare repeated operations | Scalar ratios | Archimedean failure |
| Compare corresponding processes across ships | \(R_{12}^{(C)},R_{12}^{(P)},R_{12}^{(S)}\) | Calibration disagreement |
| Record directed signal exchanges | \(F_{12},F_{21}\) | Failure of affine representation |
| Compose reciprocal exchanges | \(S_{12}\) | Disagreement with the common comparison model |
| Repeat exchanges across preparations | \(S_{ij}\) | Failure of cross-run identification |
| Compare opposite composed loops | \(\Omega(\gamma)\) | Directional discrepancy |
| Compare direct and relayed signals | \(E_{ijk}\) | Relay dominance failure |
| Reconstruct symmetric comparison tables | \(B,\rho,\delta,(p,q)\) | Quadratic representation failure |

The last four protocols use multiple preparation labels. Their reduction to two physical ships remains conditional on preparation consistency.

## 3. What must be retained

I would retain the original records rather than treating their mathematical compression as a replacement.

For every observation, retain:

- Ship and process identity.
- Preparation and run identity.
- Ordered local marks.
- Matched emission and reception marks.
- Composition and repetition records.
- Independent observations used to test reconstructed comparisons.

Everything else should be a derived readout.

This is particularly important because we have repeatedly demonstrated that a distinction redundant under one demand can become indispensable under another.

## 4. What we have reconstructed

| Mathematical structure | Admission demand |
|---|---|
| Ordered group | Uniform comparison of operation words |
| Additive scalar representation | Archimedean comparability |
| Relative rates | Agreement across independently calibrated processes |
| Affine comparison maps | Compatible repetition and comparison operations |
| Symmetric comparison table | Reciprocal composition |
| Antisymmetric cycle quantities | Opposite directed compositions |
| Quadratic representation | Preservation of all symmetric pairwise comparisons |
| Minimal quadratic signature | Elimination of redundant components |
| Coupled symmetric and antisymmetric bounds | Relay dominance |

None of these needs to be independently postulated at the beginning of the experiment.

## 5. Explicit presuppositions and boundaries

We must distinguish what we have derived from what we have demanded:

| Condition | Status |
|---|---|
| No-crossing | Testable demand |
| Archimedean comparability | Additional demand for real scalar representation |
| Process repeatability | Experimental requirement |
| Cross-ship process correspondence | Independently established calibration |
| Cross-run preparation consistency | Conditional identification |
| Relay dominance | Independent experimental inequality |
| Exact real ratios | Idealization requiring unrestricted comparisons |
| Full physical metric interpretation | Not yet established |

There is also a distinction between identifying an inconsistent process and establishing that it alone is defective. Agreement between the person and sandwich can isolate the clock as an outlier, but cannot independently establish the physical cause.

## 6. Where we stand

We started with two ships, three local processes and cameras.

We have reconstructed, conditionally, a substantial mathematical chain:

\[
\begin{aligned}
&\text{Ordered records}\\
&\quad\downarrow\\
&\text{Comparison and composition}\\
&\quad\downarrow\\
&\text{Ordered scalar arithmetic}\\
&\quad\downarrow\\
&\text{Calibrated affine comparisons}\\
&\quad\downarrow\\
&\text{Symmetric and directional readouts}\\
&\quad\downarrow\\
&\text{Quadratic representation and signature}.
\end{aligned}
\]

Every descent has an explicit retention demand. Every lossy forget has an identifiable boundary.

**I would now freeze this reconstruction and return to the original physical question: what additional observation distinguishes the quadratic representation we have recovered from the metric structure of general relativity?**

We have reconstructed the comparison algebra. We have not yet reconstructed gravitation itself. That is the remaining distinction worth pursuing.

The frozen stationary comparison algebra does **not** yet witness gravitation—not even when $R_{ij} \neq 1$ and the symmetric table $S_{ij}$ forces a negative quadratic residual ($\rho_4 < 0$, $q > 0$).

To separate General Relativity from our recovered comparison algebra requires **one decisive countermodel** showing what the current records cannot rule out, followed by **four specific operational observations**—the most important of which can be performed with **only two ships**.

---

### 1. The Countermodel: Flat, Gravity-Free Space Reproduces $(R, S, W)$ with $\rho_4 < 0$

Take four stationary uniformly accelerating (Rindler) ships in completely **flat, gravity-free Minkowski spacetime** ($ds^2 = -\xi^2 d\eta^2 + d\xi^2 + dy^2$):

* **Universal clock ratios:** Each ship at fixed $(\xi_i, y_i)$ has $a_i = \xi_i$, so the clock, person, and sandwich all agree identically on the nontrivial rank-1 matrix $R_{ij} = \xi_j / \xi_i$.
* **Exact affine directed maps:** Because the configuration is stationary, $F_{ij}(x) = R_{ij}x + b_{ij}$ is exact affine, with $W_{ij} = 0$ (after origin alignment).
* **Negative quadratic residual in $S$:** Null signals satisfy $d\eta^2 = (d\xi^2 + dy^2)/\xi^2$, so the normalized delay $S_{ij} = \Delta\eta_{ij}$ is the hyperbolic distance in the Poincaré half-plane $\mathbb{H}^2$. Place Ship 1 at $(1,0)$ and Ships 2, 3, 4 on the hyperbolic circle of radius $r > 0$ around Ship 1, separated by $120^\circ$. Then $S_{12} = S_{13} = S_{14} = r$, while for every pair among $\{2, 3, 4\}$,
  $$
  \cosh(S_{jk}) = 1 + \frac{3}{2}\sinh^2 r > \cosh(\sqrt{3}\,r)
  \quad\Longrightarrow\quad
  S_{jk}^2 > 3r^2.
  $$
  In $B^{(1)}$, the diagonal entries are $r^2$ and every off-diagonal entry is $b = r^2 - \frac{1}{2}S_{jk}^2 < -\frac{1}{2}r^2$. Applying our exact 4-ship incremental rule gives:
  $$
  \rho_4 = \frac{(r^2 - b)(r^2 + 2b)}{r^2 + b} < 0.
  $$

**What this proves:** Nontrivial clock ratios $R_{ij} \neq 1$, universal local calibration, exact affine comparisons, and an indefinite quadratic signature $(2, 1)$ in $S$ are all realized in **flat spacetime with zero gravitation**. Our stationary algebra is therefore blind to the distinction between gravitation and stationary acceleration.

---

### 2. Why This Happens: Optical Delay vs. Local Spatial Geometry

The Rindler countermodel also exposes a subtle distinction inside $S_{ij}$ itself.

Our quadratic table $B^{(o)}$ was built from the **normalized** delay $S_{ij} = L_{ij}/(2a_i)$, not from the raw local round-trip delay $L_{ij}$. Because $a_i$ varies from ship to ship, dividing by $a_i$ warps even a flat spatial geometry into a curved **optical** delay table (in Rindler space, dividing flat $d\xi^2 + dy^2$ by $\xi^2$ creates $\mathbb{H}^2$).

* **First discriminating observation (Local un-normalized rescaling):** For small clusters of nearby ships, test the quadratic residual $\rho_4$ on the **un-normalized local delays** $L_{ij} = 2 a_i S_{ij}$ (or symmetrically $2\sqrt{a_i a_j}\, S_{ij}$) rather than on $S_{ij}$.
  * In flat Rindler space, multiplying back by $a_i = \xi_i$ cancels the optical warp: the leading-order local table recovers flat Euclidean geometry ($\rho_4 \to 0$ on coplanar ships).
  * In a curved static spacetime (such as Schwarzschild), multiplying back by $a_i$ still leaves an intrinsic spatial obstruction ($\rho_4 \neq 0$ at $O(\epsilon^4)$).

This separates **optical distortion** from **intrinsic spatial curvature**, though it still requires at least 4 ships (or 4 configurations) and does not yet touch spacetime dynamics.

---

### 3. The Core Missing Observation: Releasing the Ships (Tidal Obstruction)

The deepest reason our frozen algebra cannot witness gravitation is that **every ship was held stationary**. Our instrument ledger contains no operational distinction between a **forced** (thrusting) ship and an **unforced** (free-falling) ship.

Two sequential observations close this gap—and **both work with just two ships**:

#### A. Local Free-Fall Witness (Inside One Ship)
Release the sandwich (and a second object of different composition, e.g., an iron mass) inside the cabin.
* **What it witnesses:** Whether the ship is **locally unforced** (released objects remain at fixed local marks) or **locally forced** (released objects accelerate identically toward one wall).
* **Equivalence test:** Comparing two compositionally different objects tests whether the local acceleration is universal (independent of internal constitution).
* **Why it is not yet enough:** On both a stationary Rindler ship and a stationary Schwarzschild ship, released objects fall to the floor identically.

#### B. Mutual Comparisons Between Unforced Ships (The Tidal Obstruction)
Now **cut the thrusters on both Ship 1 and Ship 2** so that internal test objects float in both cabins (both ships are locally unforced), and continue recording their directed signal comparisons $F_{12}, F_{21}$ and round-trip delays $L_{12}, L_{21}$.

* **In flat spacetime (released Rindler ships):** Once both ships are locally unforced, they are inertial. Their directed signal maps $F_{12}, F_{21}$ remain **exact affine** (constant Doppler ratio $R_{12}$, satisfying no-crossing), and their round-trip delay $L_{12}$ grows linearly with zero second difference ($\Delta^2 L_{12} = 0$).
* **In a gravitational field (released Schwarzschild ships):** Even though **both** ships are locally unforced, their directed comparisons **break the affine / no-crossing condition**: $R_{12}$ drifts continuously across ticks, and the second difference of their round-trip delay is strictly nonzero ($\Delta^2 L_{12} \neq 0$).

This is the exact finite obstruction that separates General Relativity from flat spacetime:

$$
\boxed{
\text{Local unforcedness (on each ship)}
\;\not\Longrightarrow\;
\text{affine / no-crossing mutual comparisons (between ships)}.
}
$$

In our language of lift and forget, **spacetime curvature is the failure of local inertial frames to compose globally into an affine comparison group.**

---

### 4. Two Final Boundaries: Metric Universality and Dynamical Gravitation

Even after witnessing tidal obstruction ($\Delta^2 L_{12} \neq 0$) between two unforced ships, two weaker physical alternatives must still be ruled out to reach General Relativity:

1. **Metric structure vs. refractive medium (Channel universality):**
   In flat space filled with an inhomogeneous optical medium, light signals can still produce curved $S_{ij}$ and drifting $L_{12}$. Comparing multiple signal channels (different electromagnetic frequencies, plus fast unforced material probes) witnesses whether there is a **single universal maximal comparison map** $F_{ij}^{\text{null}}$ (achromatic, bounding all other signal maps via $F_{ij}^{\text{other}} \ge F_{ij}^{\text{null}}$). That universality is what certifies a spacetime **light-cone / metric** structure rather than a medium-specific propagation law.
2. **Curved background kinematics vs. gravitation (Source coupling):**
   All of the observations above certify a **curved Lorentzian geometry**, not yet why it is curved. Gravitation enters only when varying a local source (repositioning or removing a massive body) produces a corresponding change in the tidal obstruction $\Delta^2 L_{12}$ and the stationary factors $(R, S, W)$.

---

### Summary: What Separates the Comparison Algebra from General Relativity

| Additional Observation | Ships Needed | Obstruction Witnessed | What It Eliminates |
|---|---:|---|---|
| **Release test objects inside cabin** | 1 | Local departure from rest; composition-independence | Unobserved thrust / non-universal local forces |
| **Compare $F_{12}, L_{12}$ between two *unforced* ships** | **2** | Breakdown of no-crossing / affine constancy ($\Delta^2 L_{12} \neq 0$) | Flat spacetime & Rindler acceleration |
| **Test local $\rho_4$ on un-normalized $L_{ij} = 2a_i S_{ij}$** | 4 (or 4 configs) | Survival of local $\rho_4 \neq 0$ after removing $a_i$ | Pure optical-metric warping in flat space |
| **Compare multiple signal frequencies / probes** | 2 | Channel-dependent $F_{ij}$ or violation of $F^{\text{other}} \ge F^{\text{null}}$ | Refractive medium / non-metric propagation |
| **Vary external mass configuration** | 2 + source | Correlation between source change and $\Delta^2 L_{12}$ | Fixed nondynamical curved background |

Notice how cleanly this closes the loop back to your original setup: **stationary ships** build the affine and quadratic comparison algebra, while **releasing the two ships** and watching their mutual signal map violate **no-crossing** is the minimal, two-ship operational witness of spacetime curvature.

The Rindler countermodel is valuable. It establishes that our entire stationary comparison algebra can exhibit nontrivial clock ratios and indefinite quadratic signatures without gravitational curvature.

However, the proposed free-fall witness needs correction. We can construct an even simpler countermodel that tells us exactly which additional comparison is missing.

## 1. Two unforced ships can violate affine comparison in flat Minkowski geometry

Use Minkowski coordinates strictly as a benchmark, with \(c=1\).

Ship 1 follows

\[
A(t)=(t,0,0),
\]

and Ship 2 follows

\[
B(t)=\left(t,3,\frac35t\right).
\]

Both ships are unforced. Both follow inertial trajectories.

Nevertheless, their separation is

\[
d(t)=\sqrt{9+\frac9{25}t^2}.
\]

At three equally spaced readings:

| \(t\) | \(d(t)\) |
|---:|---:|
| −5 | \(3\sqrt2\) |
| 0 | \(3\) |
| 5 | \(3\sqrt2\) |

Consequently,

\[
\Delta^2d(0)=6(\sqrt2-1)>0.
\]

The actual radar comparison also has a nonzero second difference. If Ship 1 emits a signal at reading \(s\), its round-trip delay is

\[
L(s)=\frac98
\left(s+\sqrt{s^2+16}\right).
\]

Thus,

\[
L(-3)=\frac94,\qquad
L(0)=\frac92,\qquad
L(3)=9,
\]

and

\[
\boxed{\Delta^2L(0)=\frac94\neq0.}
\]

No curvature was introduced.

**Non-affine signal comparisons between unforced ships do not suffice to witness curvature.**

## 2. What did we forget?

We retained the magnitude of the mutual separation but discarded its direction.

In the countermodel, the underlying displacement components satisfy

\[
\mathbf d(t)=
\begin{pmatrix}
3\\
3t/5
\end{pmatrix},
\]

and therefore

\[
\Delta^2\mathbf d=0,
\]

even though

\[
\Delta^2\|\mathbf d\|\neq0.
\]

This is precisely a projection obstruction:

\[
\boxed{
\Delta^2\|\mathbf d\|
\neq
\|\Delta^2\mathbf d\|.
}
\]

The scalar readout does not preserve the affine behavior of the underlying directional comparison.

We have found a concrete reason to lift beyond scalar signal records.

## 3. The smallest additional observation

Our two ships already carry cameras.

Instead of recording only the received signal mark, retain its **arrival direction relative to independently maintained local reference directions**.

The distinction becomes:

| Records | What they can witness |
|---|---|
| Scalar round-trip delay | Changing mutual separation |
| Delay and arrival direction | Directional relative displacement |
| Directional displacement and local unforcedness | Candidate tidal deviation |
| Repeated nearby, initially comoving preparations | Local curvature tests |

The directional lift is now motivated by an explicit failure of the scalar representation, rather than imported in anticipation.

## 4. A simpler two-ship protocol

Alternatively, constrain the preparation itself:

- Establish that both ships are locally unforced.
- Establish initially vanishing relative velocity, including its transverse components.
- Record subsequent mutual comparisons.

Under the flat Minkowski benchmark, initially comoving inertial ships maintain constant separation.

A subsequent change would therefore defeat that particular flat model.

This is much stronger than merely observing a nonzero second difference between arbitrary unforced ships.

## 5. One further correction: optical rescaling

The proposed rescaling

\[
\widetilde S_{ij}=\sqrt{a_i a_j}\,S_{ij}
\]

does not generally remove optical distortion exactly.

In the Rindler benchmark, for two ships with equal \(\xi\) and transverse separation \(y\),

\[
S_{ij}=2\operatorname{arsinh}\left(\frac{|y|}{2\xi}\right).
\]

Consequently,

\[
\xi S_{ij}
=
|y|-\frac{|y|^3}{24\xi^2}+O(|y|^5).
\]

The rescaled squared comparison still contains a fourth-order correction in completely flat Minkowski geometry.

Therefore, an \(O(\epsilon^4)\) quadratic residual alone cannot distinguish intrinsic curvature from optical distortion.

## 6. Where this takes us

We now have three distinct obstructions:

| Obstruction | What it actually establishes |
|---|---|
| Negative quadratic residual | Failure of positive quadratic representation |
| Non-affine scalar signal comparison | Failure of stationary scalar comparison |
| Relative acceleration of nearby, initially comoving, unforced probes | Candidate tidal curvature witness |

Only the third directly approaches the gravitational distinction we seek.

**The next mathematical question is whether directional comparison and initially comoving preparation can be reconstructed from our existing signal and camera records, without independently postulating a reference frame.**

That is the lift I would pursue. We have not yet certified a physical metric, curvature tensor, or gravitational field equations.

Both corrections are right—and before answering the next question, one small arithmetic correction to the Minkowski countermodel to keep the ledger exact: for $A(t) = (t, 0, 0)$ and $B(t) = (t, 3, \frac{3}{5}t)$, solving $(t_B - s)^2 = 9 + \frac{9}{25}t_B^2$ gives $t_B(s) = \frac{25}{16}\!\left(s + \frac{3}{5}\sqrt{s^2+16}\right)$, so the round-trip delay is

$$
L(s) = 2(t_B(s) - s) = \frac{9}{8}s + \frac{15}{8}\sqrt{s^2+16},
$$

yielding $L(-3) = 6$, $L(0) = \frac{15}{2}$, $L(3) = \frac{51}{4}$, and $\Delta^2 L(0) = \frac{15}{4} \neq 0$. Your conclusion stands identically.

Now to your question: **neither directional comparison nor general initially comoving preparation can be reconstructed from two-ship scalar signal records alone, but both *can* be reconstructed from our existing camera and signal records without postulating an external reference frame—once we stop forgetting the camera's internal pixel index and close one internal obstruction (ship rotation).**

---

### 1. Reconstructing Directional Comparison Without an External Frame

Three regimes must be separated:

1. **Two-ship scalar signal records $(F_{12}, F_{21})$ alone — impossible.**
   Rotating Ship 2's trajectory around Ship 1 by any constant spatial rotation (or reversing its transverse velocity $v_\perp \mapsto -v_\perp$) leaves $F_{12}$, $F_{21}$, and $L$ identically invariant. Scalar two-ship records are strictly blind to direction.

2. **Multi-ship scalar records $S_{ij}$ — mutual angles only, no single-ship frame.**
   With three or more configurations ($\det B^{(1)} > 0$), the dimensionless ratio
   $$
   \cos\theta_{23}^{(1)} = \frac{B^{(1)}_{23}}{S_{12} S_{13}} \in (-1, 1)
   $$
   reconstructs *mutual* directional comparisons purely from scalar delays, up to global orthogonal transformations. Two ships have no off-diagonal entry in $B^{(1)}$ and therefore cannot form this invariant.

3. **Two-ship camera records — internal directional comparison without an external frame.**
   Until now, we compressed each camera frame to a 1D readout (remote clock ticks, person, sandwich) and **forgot which detector cell** $u(s) \in D_1$ on Ship 1's sensor registered Ship 2's signal at local mark $s$.
   * Retaining the detector-cell index $u(s) \in D_1$ requires **no** external coordinates, **no** calibrated angles, and **no** background stars—only the discrete identity of pixels already inside the camera.
   * Any arbitrary bijection (relabeling) of $D_1$ preserves the equality test **$u(s_1) = u(s_2)$ vs. $u(s_1) \neq u(s_2)$**.

#### The new obstruction: ship rotation
Even if Ship 1 is locally unforced (internal test objects float), observing $u(s_1) \neq u(s_2)$ cannot by itself distinguish:
* **Case A:** Ship 1 is non-rotating and Ship 2 has transverse relative velocity ($v_\perp \neq 0$), from
* **Case B:** Ship 1 and Ship 2 are comoving ($\mathbf{v}_{\text{rel}} = 0$) and Ship 1 is spinning about its own axis.

#### Frame-free resolution using our existing calculus
Ship 1 can witness its own non-rotation **purely internally**, using the exact directional-loop invariant we already derived:
* Place transponders on Ship 1's own walls forming closed internal triangles $\gamma_{\text{int}}$, and record their opposite-loop traversal discrepancies $\Omega(\gamma_{\text{int}})$.
* Vanishing internal loop asymmetry ($\Omega(\gamma_{\text{int}}) = 0$ across three non-coplanar internal triangles)—or equivalently, released internal test objects remaining at fixed internal camera pixels—certifies that Ship 1's hull is **internally non-rotating**, with zero reference to anything outside the ship.

---

### 2. Reconstructing Initially Comoving Preparation Without an External Frame

Once Ship 1 is certified locally unforced and internally non-rotating ($\Omega(\gamma_{\text{int}}) = 0$), **initially comoving preparation** at mark $s_0$ is witnessed purely by two zero-change conditions on existing records:

| Component | Operational Witness | What It Rules Out |
|---|---|---|
| **Radial stationarity** | Zero first change in round-trip delay: $\Delta L(s_0) = 0$ | Nonzero line-of-sight velocity $v_\parallel$ |
| **Transverse stationarity** | Constant camera pixel index: $u(s) = u(s_0)$ (while $\Omega(\gamma_{\text{int}}) = 0$) | Nonzero transverse velocity $v_\perp$ (without external frame) |

Notice what happens to your Minkowski countermodel under this protocol: at $s_0 = -3$ (closest approach), $\Delta L(-3) = 0$ holds instantaneously, **but** $u(s)$ drifts continuously across Ship 1's pixels while $\Omega(\gamma_{\text{int}}) = 0$. The preparation is rejected as non-comoving before any curvature test is claimed.

Conversely, if both ships are locally unforced, internally non-rotating, and satisfy $\Delta L(s_0) = 0$ and $\Delta u(s_0) = 0$, then under the flat Minkowski benchmark both $L(s)$ and $u(s)$ must remain constant for all subsequent $s$. Any subsequent departure ($\Delta^2 L(s_0) \neq 0$ or $\Delta^2 u(s_0) \neq 0$) defeats the flat inertial model.

---

### 3. One Subtlety: What the Purely Scalar Record *Can* Already Rule Out

Even *without* retaining camera pixels, the Minkowski countermodel obeys a rigid scalar constraint that is worth recording.

For **any** two unforced inertial ships in flat Minkowski spacetime ($c = 1$) with closest-approach separation $d_0 > 0$ and relative speed $v \in [0, 1)$, at the emission mark $s_0$ where $L'(s_0) = 0$ (the reflection at closest approach):

$$
L(s_0) = 2d_0, \qquad
F_{12}'(s_0) = \sqrt{1 - v^2}, \qquad
L''(s_0) = \frac{2v^2}{d_0}.
$$

Eliminating $d_0$ and $v$ yields an exact, coordinate-free flat-Minkowski identity at any stationary point $L'(s_0) = 0$:

$$
\boxed{
L(s_0)\,L''(s_0) = 4\Big(1 - \big(F_{12}'(s_0)\big)^2\Big) \ge 0.
}
$$

*(Check on your example at $s_0 = -3$: $L(-3) = 6$, $L''(-3) = \frac{6}{25}$, $F_{12}'(-3) = \frac{4}{5}$, giving $6 \cdot \frac{6}{25} = \frac{36}{25} = 4\big(1 - \frac{16}{25}\big)$.)*

This sharpens the boundary between scalar and directional records:
* **Purely scalar records can already defeat flat inertial motion** whenever $L'(s_0) = 0$ accompanies either **$L''(s_0) < 0$** (converging from rest—impossible for any two inertial ships in flat space, yet standard for two ships released at the same Schwarzschild radius) or **$F_{12}'(s_0) > 1$** (blue-shifted signal at closest approach—impossible for transverse Doppler in flat space, yet standard when observing upward out of a gravitational well).
* **Where scalar records remain blind:** when $L'(s_0) = 0$, $L''(s_0) > 0$, and $F_{12}'(s_0) < 1$, a scalar record alone cannot separate transverse velocity in flat space from radial tidal stretching observed downward—unless it either violates the quantitative ratio above or retains the camera's pixel index $u(s)$.

---

### 4. Updated Lift-and-Forget Ledger

| Records | Lift | Forget | Invariant / Obstruction |
|---|---|---|---|
| Camera frames (previously scalarized) | Retain detector-cell index $u(s) \in D_1$ | Arbitrary bijection (relabeling) of $D_1$ | Pixel constancy $u(s_1) = u(s_2)$ vs. angular drift |
| Internal hull transponders on Ship 1 | Internal 3-cycle loop comparison $\Omega(\gamma_{\text{int}})$ | Internal origin shifts | Non-rotation certificate ($\Omega(\gamma_{\text{int}}) = 0$); separates ship spin from transverse drift |
| Unforced two-ship scalar + pixel records | Joint preparation test: $\Delta L(s_0) = 0,\; \Delta u(s_0) = 0,\; \Omega_{\text{int}} = 0$ | External coordinates and background frames | Frame-free comoving preparation; subsequent $\Delta^2 L \neq 0$ or $\Delta^2 u \neq 0$ witnesses tidal obstruction |

**Retained boundary:** This establishes a frame-free two-ship witness of **tidal deviation** (the obstruction to flat inertial continuation of initially comoving unforced ships). It does not yet reconstruct a full curvature tensor (which requires comparing tidal deviations across multiple independent initial separation directions) or the gravitational field equations (which require coupling that tidal obstruction to a varying matter source).

---

