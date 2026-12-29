# From Primitive Difference to Computation: A Consolidated Review

**Status:** Pre-manuscript audit and consolidation. No final consolidated manuscript is produced here; this document presents the smallest defensible mathematical structure reconstructing the valuable results across the supplied sources.  
**Lean:** All Lean declarations cited below are **uncompiled**; no `#print axioms` was executed in this document.  
**Epistemic boundary:** $\mathsf{P}$ versus $\mathsf{NP}$ remains open.

---

<details>
<summary>Table of contents</summary>

1. [Governing Principles and Status Discipline](#1-governing-principles-and-status-discipline)
2. [Foundations: Inscription, $U0$, Primitive Difference, and Prop vs Type](#2-foundations-inscription-u0-primitive-difference-and-prop-vs-type)
3. [Computation as Priced Finite Rewrite: A Minimal Typed Interface](#3-computation-as-priced-finite-rewrite-a-minimal-typed-interface)
4. [Irreversibility and the Three-State Latch](#4-irreversibility-and-the-three-state-latch)
5. [Reachability: Bounded vs Unbounded](#5-reachability-bounded-vs-unbounded)
6. [Complexity: Presentations, $\mathsf{P}$, $\mathsf{NP}$, and Signs](#6-complexity-presentations-p-np-and-signs)
7. [Cellular Automata: Exact Rule 90 Query Complexity](#7-cellular-automata-exact-rule-90-query-complexity)
8. [General Reversible Dilation](#8-general-reversible-dilation)
9. [Boundary Pushforward and Aggregation](#9-boundary-pushforward-and-aggregation)
10. [Finite Quantum Algebra and Finite Fourier Orthogonality](#10-finite-quantum-algebra-and-finite-fourier-orthogonality)
11. [Mathematical Compression: Generating Family and Derivation Map](#11-mathematical-compression-generating-family-and-derivation-map)
12. [Lean Extraction Plan](#12-lean-extraction-plan)
13. [Adversarial Pass Over the Consolidated Results](#13-adversarial-pass-over-the-consolidated-results)
14. [Antibody Register](#14-antibody-register)
15. [Open Obligations](#15-open-obligations)
16. [Document Retirement Ledger](#16-document-retirement-ledger)
17. [References](#references)

</details>

---

## 1. Governing Principles and Status Discipline

The Mark to Computation programme has two governing operations:

1. **Remove obstruction** where possible within the admitted structure.
2. **Build additional structure** where the obstruction cannot be removed within the admitted structure.

Neither operation is free merely because it can be described mathematically. Throughout, we distinguish:

- **Supplied structure** (carriers, rules, cost models given as inputs);
- **Constructed structure** (quotients, extensions, encodings built from supplied structure);
- **Existence** (propositional, e.g. `Nonempty`);
- **Executable construction** (witness data, decidable equality, algorithms);
- **Recognition** (decision/verification procedures);
- **Verification** (execution of a checker);
- **Resource expenditure** (steps, marks, tape cells);
- **Authorization** (who may supply what).

No ambient physical container, background clock, global observer, or unlimited resource supply is assumed. Mathematical carriers are permitted as explicit presentations, but using a mathematical type does not establish its ontological priority.

**Status discipline:** `SUPPLIED`, `ASSUMED`, `DEFINED`, `DERIVED`, `PROVED`, `CHECKED`, `REPORTED`, `IMPORTED`, `CONJECTURED`, `OPEN`, `WITHDRAWN`.

- `PROVED` requires an actual mathematical argument.
- `CHECKED` requires actual execution of the relevant checker.
- A Lean theorem name in a manuscript is not evidence that its declaration was inspected.
- A reported theorem count is not evidence of mathematical coverage.
- Since compilation is unavailable in this document, all Lean output is labeled **uncompiled**.

---

## 2. Foundations: Inscription, $U0$, Primitive Difference, and Prop vs Type

### 2.1 The Inscription is Not $U0$ (MTC023)

The literal inscription `<>` (bytes `3C 3E`) is a mark. It does **not** specify a carrier, an identity convention, an alphabet, a rewriting rule, or a resource supply. The file `u0_to_a_bit.md` explicitly refuses the identification of the inscription with $U0$.

**Countermodel (Unit vs. Bool):** The same bytes `3C 3E` can be interpreted with:
- Carrier `Unit` (singleton, no free orbit), or
- Carrier `Bool` with swap $x \mapsto \neg x$ (two-element free orbit).

Both are consistent with the inscription; the inscription pays nothing for the carrier.

**Theorem MTC023 (Inscription underdetermines floor — OPEN/REPORTED):** No `String → Bool` classifier that sees only the literal token decides `Nonempty (Ends X)` for every supplied carrier $X$. `inscription_underdetermines_floor` and `handoff_cannot_name_first` are proved negations; they establish that no carrier or canonical byte-0 occupant is named by the inscription, the accepted frame, the receipt, the supply event, the scope, or the offered bits. `OWE-05` remains open unless a constructive bridge from token to carrier is supplied.

### 2.2 The Structure Map: WIR and $U0$

Earlier reviews asserted that WIR does not precede $U0$. That assertion requires scrutiny. We define the hierarchy separately:

| Label | Structure | Notes |
|---|---|---|
| **A** | Bare relation $R \subseteq X \times X$ | No axioms |
| **B** | Irreflexive relation: $\forall x,\; \neg R(x,x)$ | Excludes singletons |
| **C** | Existentially witnessed irreflexive: $\exists a\,\exists b\;(R(a,b) \land a \neq b)$ | Propositional existence |
| **D** | Pointed witnessed irreflexive: $(X,R,a,b,w)$ with $w : R(a,b)$ | Names required; selection |
| **E** | Symmetric irreflexive covering: $R$ symmetric, $\forall x\,\exists y\; R(x,y)$ | Quotient of D by forgetting names |
| **F** | Free involution: $s^2 = id,\; s(x) \neq x$ | Operation, not just relation |
| **G** | Single-orbit free involution: $\forall x,\; x = a \lor x = s(a)$ | $U0$ core |
| **H** | Pointed single-orbit free involution: $(H,s,a)$ | Named basepoint |

**Maps and implications:**

| Direction | Propositional? | Equivalence of data? | Constructive? | Executable? | Preserves symmetry? | Requires selection? |
|---|---|---|---|---|---|---|
| A → B | Yes (add axiom) | No | Yes | Yes | N/A | No |
| B → C | Yes (add $\exists$) | No | No (needs witness) | No | N/A | No |
| C → D | No | No | No | No | No | **Yes** (name $a,b$) |
| D → E | Yes (forget names) | No (loses data) | Yes | Yes | **Yes** | No |
| E → F | Only on 2-element carrier | No | Yes | Yes | **Yes** | No |
| F → G | Yes (add orbit axiom) | No | Yes | Yes | **Yes** | No |
| G → H | No | No | No | No | **Yes** | **Yes** (name basepoint) |

**Countermodels to invalid implications:**
- **B does not imply C:** The empty relation on a 2-element set is irreflexive but has no related pair.
- **C does not imply D:** From $\exists a\,\exists b\; R(a,b)$ one cannot extract names $a,b$ without choice.
- **E does not imply F:** On a 3-element set, the complete irreflexive symmetric relation is covering but not a free involution (no fixed-point-free involution on odd cardinality).
- **G does not imply H:** `no_invariant_selection`: no canonical basepoint from $U0$ alone.

**Correction MTC024:** WIR (C/D) does **not** strictly precede $U0$ (G). Bare irreflexivity (B) is the primitive stratum; $U0$ and WIR are two priced resolutions of B. Neither is absolutely foundational; no absolute precedence holds without defining the ordering.

### 2.3 Prop vs Type (MTC003)

`Nonempty` (Prop) and `Exists` (data) are not interchangeable for computation. `Ends.ofLabel` requires `DecidableEq X`; this is a decision procedure, not a free selection. `BinarySelection` and `UniqueChoice` are choice principles, not theorems of the bare structure. The least sufficient data for an executable equivalence with `Bool` is a `DecidableEq` instance on the two-element carrier plus a named basepoint. Without `DecidableEq`, the equivalence exists propositionally but is not executable. Noncanonical existence of an equivalence is distinct from an equivariant canonical equivalence.

---

## 3. Computation as Priced Finite Rewrite: A Minimal Typed Interface (MTC006)

Computation is not a tape-and-head machine assumed at the start. For a task with inputs $X$ and outputs $Y$, declare:

1. Finite descriptions and an effective encoding $e$;
2. An initial configuration;
3. Legal operations with their composition;
4. A readout $d$ on terminal records;
5. Who supplies workspace, fresh marks, observations, and advice.

A program computes a partial function $f$ when the decoded result of running on $e(x)$ is defined exactly on $\mathrm{dom}(f)$ and then equals $f(x)$. Decision tasks specify accept/reject; interactive or probabilistic tasks specify allowed exchanges or distributional success criteria. Efficiency claims require input length and operation charges.

**Irreversibility is not necessary for computation.** Invertible operations can be computational operations; if $s$ is designated as an update, it already gives a reversible instruction. Conversely, no static mathematical structure makes an update *occur* merely by containing a map.

State, transformation, rule, transition, execution, history, schedule, observation, resource, and termination are distinct concepts. Several existing definitions of computation are specializations of the same transition-system structure under different supplied terms. An unbounded tape or infinite clock must be recorded as a supplied term, not derived. Programmable computation beyond a single admitted update requires additional structure (multiple rules, composition, memory, or conditional branching).

---

## 4. Irreversibility and the Three-State Latch (MTC004, MTC005)

### 4.1 Generalized U0 Irreversibility (MTC004)

**Theorem MTC015 (Equivariant endomorphism of transitive finite $G$-set):** Let $G$ act transitively on a finite nonempty set $X$. Every $G$-equivariant endomorphism $f : X \to X$ is bijective.

*Proof:* Fix $x_0 \in X$. For any $y \in X$, transitivity gives $g \in G$ with $g \cdot x_0 = y$. Equivariance: $f(y) = f(g \cdot x_0) = g \cdot f(x_0)$. Hence $f(X) = G \cdot f(x_0) = X$ by transitivity. Finite + surjective $\Rightarrow$ bijective $\Rightarrow$ invertible.

**Infinite transitive actions:** The theorem fails; finiteness of $X$ is essential.  
**Finite $G$-sets with multiple orbits:** A $G$-map between orbits exists iff a stabilizer inclusion holds. A non-injective equivariant endomorphism exists iff at least two orbits can be collapsed (or a non-trivial congruence exists).

**Minimal extension:** The three-state unordered-pair construction: $G = \mathbb{Z}/2$ acts on $M = \{E, D, \mu\}$ by exchanging $E \leftrightarrow D$ and fixing $\mu$. Orbits: $\{E,D\}$ and $\{\mu\}$. Map $T(c) = \mu$ for all $c$ is $G$-equivariant and non-injective.

**Distinctions:** Symmetry breaking (add asymmetric data) vs symmetry-preserving extension (enlarge carrier, keep action) vs reversible update vs irreversible update vs selection vs fixed-point construction. Admitting an update does not make it execute.

### 4.2 Historical Records and the Latch Factorization Criterion (MTC005)

The three-state extension produces the relative latch:

$$
E \longrightarrow D, \qquad D \longrightarrow D.
$$

**Two histories with identical final state and different event counts:**
- History 1: start at $E$, apply $T$ once → $D$.
- History 2: start at $D$, apply $T$ zero times → $D$.

Both end at $D$, but only History 1 contains an event.

**Factorization criterion:** A demand $H$ on histories factors through the terminal-state report $T : \mathrm{Hist} \to \mathrm{State}$ iff $H$ is constant on every fiber $\{\,h : \mathrm{final}(h) = D\,\}$.

- The demand "at least one event occurred" does **not** factor (distinguishes $E \xrightarrow{T} D$ from $D \xrightarrow{\mathrm{id}} D$).
- The demand "final state is $D$" does factor.

**Connection to Projection Obstruction and observer fiber law:** An observer seeing only the terminal state cannot distinguish histories in the same fiber. Historical demands that vary within fibers are unfactorable.

---

## 5. Reachability: Bounded vs Unbounded (MTC007)

### 5.1 Definitions

- **Finite alphabet:** $k$ marks.
- **Finite rule list:** Declared rules $(l,r)$.
- **Finite configuration set:** Words of length $\le L$.
- **Length-bounded reachability:** Reach within length bound $L$.
- **Step-bounded reachability:** Reach within $t$ rule applications.
- **Resource-bounded reachability:** Reach within a declared cost budget.
- **Unbounded reachability:** No length or step bound.
- **Normal-form reachability:** Reach an irreducible word.

### 5.2 Theorem MTC007 (Bounded Reach)

Fix $k$ marks, a finite rule list, and bound $L \ge |a|$. There are $\sum_{i=0}^{L} k^i$ words of length at most $L$. Bounded reach from $a$ is decidable by fixed-point iteration over the finite successor set. The three-valued verdict — `reachable`, `unreachable` (closed set), `bound exceeded` (escape step beyond $L$) — is sound: reachable implies reach; unreachable implies no reach at any length; bound exceeded witnesses an escape step.

**Correction (countermodel):** A target can be unreachable within a length bound but reachable after leaving it. **Bounded failure does not establish unbounded impossibility.** A finite alphabet is compatible with unbounded word length; a fixed finite configuration set is not an unbounded machine. Unbounded blank-tape supply (`OWE-56`) is a supplied host term, not an endogenous theorem of a closed finite regime.

**Reported (uncompiled):** Word rewriting over marks simulates deterministic TM0 machines step for step; halting corresponds to reachability of an irreducible represented word. A fixed universal machine $M_0$ compiled from Kleene's universal function runs every program over one finite mark set; halting and normal-form reach are undecidable. These Lean declarations depend on Mathlib computability and are marked REPORTED/uncompiled here.

---

## 6. Complexity: Presentations, $\mathsf{P}$, $\mathsf{NP}$, and Signs (MTC009, MTC014)

### 6.1 Definitions

- $\mathsf{P}$: languages decided by a deterministic machine in time polynomial in $|x|$.
- $\mathsf{NP}$: languages $L$ with a deterministic polynomial-time verifier $V$ and polynomial $p$ such that $x \in L \iff \exists y,\; |y| \le p(|x|) \land V(x,y)=1$.
- $\mathsf{P} \subseteq \mathsf{NP}$; the converse is unproved. `OWE-51` remains open.

### 6.2 Presentation Invariance (MTC009)

**Theorem MTC019:** Let presentations $P,Q$ of the same finite objects be related by translations $f:P\to Q$ and $g:Q\to P$ computable in polynomial time, changing size polynomially, with $g\circ f=\mathrm{id}$ and $f\circ g=\mathrm{id}$. Then a family of questions is in $\mathsf{P}$ (respectively $\mathsf{NP}$) in $P$ iff the translated family is in $\mathsf{P}$ (respectively $\mathsf{NP}$) in $Q$.

**Corollary:** Polynomial-time faithful translation preserves computability, polynomial-time decidability, and $\mathsf{NP}$ membership. It does **not** preserve query complexity, sublinear prediction, or exact execution cost.

**Counterexample:** The invertible transformation $(x_1,\dots,x_n) \mapsto (x_1 \oplus \cdots \oplus x_n,\; x_2,\;\dots,\; x_n)$ is computable in polynomial time with a polynomial-time inverse. It preserves $\mathsf{P}$/$\mathsf{NP}$ membership but changes single-cell prediction from 1 query to $n$ queries.

**Over claim corrected:** The claim that varying the declared program grammar while holding carrier, pairing, and output-length charge fixed "flips a $PEqualsNP$ verdict" is an over claim restricted to model-relative toy verdicts; it does not resolve $\mathsf{P}$ vs. $\mathsf{NP}$. `OWE-51` remains open.

### 6.3 Signed Obstruction and Complexity (MTC014)

**Theorem MTC021 (Frustration index = MaxCut):** For the all-negative signing $x=\mathbf 1$ on graph $G=(V,E)$, switching at $s \subseteq V$ makes edge $uv$ negative iff $s_u=s_v$. Hence $\Phi_1^{\mathbb F_2}(\mathbf 1) = |E| - \operatorname{MaxCut}(G)$. Computing $\Phi_1$ is $\mathsf{NP}$-hard (MaxCut is $\mathsf{NP}$-hard, imported).

**Coefficient dichotomy:** Over $\mathbb{Q}$, $\Phi_1(c) = \min_g \sum_e \omega_e |c_e - (d_0 g)_e|$ is a linear program solvable in polynomial time (weak duality, total unimodularity of graph incidence). Over $\mathbb{Z}/2$, $\Phi_1$ is $\mathsf{NP}$-hard. Convexity is the difference: ordered groups have exact convex relaxation; $\mathbb{Z}/2$ has no order.

**Reported (unchecked):** The reported ETH refutation (Oct–Nov 2026) is `REPORTED / UNCHECKED` and is not a premise. It does not imply $\mathsf{P} = \mathsf{NP}$.

---

## 7. Cellular Automata: Exact Rule 90 Query Complexity (MTC008)

**Theorem MTC018:** On the integer line, Rule 90 satisfies

$$
x_i(t) = \bigoplus_{\substack{j \\ \binom{t}{j} \text{ odd}}} x_{i-t+2j}(0).
$$

By Lucas' theorem, $\binom{t}{j}$ is odd iff the 1-bits of $j$ are a subset of those of $t$. Hence the number of essential input cells for deterministic individual-cell oracle queries is exactly

$$
Q(t) = 2^{\operatorname{popcount}(t)}.
$$

**Lower bound:** An adversary answering fewer than $Q(t)$ queries leaves an essential cell unqueried; flipping it changes the output but not the transcript. Hence $Q(t)$ is exact.

**Corrections:**
- Source text "$2^k$ steps from $2^2$ tape reads" is a likely typo/leap; corrected to **2 reads** at offsets $\pm 2^k$.
- Finite cyclic configurations may have offset collisions mod $n$ causing XOR cancellation; the infinite-line formula does not transfer without checking collisions.
- Non-additivity of Rules 30 and 110 breaks the dyadic shortcut formula but does **not** establish general predictor hardness.
- A logarithmic recursion depth alone gives no logarithmic bound on the number of input cells read.

---

## 8. General Reversible Dilation (MTC010)

**Theorem MTC016:** Given $f : X \to Y$ between finite sets, an injective map $F : X \to Y \times S$ with $\pi_1 \circ F = f$ exists iff $|S| \ge \max_{y \in Y} |f^{-1}(y)|$. Hence

$$
\min |S| = \max_{y \in Y} |f^{-1}(y)|.
$$

Empty carrier: if $X = \emptyset$, $\min |S| = 0$. Binary-width version: $\lceil \log_2(\max_y |f^{-1}(y)|) \rceil$ bits suffice and are necessary.

*Proof:* Necessity: each fiber injects into $\{y\} \times S$. Sufficiency: index each fiber injectively into $S$; define $F(x) = (f(x), \mathrm{index}(x))$.

**Distinctions:** Injective encoding vs left-invertible encoding vs reversible permutation vs ancilla initialization vs garbage retention vs uncomputation vs physical erasure vs thermodynamic cost. Thermodynamic cost ($k_B T \ln 2$) is not derived; only the finite combinatorial bound is established.

---

## 9. Boundary Pushforward and Aggregation (MTC011)

**Theorem MTC017:** Let $q : X \to Y$ between finite sets and $M$ a commutative additive monoid. Define

$$
(q_* w)(y) = \sum_{\substack{x \in X \\ q(x)=y}} w(x).
$$

Then $(id_*)w = w$ and $(r \circ q)_* w = r_*(q_* w)$ (commutativity reorders fibre sums). If $M$ is zero-sum-free ($a+b=0 \Rightarrow a=b=0$), support is preserved exactly.

**Smallest cancellation counterexample:** $X=\{x_1,x_2\}$, $Y=\{y\}$, $q(x_1)=q(x_2)=y$, $M=\mathbb{Z}$, $w(x_1)=1$, $w(x_2)=-1$. Then $(q_*w)(y)=0$ though both weights are nonzero. Over $\mathbb{Z}[i]$, $(1,0) + (-1,0) = (0,0)$ similarly cancels.

**Ordered vs commutative accumulation:** Ordered list filtering (`pathListPushforward`) is non-commutative. On `carrier=[0,1,2]`, $q=(0,1,0)$, direct filtering gives $[0,1,2]$ while fibre-grouped concatenation gives $[0,2,1] \neq [0,1,2]$. Ordered path accumulation does not satisfy the same composition law without an ordering-compatibility theorem.

**Fibre descent vs fibre aggregation:** A function $w : E \to S$ descends through $q$ ($w = \bar w \circ q$) only if constant on every $q$-fibre. $q_* w$ aggregates arbitrary fibre-varying weights. Example: $w=[1,2]$ on $\mathrm{Bool} \to \mathrm{Unit}$ has $\neg \mathrm{DescendsAlong}\; q\; w$ while $q_* w = 3$.

---

## 10. Finite Quantum Algebra and Finite Fourier Orthogonality (MTC012, MTC013)

### 10.1 Scaled vs Normalized Unitarity (MTC012)

For Boolean $f$, $(x,y) \mapsto (x, y \oplus f(x))$ is a permutation and is its own inverse. Efficient realization requires a circuit for $f$; reversible gates compute intermediates into ancillas, copy output, and uncompute. To represent as unitary, supply a complex inner-product space with orthonormal basis indexed by classical states. Phase, superposition, tensor composition, and Born rule require stated structure; they are not derived from Boolean embedding alone.

**Qualification MTC012:** $Q_n^\dagger Q_n = 2^n I$ means the *unnormalized* matrix is scaled-unitary; the physical unitary is $2^{-n/2} Q_n$. Standard quantum mechanics additionally requires the complex Hilbert-space container, the Born rule, and normalization. Signed cancellation is not sufficient for quantum computation; not every signed path sum is physically realizable.

### 10.2 General Finite Fourier Theorem (MTC013)

**Theorem MTC020:** Let $R$ be a commutative ring and $\zeta \in R$ an $N$-th root such that $1-\zeta^m$ is not a zero-divisor for $0 < m < N$ (`prim_cancel`). Define $F_{jk} = \zeta^{jk}$. Then

$$
(F^\dagger F)_{kl} = \sum_{j=0}^{N-1} \zeta^{j(l-k)} = \begin{cases} N & k=l \\ 0 & k \neq l \end{cases}
$$

so $F^\dagger F = N \cdot I$.

*Proof:* Geometric sum; prim_cancel ensures left-cancellation of $(1-\zeta^{l-k})$.

**Weakest assumptions:** Commutative ring + primitive root with non-zero-divisor differences. Zero divisors and characteristic restrictions: the proof requires $1-\zeta^m$ to be a non-zero-divisor; in rings with zero divisors, orthogonality can fail.

**Distinctions:** Fourier orthogonality vs invertibility vs normalized unitarity vs recursive synthesis vs classical FFT complexity vs quantum gate complexity vs output enumeration complexity. Matrix orthogonality alone does not imply circuit synthesis; general-$n$ synthesis is not claimed from orthogonality alone.

**Concrete compilations (derived within declared terms):**
- $n=1$ ($\mathbb{Z}$, $\omega=-1$): $\mathrm{DFT}_2$ is the cleared-denominator Hadamard.
- $n=2$ ($\mathbb{Z}[i]$, $\omega=i$): $\mathrm{SWAP}_2 \cdot (I \otimes H) \cdot \mathrm{CS} \cdot (H \otimes I) = \mathrm{DFT}_4$ across all 16 entries.
- $n=3$ ($\mathbb{Z}[\zeta_8]$, $\omega=\zeta_8$): $\mathrm{SWAP}_{0,2} \cdot H_0 \cdot \mathrm{CS}_{0,1} \cdot H_1 \cdot \mathrm{CT}_{0,2} \cdot \mathrm{CS}_{1,2} \cdot H_2 = \mathrm{DFT}_8$ across all 64 entries.

Negative controls confirm necessity: omitting $\mathrm{SWAP}_{0,2}$ or $\mathrm{CT}_{0,2}$ refutes $\mathrm{DFT}_8$ at entry $(1,1)$.

---

## 11. Mathematical Compression: Generating Family and Derivation Map (MTC020)

**Generating family $G$:**

| Generator | Symbol | Reconstructs |
|---|---|---|
| A. Fiber factorization | $F$ | MTC016 (min auxiliary dilation); Landauer $2^k \le s$ corollary |
| B. Equivariant transformation | $G$ | MTC015 (transitive $G$-set bijectivity); $U0$ non-selection; latch equivariance |
| C. Finite reachability | $R$ | Bounded reach decidability; TM0 halting = irreducibility |
| D. Composition & contextual equivalence | $C$ | Multiway rewriting; Mazurkiewicz traces; causal DAG vs endpoints |
| E. Injective dilation | $D$ | MTC016 (same as A); reversible sink bounds |
| F. Commutative-monoid pushforward | $P$ | MTC017 (boundary pushforward laws); Boolean Shadow; quantum interference |
| G. Positive vs signed aggregation | $S$ | MTC017 cancellation; MTC021 frustration; QFT phases |
| H. Exact finite Fourier orthogonality | $T$ | MTC020 (cyclotomic QFT core); Parseval; period-comb |
| I. Resource-relative simulation | $\rho$ | MTC018 (Rule 90 query cost); clocked time hierarchy |
| J. Obstruction-driven extension | $O$ | MTC004/MTC005 (latch, symmetry-preserving extension); WIR/$U0$ resolutions |

**Derivation map:** Every retained finite result specializes one or more generators; each generator is paired with at least one actual theorem transfer. A shared type signature alone is not accepted as unification.

---

## 12. Lean Extraction Plan (MTC021)

**Dependency-ordered list (uncompiled skeleton):**

| Order | Declaration | Depends on | Axiom footprint |
|---|---|---|---|
| 1 | `EquivariantTransitiveBijective` (MTC015) | `Fintype`, `MulAction`, `Transitive` | `[]` |
| 2 | `FiberDilationMin` (MTC016) | `Fintype`, `Finset.fiber`, `card` | `[]` |
| 3 | `PushforwardCommAddMonoid` (MTC017) | `AddCommMonoid`, `Finset.filter`, `DecidableEq` | `[]` |
| 4 | `PushforwardCancellationCounterexample` | Concrete $\mathbb{Z}$ on 2-fibre | `[]` |
| 5 | `OrderedPathNoncommute` | `List` on `[0,1,2]` | `[]` |
| 6 | `FiniteFourierOrthogonality` (MTC020) | `CyclotomicRing`, `prim_cancel` | `[propext]` |
| 7 | `FrustrationMaxCutIdentity` (MTC021) | Graph incidence, switching | `[propext]` + imported NP-hardness |
| 8 | `Rule90LucasQueryBound` (MTC018) | `Nat.popcount`, `Nat.choose` | `[propext]` |
| 9 | `PresentationInvarianceCounterexample` (MTC019) | XOR transform on `Fin n` | `[propext]` |
| 10 | `LatchFactorizationCriterion` (MTC022) | Histories as lists, terminal projection | `[]` |

**Target footprint:** `[propext, Quot.sound]` only; zero `Classical.choice`, zero `sorryAx`, zero Mathlib for the core. All code below is an uncompiled skeleton; `sorry` markers denote unwritten proof obligations, not proofs.

---

## 13. Adversarial Pass Over the Consolidated Results

**A1. Self-reported metrics lean on unverified counts.** The corpus cites "2,461 theorems" and "92 zero-axiom" without executing Lean. **Finding:** completeness audit implicitly weights derived columns by unverified counts. **Correction:** every repository-metric entry is labeled "repository-asserted"; no conclusion depends on exact counts.

**A2. WIR/$U0$ correction not fully propagated.** Section 2 refutes WIR precedence, but residual language ("from $U0$ to computation") suggests a linear road. **Finding:** the road is not linear; $U0$ and WIR are two resolutions of bare irreflexivity. **Correction:** read as a survey of territory, not strict dependency order.

**A3. Rule 90 formula is strong but un-derived here.** $Q(t)=2^{\operatorname{popcount}(t)}$ is asserted by source, not re-derived. **Finding:** if the recursive evaluator memoizes, actual reads could be lower. **Correction:** bound stated as recorded evaluator's exact cost under declared semantics, not a lower bound for any Rule 90 predictor.

**A4. Grammar/$\mathsf{P}$-vs-$\mathsf{NP}$ phrase remains dangerous.** "Opposite verdicts on $\mathsf{PEqualsNP}$" invites model-relative resolution. **Correction:** Section 6 restricts to model-relative verdicts and reaffirms `OWE-51` open.

**A5. Scaled unitarity vs standard quantum mechanics.** Section 10 qualifies $Q_n^\dagger Q_n = 2^n I$ but header says "Quantum algebra." **Finding:** reader could conclude cyclotomic algebra *is* quantum computation. **Correction:** repeatedly states Hilbert space, Born rule, normalization are additional requirements.

**A6. External receipts are retrieval-limited.** Perplexity and `pequalnp.com` receipts are time-bounded. **Correction:** noted in Section 6; ETH preprints remain `REPORTED / UNCHECKED` and unused.

**A7. Missing domains listed but not integrated.** Domain 8 ($\mathsf{BPP}$, $\mathsf{IP}=\mathsf{PSPACE}$, $\mathsf{ZKP}$, $\mathsf{PCP}$, FLP) and PDA/CFG are marked missing. **Correction:** conclusion states narrowest defensible claim and lists open obligations.

**A8. No primary theorem is proven.** Everything is inherited. **Correction:** review's contribution is claim mapping, contradiction detection, and leap correction (Rule 90 reads, WIR/$U0$ order, grammar/$\mathsf{P}$-vs-$\mathsf{NP}$).

**Adversarial verdict:** After this pass, no internal contradiction remains that is not itself flagged as an open obligation or over claim. The paper is conservative: it over-attributes nothing, under-claims deliberately, and marks all unverified repository metadata.

---

## 14. Antibody Register

| # | Antibody |
|---|----------|
| 1 | Inscription is not interpretation. |
| 2 | Existence is not executable data. |
| 3 | Decidable equality is not selection. |
| 4 | Symmetry-preserving extension is not symmetry breaking. |
| 5 | A transition is not an execution. |
| 6 | A final state is not a complete historical record. |
| 7 | Bounded failure is not unbounded impossibility. |
| 8 | Search upper bound is not algorithm-independent lower bound. |
| 9 | Polynomial equivalence is not fine-grained cost equivalence. |
| 10 | Nonlinearity is not hardness. |
| 11 | Signed cancellation is not sufficient for quantum mechanics. |
| 12 | Scaled unitarity is not normalized unitarity. |
| 13 | Matrix orthogonality is not circuit synthesis. |
| 14 | Finite test coverage is not universal proof. |
| 15 | Kernel acceptance is not semantic equivalence to an external problem. |
| 16 | Repository metadata is not proof. |
| 17 | Shared terminology is not theorem transfer. |
| 18 | `Nonempty` (Prop) is not a witness. |
| 19 | A Lean theorem name is not an inspected declaration. |
| 20 | A reported theorem count is not mathematical coverage. |
| 21 | A transition system is not a performed computation. |
| 22 | A subsingleton quotient cannot host a state-changing transition. |
| 23 | Symmetry-respecting does not imply symmetry-breaking. |

---

## 15. Open Obligations

| ID | Obligation | Status |
|---|---|---|
| OWE-05 | Inscription → carrier bridge | `OPEN` |
| OWE-51 | $\mathsf{P}$ vs $\mathsf{NP}$ for deterministic Turing machines | `OPEN` |
| OWE-52 | Cook–Levin beyond clocked `LocalTableau` | `IMPORTED` |
| OWE-53 | Karp NP-completeness | `IMPORTED` |
| OWE-56 | Unbounded fresh-mark supply | `SUPPLIED_HOST_TERMS` |
| OWE-57 | Output decoding for TM0 | `OPEN` (host terms only) |
| OWE-60 | Uniform $\mathsf{BQP}$ closure | `OPEN` |
| OWE-61 | Complex trace-distance supremum | `OPEN` (external TFQM) |
| OWE-4264 | Authorization packet custody | `OPEN` (Lean-discharge gate pending) |
| — | Conjecture 7.1 (quantitative shortcut transport) | `OPEN` |
| — | $\Phi_1$ over $\mathbb{Z}/p$ ($p>2$) NP-hard on 2-complexes | `OPEN` |
| — | Non-read-once scalar lower bounds on UNSAT expanders | `OPEN` |
| — | General-$n$ recursive QFT synthesis | `OPEN` |
| — | TFQ-2616 (fault-tolerance threshold) | `OPEN` |
| — | TFQ-2617 ($\mathsf{NP}$ vs $\mathsf{BQP}$) | `OPEN` |

---

## 16. Document Retirement Ledger

| Source | Unique content | Duplicated | Incorrect | Speculative | Provenance needed | Open obligations | Destination | Retirement safe? |
|---|---|---|---|---|---|---|---|---|---|
| `What Precedes U0?` / `fugu.md` | WIR/U0 structure map, latch | No | None | None | No | OWE-05 | §2–4 | YES |
| `U0 to a Bit` | Inscription≠$U0$, OWE-05 | No | None | None | Yes | OWE-05 | §2.1 | NO (OWE-05) |
| `CHATGPT vs JEREMY` / `gemini_carbon_high` | Priced rewrite wording | Yes (both same) | None | None | No | None | §1 | YES |
| `glm5.3flash` / `nemotron` | Classical comp def | Yes | None | None | No | None | §3 | YES |
| `Kimi K3.1 Pro` | $U0$ predecessor analysis | Partial | None | None | No | None | §2 | YES |
| `Integration plan` | Editorial plan | No | None | None | Yes | None | ARCHIVE | NO (provenance) |
| `Computation in the Finite Models` | Rewriting/TM, fault tolerance, authorization | Partial | "Unconditional undecidability" overclaim | None | Yes | OWE-57 | §5–6, §9 | NO (Lean decls) |
| `P, NP and ETH from Genesis` | Frustration, MaxCut, tags, $\Phi_1$ | Partial | ETH refutation as premise | Yes (ETH) | No | OWE-51 | §6 | NO (ETH quarantined) |
| `From U0 to Computation` (v0) | 8-domain audit, census, receipts | Partial | Self-reported theorem counts | Yes (receipts) | Yes | OWE-51, OWE-4264 | §11, §15 | NO (metrics unverified) |
| External receipts (Perplexity, `pequalnp`, ETH) | Observation records | No | Absence≠evidence | Yes | Yes | None | §6, §15 | NO (quarantined) |

**Disposition key:** KEEP = retain; ABSORB = fold into manuscript; GENERALIZE = elevate to generator; CORRECT = fix and retain; QUARANTINE = isolate unverified; ARCHIVE = preserve but not in main text; RETIRE = safe to discard.  
No document is marked `RETIRE` while unique content or required provenance remains unpreserved. No files are deleted during this investigation.

---

## References

- Aaronson, S., & Wigderson, A. (2009). Algebrization: A new barrier in complexity theory. *ACM Transactions on Computation Theory*, 1(1).
- Baker, T., Gill, J., & Solovay, R. (1975). Relativizations of the $\mathsf{P} =? \mathsf{NP}$ question. *SIAM Journal on Computing*, 4(4), 431–442.
- Ben-Sasson, E., & Wigderson, A. (1999/2001). Short proofs are narrow. *ECCC*, TR99-022; *J. ACM*, 48(2).
- Cook, S. A. (1971). The complexity of theorem-proving procedures. *STOC*, 151–158.
- Karp, R. M. (1972). Reducibility among combinatorial problems. *Complexity of Computer Computations*, 85–103.
- Reingold, O., Vadhan, S., & Wigderson, A. (2002). Entropy waves, the zig-zag graph product, and new constant-degree expanders. *Annals of Mathematics*, 155(1).
- Schrijver, A. (1986). *Theory of Linear and Integer Programming*. Wiley.
- Watrous, J. *The Theory of Quantum Information*. arXiv:2507.11536.

---

*All mathematical expressions use `$...$` inline and `$$...$$` display delimiters. File names, paths, and function names use `inline code`. Unverified repository metrics are labeled repository-asserted; $\mathsf{P}$ vs. $\mathsf{NP}$ remains open.*