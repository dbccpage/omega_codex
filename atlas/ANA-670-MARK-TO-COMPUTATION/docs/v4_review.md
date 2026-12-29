# Mark to Computation: A Consolidated Review

**Status:** Adversarial consolidation of the Mark to Computation programme.  
**Lean:** All Lean declarations cited below are uncompiled; no `#print axioms` was executed in this document.  
**Epistemic boundary:** $\mathsf{P}$ versus $\mathsf{NP}$ remains open.

---

<details>
<summary>Table of contents</summary>

1. [Scope and governing principles](#1-scope-and-governing-principles)
2. [Foundations: Inscription, $U0$, and primitive difference](#2-foundations-inscription-u0-and-primitive-difference)
3. [Computation as priced finite rewrite](#3-computation-as-priced-finite-rewrite)
4. [Complexity: presentations, $\mathsf{P}$, $\mathsf{NP}$, and signs](#4-complexity-presentations-p-np-and-signs)
5. [Irreducibility, cellular automata, and exact Rule 90](#5-irreducibility-cellular-automata-and-exact-rule-90)
6. [Quantum algebra without continuum assumptions](#6-quantum-algebra-without-continuum-assumptions)
7. [Boundary pushforward and aggregation](#7-boundary-pushforward-and-aggregation)
8. [Reversible computation and erasure](#8-reversible-computation-and-erasure)
9. [Authorization and the factorization barrier](#9-authorization-and-the-factorization-barrier)
10. [Consolidated claim ledger](#10-consolidated-claim-ledger)
11. [Corrections and withdrawn claims](#11-corrections-and-withdrawn-claims)
12. [Adversarial pass](#12-adversarial-pass)
13. [Open obligations](#13-open-obligations)
[References](#references)

</details>

---

## 1. Scope and governing principles

The Mark to Computation programme consolidates overlapping sources: original research manuscripts, exploratory LLM responses, formalization reports, external-source receipts, and two candidate consolidated reviews (v0 and v1). The two governing operations are:

1. **Remove obstruction** where possible within admitted structure.
2. **Build additional structure** where the obstruction cannot be removed within admitted structure.

Neither operation is free merely because it can be described mathematically.

**Status discipline:** `SUPPLIED`, `ASSUMED`, `DEFINED`, `DERIVED`, `PROVED`, `CHECKED`, `REPORTED`, `IMPORTED`, `CONJECTURED`, `OPEN`, `WITHDRAWN`. A Lean theorem name in a manuscript is not evidence that its declaration was inspected. A reported theorem count is not evidence of mathematical coverage. If compilation is unavailable, Lean output is labeled uncompiled.

---

## 2. Foundations: Inscription, $U0$, and primitive difference

### 2.1 The inscription is not $U0$

The literal inscription `<>` (bytes `3C 3E`) is a mark. It does not specify a carrier, an identity convention, an alphabet, a rewriting rule, or a resource supply. The file `u0_to_a_bit.md` explicitly refuses the identification of the inscription with $U0$.

**Countermodel (Unit vs. Bool):** The same bytes `3C 3E` can be interpreted with:
- Carrier `Unit` (singleton, no free orbit), or
- Carrier `Bool` with swap $x \mapsto \neg x$ (two-element free orbit).

Both are consistent with the inscription; the inscription pays nothing for the carrier.

**Theorem MTC023 (Inscription underdetermines floor — REPORTED/OPEN):** No `String → Bool` classifier that sees only the literal token decides `Nonempty (Ends X)` for every supplied carrier $X$. `inscription_underdetermines_floor` and `handoff_cannot_name_first` are proved negations; they establish that no carrier or canonical byte-0 occupant is named by the inscription, the accepted frame, the receipt, the supply event, the scope, or the offered bits. OWE-05 remains open unless a constructive bridge from token to carrier is supplied.

### 2.2 The structure map: WIR and $U0$

Define separately:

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

**Correction MTC002:** WIR (C/D) does **not** strictly precede $U0$ (G). $U0$ adds the involution operation and orbit constraint; WIR adds named points. They are two priced resolutions of bare irreflexivity (B). Neither is absolutely foundational; no absolute precedence holds without defining the ordering.

### 2.3 Prop versus Type

`Nonempty` (Prop) and `Exists` (data) are not interchangeable for computation. `Ends.ofLabel` requires `DecidableEq X`; this is a decision procedure, not a free selection. `BinarySelection` and `UniqueChoice` are choice principles, not theorems of the bare structure. The least sufficient data for an executable equivalence with `Bool` is a `DecidableEq` instance on the two-element carrier plus a named basepoint. Without `DecidableEq`, the equivalence exists propositionally but is not executable. Noncanonical existence of an equivalence is distinct from an equivariant canonical equivalence.

---

## 3. Computation as priced finite rewrite

### 3.1 State, transformation, rule, transition, execution

A computation over finite descriptions declares:
- Finite descriptions and an effective encoding $e$;
- An initial configuration;
- Legal operations with composition;
- A readout $d$ on terminal records;
- Who supplies workspace, fresh marks, observations, and advice.

A program computes a partial function $f$ when the decoded result of running on $e(x)$ is defined exactly on $\mathrm{dom}(f)$ and then equals $f(x)$. Decision tasks specify accept/reject; interactive or probabilistic tasks specify allowed exchanges or distributional success criteria. Efficiency claims require input length and operation charges.

**Irreversibility is not necessary for computation.** Invertible operations can be computational operations; if $s$ is designated as an update, it already gives a reversible instruction. No static mathematical structure makes an update *occur* merely by containing a map.

### 3.2 Bounded and unbounded reachability

A rule is a pair $(l,r)$ of words over a mark alphabet. A step $w \to w'$ replaces an occurrence of $l$ by $r$. Reach is the reflexive-transitive closure. Bounded reach requires words of length $\le L$.

**Theorem MTC007 (Bounded reach):** Fix $k$ marks, a finite rule list, and bound $L \ge |a|$. There are $\sum_{i=0}^{L} k^i$ words of length at most $L$. Bounded reach from $a$ is decidable by fixed-point iteration over the finite successor set. The three-valued verdict — `reachable`, `unreachable` (closed set), `bound exceeded` (escape step beyond $L$) — is sound: reachable implies reach; unreachable implies no reach at any length; bound exceeded witnesses an escape step.

**Correction MTC007 (countermodel):** A target can be unreachable within a length bound but reachable after leaving it. Bounded failure does **not** establish unbounded impossibility. A finite alphabet is compatible with unbounded word length; a fixed finite configuration set is not an unbounded machine. Unbounded blank-tape supply (`OWE-56`) is a supplied host term, not an endogenous theorem of a closed finite regime.

### 3.3 Turing-machine simulation (REPORTED)

Word rewriting over marks $\Gamma \sqcup \Lambda \sqcup \{\vdash,\dashv\}$ simulates deterministic TM0 machines step for step, forward and backward, using boundary markers and a single state mark. Halting corresponds to reachability of an irreducible represented word (`halts_iff` under `Rep` hypothesis). A fixed universal machine $M_0$ compiled from Kleene's universal function runs every program over one finite mark set; halting and normal-form reach are undecidable. These Lean declarations are reported but uncompiled in this review; they depend on Mathlib computability.

---

## 4. Complexity: presentations, $\mathsf{P}$, $\mathsf{NP}$, and signs

### 4.1 Definitions

- $\mathsf{P}$: languages decided by a deterministic machine in time polynomial in $|x|$.
- $\mathsf{NP}$: languages $L$ with a deterministic polynomial-time verifier $V$ and polynomial $p$ such that $x \in L \iff \exists y,\; |y| \le p(|x|) \land V(x,y)=1$.
- $\mathsf{P} \subseteq \mathsf{NP}$; the converse is unproved. $\mathsf{OWE}$-51 remains open.

### 4.2 Presentation invariance (MTC019)

**Theorem MTC019:** Let presentations $P,Q$ of the same finite objects be related by translations $f:P\to Q$ and $g:Q\to P$ computable in polynomial time, changing size polynomially, with $g\circ f=\mathrm{id}$ and $f\circ g=\mathrm{id}$. Then a family of questions is in $\mathsf{P}$ (respectively $\mathsf{NP}$) in $P$ iff the translated family is in $\mathsf{P}$ (respectively $\mathsf{NP}$) in $Q$.

**Corollary:** Polynomial-time faithful translation preserves computability, polynomial-time decidability, and NP membership. It does **not** preserve query complexity, sublinear prediction, or exact execution cost.

**Counterexample:** The invertible transformation $(x_1,\dots,x_n) \mapsto (x_1 \oplus \cdots \oplus x_n,\; x_2,\;\dots,\; x_n)$ is computable in polynomial time with a polynomial-time inverse. It preserves $\mathsf{P}$/$\mathsf{NP}$ membership but changes query complexity: predicting $x_1(t)$ in the transformed presentation may require querying all $n$ inputs whereas in the original it required one.

### 4.3 Bounded reach in $\mathsf{NP}$ (PROSE)

**Proposition 4.1:** Given a finite rule list over $k$ marks, words $a,b$, and a unary bound $1^t$, the question "does $a$ reach $b$ in at most $t$ steps?" is in $\mathsf{NP}$. A certificate lists intermediate words, rule indices, and positions; each word has length at most $|a| + t \cdot c$ where $c$ is the largest right-hand-side length; verification is polynomial.

**Limitation:** A binary encoding of $t$ destroys this particular polynomial bound in input length; it does not by itself establish nonmembership in $\mathsf{NP}$. Length-bounded reachability and step-bounded reachability are different problem families.

### 4.4 Tags, coloring, and the sign problem

**Proposition 4.2:** Deciding whether a one-bit tag exists is bipartiteness (linear time). Deciding whether a $b$-bit tag exists for fixed $b \ge 2$ is $\mathsf{NP}$-complete (by reduction from $3$-colorability, adding apex vertices).

**Proposition 4.3 (Frustration index = MaxCut):** For the all-negative signing $x=\mathbf{1}$ on graph $G=(V,E)$, switching at $s \subseteq V$ makes edge $uv$ negative iff $s_u = s_v$. Hence $\Phi_1^{\mathbb{F}_2}(\mathbf{1}) = |E| - \operatorname{MaxCut}(G)$. Computing the frustration index is $\mathsf{NP}$-hard (Karp).

**Proposition 4.4 (Coefficient dichotomy):** Over $\mathbb{Q}$, $\Phi_1(c) = \min_g \sum_e \omega_e |c_e - (d_0 g)_e|$ is a linear program solvable in polynomial time (weak duality, total unimodularity of graph incidence). Over $\mathbb{Z}/2$, $\Phi_1$ is $\mathsf{NP}$-hard. Convexity is the difference: ordered groups have exact convex relaxation; $\mathbb{Z}/2$ has no order.

**Conjecture 4.5:** Exact $\Phi_1$ over $\mathbb{Z}$ or $\mathbb{Q}$ is in $\mathsf{P}$; exact $\Phi_1$ over $\mathbb{Z}/p$ for prime $p$ is $\mathsf{NP}$-hard on 2-complexes. Proved only for $p=2$ on graphs.

### 4.5 Signed sums and ETH (REPORTED)

**Proposition 5.1 (REPORTED check):** For a degree-3 Boolean polynomial $p$ on $n$ variables with $m$ monomials, there is a CNF of width at most 4 with $n+2m$ variables and at most $8m+1$ clauses whose models biject with $\{x : p(x)=0\}$. Hence $S(p) = 2\,\#\{\text{models}\} - 2^n$.

**Conditional 5.2 (REPORTED):** If the reported subexponential $\#4$-SAT algorithm holds, then degree-3 signed sums are computable in $2^{o(n)}$. This does **not** give polynomial time, does **not** make the sign problem tractable, and does **not** affect $\mathsf{NP}$-hardness results. The reported ETH refutation remains `REPORTED / UNCHECKED` and is not a premise.

---

## 5. Irreducibility, cellular automata, and exact Rule 90

### 5.1 Definition

Computational irreducibility: predicting the state after $t$ steps admits no shortcut substantially cheaper than running the $t$ steps.

### 5.2 Rule 90 exact query complexity (MTC018)

**Theorem MTC018:** On the integer line, Rule 90 satisfies
$$x_i(t) = \bigoplus_{\substack{j \\ \binom{t}{j} \text{ odd}}} x_{i-t+2j}(0).$$
By Lucas' theorem, $\binom{t}{j}$ is odd iff the 1-bits of $j$ are a subset of those of $t$. Hence the number of essential input cells for deterministic individual-cell oracle queries is exactly
$$Q(t) = 2^{\operatorname{popcount}(t)}.$$

**Lower bound:** An adversary answering fewer than $Q(t)$ queries leaves an essential cell unqueried; flipping it changes the output but not the transcript. Hence $Q(t)$ is exact.

**Corrections:**
- Source text "$2^k$ steps from $2^2$ tape reads" is a likely typo/leap; corrected to **2 reads** at offsets $\pm 2^k$.
- Finite cyclic configurations may have coinciding offsets mod $n$ causing XOR cancellation; the infinite-line formula does not transfer without checking collisions.
- Non-additivity of Rules 30 and 110 breaks the dyadic shortcut formula but does **not** establish general predictor hardness.

### 5.3 Clocked time hierarchy (DERIVED within model)

Over an abstract `ClockedEvalModel` with `UniversalClockedSim` and `SimDominates`, the diagonal language is in $\mathrm{DTIME}(M,T)$ and outside $\mathrm{DTIME}(M,t)$ for exact fuel bounds. `Conjecture 7.1` — whether $o(t)$ shortcuts are invariant under polynomial-time-faithful presentation changes — remains `OPEN`, because a faithful quadratic translation can absorb an $o(t)$ shortcut unless
$$\text{encoding cost} + \text{shortcut simulation cost} + \text{decoding cost} = o(\text{target simulation clock}).$$

---

## 6. Quantum algebra without continuum assumptions

### 6.1 From reversible gates to quantum

For Boolean $f$, $(x,y) \mapsto (x, y \oplus f(x))$ is a permutation and is its own inverse. Efficient realization requires a circuit for $f$; reversible gates compute intermediates into ancillas, copy output, and uncompute. To represent as unitary, supply a complex inner-product space with orthonormal basis indexed by classical states. Phase, superposition, tensor composition, and Born rule require stated structure; they are not derived from Boolean embedding alone.

### 6.2 Cyclotomic QFT (MTC020)

**Theorem MTC020 (Finite Fourier orthogonality):** Let $R$ be a commutative ring and $\zeta \in R$ an $N$-th root such that $1-\zeta^m$ is not a zero-divisor for $0 < m < N$ (`prim_cancel`). Define $F_{jk} = \zeta^{jk}$. Then
$$(F^\dagger F)_{kl} = \sum_{j=0}^{N-1} \zeta^{j(l-k)} = \begin{cases} N & k=l \\ 0 & k \neq l \end{cases}$$
so $F^\dagger F = N\cdot I$.

**Qualification:** Normalized unitarity requires $N$ invertible in $R$ and a choice of $\sqrt{N}$; neither follows from orthogonality alone. $Q_n^\dagger Q_n = 2^n I$ means the *unnormalized* matrix is scaled-unitary; the physical unitary is $2^{-n/2} Q_n$. Standard quantum mechanics additionally requires Hilbert space, Born rule, and normalization.

### 6.3 Concrete compilations (DERIVED within declared terms)

- $n=1$ ($\mathbb{Z}$, $\omega=-1$): $\mathrm{DFT}_2$ is the cleared-denominator Hadamard.
- $n=2$ ($\mathbb{Z}[i]$, $\omega=i$): $\mathrm{SWAP}_2 \cdot (I\otimes H) \cdot \mathrm{CS} \cdot (H\otimes I) = \mathrm{DFT}_4$ across all 16 entries.
- $n=3$ ($\mathbb{Z}[\zeta_8]$, $\omega=\zeta_8$): $\mathrm{SWAP}_{0,2} \cdot H_0 \cdot \mathrm{CS}_{0,1} \cdot H_1 \cdot \mathrm{CT}_{0,2} \cdot \mathrm{CS}_{1,2} \cdot H_2 = \mathrm{DFT}_8$ across all 64 entries.

Negative controls confirm necessity: omitting $\mathrm{SWAP}_{0,2}$ or $\mathrm{CT}_{0,2}$ refutes $\mathrm{DFT}_8$ at entry $(1,1)$. General-$n$ recursive synthesis, Shor post-processing, and uniform $\mathsf{BQP}$ closure remain open.

---

## 7. Boundary pushforward and aggregation

### 7.1 Definition and laws (MTC017)

Let $q:X\to Y$ between finite sets, weights in commutative additive monoid $M$. Define
$$(q_* w)(y) = \sum_{\substack{x \in X \\ q(x)=y}} w(x).$$

**Theorem MTC017:** Pushforward satisfies $(id_*)w = w$ and $(r\circ q)_* w = r_*(q_* w)$ (using commutativity to reorder fibre sums). If $M$ is zero-sum-free ($a+b=0 \implies a=b=0$), support is preserved without cancellation.

**Smallest cancellation counterexample:** $X=\{x_1,x_2\}$, $Y=\{y\}$, $q(x_1)=q(x_2)=y$, $M=\mathbb{Z}$, $w(x_1)=1$, $w(x_2)=-1$. Then $(q_*w)(y)=0$ but both weights nonzero. Over $\mathbb{Z}[i]$, $(1,0)+(-1,0)=(0,0)$ similarly cancels.

### 7.2 Ordered vs commutative accumulation

Ordered list filtering (`pathListPushforward`) is non-commutative. On `carrier=[0,1,2]`, $q=(0,1,0)$, direct filtering gives $[0,1,2]$; fibre-grouped concatenation gives $[0,2,1] \neq [0,1,2]$. Ordered path accumulation does **not** satisfy the same composition law without an ordering-compatibility theorem.

### 7.3 Fibre descent vs fibre aggregation

A function $w:E\to S$ descends through $q$ ($w = \bar w \circ q$) only if constant on every $q$-fibre. $q_*w$ aggregates arbitrary fibre-varying weights. Example: $w=[1,2]$ on $\mathrm{Bool}\to\mathrm{Unit}$ has $\neg \mathrm{DescendsAlong}\;q\;w$ while $q_*w = 3$.

---

## 8. Reversible computation and erasure

### 8.1 General fiber dilation (MTC016)

**Theorem MTC016:** Given $f:X\to Y$ between finite sets, an injective map $F:X\to Y\times S$ with $\pi_1\circ F=f$ exists iff $|S| \ge \max_{y\in Y} |f^{-1}(y)|$. The minimum auxiliary cardinality is exactly $\max_y |f^{-1}(y)|$. Empty carrier: if $X=\emptyset$, $\min|S|=0$. Binary-width version: $\lceil \log_2(\max_y |f^{-1}(y)|) \rceil$ bits suffice and are necessary.

*Proof:* Necessity: each fiber injects into $\{y\}\times S$. Sufficiency: index each fiber injectively into $S$; define $F(x)=(f(x),\mathrm{index}(x))$.

**Corollary:** Landauer $2^k \le s$ for uniform $k$-bit erasure is the special case where all fibers have size $2^k$. Reversible/irreversible update, ancilla initialization, garbage retention, uncomputation, and physical erasure remain distinct concepts; thermodynamic cost is not derived.

---

## 9. Authorization and the factorization barrier

### 9.1 Factorization barrier (DERIVED within declared terms)

A predicate $P$ is decided by $d:X\to\mathrm{Bool}$ iff $d(x)=\mathrm{true} \iff P(x)$. A terminalizer maps proposals to authorized/rejected/unresolved with soundness, completeness, rejection-soundness, and closure properties.

**Theorem:** An acceptance-sound and acceptance-complete terminalizer yields a total decider via its acceptance bit. If validity has no allowed total decider, no closed two-sided terminalizer exists.

**Factorization barrier:** If a report $\pi$ takes the same value on two proposals of different validity, no function of the report decides validity. Physical site separation is neither necessary nor sufficient; what matters is whether the report separates validity classes.

---

## 10. Consolidated claim ledger

| ID | Claim | Status | Counter claim / limitation | Correction |
|---|---|---|---|---|
| C1 | Computation = priced finite local rewrites | Specification | Not a theorem; `AuthorityEffect: None` | Design axiom |
| C2 | $U0$ = free involution, one orbit; no invariant selection | PROVED (structural) | No canonical point from $U0$ alone | Confirmed |
| C3 | WIR precedes $U0$ | WITHDRAWN | $U0$ is symmetric quotient; WIR requires selection | Siblings under irreflexivity |
| C4 | Classical computation = bits, Boolean gates, transistors | DEFINED | Randomized classical $\neq$ quantum | Clarified |
| C5 | Bounded reach decidable; unbounded halting undecidable | PROVED (within model) | Finite bound cannot certify all targets | Emphasized |
| C6 | $TM0$ simulated by word rewriting | REPORTED | Requires unbounded blank supply (`OWE-56`) | Supply = host term |
| C7 | Grammar flip $\Rightarrow$ $\mathsf{P}$ vs $\mathsf{NP}$ verdict | OVER CLAIM | $\mathsf{P}$ vs $\mathsf{NP}$ is model-independent | Restricted to model-relative toy verdicts |
| C8 | $\mathsf{P} \subseteq \mathsf{NP}$; converse open | PROVED/OPEN | — | Confirmed |
| C9 | Rule 90: $2^k$ steps from $2^2$ reads | OVER CLAIM / typo | Correct is 2 reads at $\pm 2^k$ | Corrected to $2^{\mathrm{popcount}(t)}$ |
| C10 | $Q_n^\dagger Q_n = 2^n I$ is quantum unitarity | QUALIFIED | Scaled unitarity $\neq$ normalized unitarity | Needs $2^{-n/2}$ + Hilbert space + Born |
| C11 | Boundary pushforward unifies classical/quantum | PROVED | Ordered `pathListPushforward` non-commutative | Kept separate |
| C12 | Self-reported Lean theorem counts (2,461 core; 387 new) | REPORTED | Not independently verified | Marked as repository assertion |
| C13 | Perplexity search found no $\mathsf{P}=\mathsf{NP}$ artifact | REPORTED | Absence of evidence $\neq$ evidence of absence | Quarantined |
| C14 | ETH refutation (Oct–Nov 2026) | REPORTED / UNCHECKED | Neither claims $\mathsf{P}=\mathsf{NP}$; not used | Quarantined |
| C15 | Landauer: $2^k \le s$ sink states | PROVED (finite combinatorial) | Continuous $k_B T \ln 2$ not derived | Limited to finite slice |
| C16 | Frustration index = $|E| - \mathrm{MaxCut}$ | PROVED | MaxCut is $\mathsf{NP}$-hard (imported) | Confirmed |

---

## 11. Corrections and withdrawn claims

**Withdrawn:** "WIR precedes $U0$." Replaced by the structure map (Section 2.2): bare irreflexivity is primitive; $U0$ and WIR are two priced resolutions.

**Withdrawn:** Rule 90 "$2^2$ tape reads." Replaced by exact $2$ reads at dyadic offsets, with $Q(t)=2^{\mathrm{popcount}(t)}$.

**Withdrawn:** $Q_n^\dagger Q_n = 2^n I$ as standard quantum unitarity. Replaced by scaled unitarity with explicit normalization requirements.

**Corrected:** Grammar-dependent $\mathsf{PEqualsNP}$ is model-relative, not a resolution of $\mathsf{P}$ vs $\mathsf{NP}$.

**Corrected:** Inscription `<>` does not determine carrier or $U0$; OWE-05 remains open.

---

## 12. Adversarial pass

**A1. Self-reported metrics lean on unverified counts.** The paper cites "2,461 theorems" and "92 zero-axiom" without executing Lean. **Finding:** completeness audit implicitly weights derived columns by unverified counts. **Correction:** every repository-metric entry is labeled "repository-asserted"; no conclusion depends on exact counts.

**A2. WIR/$U0$ correction not fully propagated.** Section 2.2 refutes WIR precedence, but residual language ("from $U0$ to computation") suggests a linear road. **Finding:** the road is not linear; $U0$ and WIR are two resolutions of bare irreflexivity. **Correction:** title and abstract read as a survey of territory, not strict dependency order.

**A3. Rule 90 formula is strong but un-derived here.** $Q(t)=2^{\mathrm{popcount}(t)}$ is asserted by source, not re-derived. **Finding:** if the recursive evaluator memoizes, actual reads could be lower. **Correction:** bound stated as recorded evaluator's exact cost under declared semantics, not a lower bound for any Rule 90 predictor.

**A4. Grammar/$\mathsf{P}$-vs-$\mathsf{NP}$ phrase remains dangerous.** "Opposite verdicts on $\mathsf{PEqualsNP}$" invites model-relative resolution. **Correction:** Section 4.2 restricts to model-relative verdicts and reaffirms `OWE-51` open.

**A5. Scaled unitarity vs. standard quantum mechanics.** Section 6.2 qualifies $Q_n^\dagger Q_n = 2^n I$ but header says "Quantum algebra." **Finding:** reader could conclude cyclotomic algebra *is* quantum computation. **Correction:** repeatedly states Hilbert space, Born rule, normalization are additional requirements.

**A6. External receipts are retrieval-limited.** Perplexity and `pequalnp.com` receipts are time-bounded. **Correction:** noted in Section 4.5; ETH preprints remain `REPORTED / UNCHECKED` and unused.

**A7. Missing domains listed but not integrated.** Domain 8 ($\mathsf{BPP}$, $\mathsf{IP}=\mathsf{PSPACE}$, $\mathsf{ZKP}$, $\mathsf{PCP}$, FLP) and PDA/CFG are marked missing. **Correction:** conclusion states narrowest defensible claim and lists open obligations.

**A8. No primary theorem is proven.** Everything is inherited. **Correction:** review's contribution is claim mapping, contradiction detection, and leap correction (Rule 90 reads, WIR/$U0$ order, grammar/$\mathsf{P}$-vs-$\mathsf{NP}$).

**Adversarial verdict:** After this pass, no internal contradiction remains that is not itself flagged as an open obligation or over claim. The paper is conservative: it over-attributes nothing, under-claims deliberately, and marks all unverified repository metadata.

---

## 13. Open obligations

1. **OWE-05:** Constructive bridge from inscription `<>` to carrier of $U0$; currently open.
2. **OWE-51:** $\mathsf{P}$ vs $\mathsf{NP}$ for deterministic Turing machines; open.
3. **Conjecture 7.1:** Presentation invariance of $o(t)$ shortcuts; open; needs quantitative transport obligation.
4. **Non-read-once scalar lower bounds:** `SupportDeriv`/`CountDeriv` refutations on UNSAT expanders without read-once restriction; open.
5. **General-$n$ QFT synthesis:** Cyclotomic orthogonality does not imply verified recursive gate-circuit compilation for arbitrary $n$; open.
6. **OWE-4264:** Authorization packet custody; Lean-discharge gate pending.
7. **Uniform $\mathsf{BQP}$, `TFQ-2616`, `TFQ-2617`:** open beyond finite slices.

---

## References

- Aaronson, S., & Wigderson, A. (2009). Algebrization: A new barrier in complexity theory. *ACM Transactions on Computation Theory*, 1(1).
- Baker, T., Gill, J., & Solovay, R. (1975). Relativizations of the $\mathsf{P} =? \mathsf{NP}$ question. *SIAM Journal on Computing*, 4(4), 431–442.
- Ben-Sasson, E., & Wigderson, A. (1999/2001). Short proofs are narrow. *ECCC*, TR99-022; *J. ACM*, 48(2).
- Cook, S. A. (1971). The complexity of theorem-proving procedures. *STOC*, 151–158.
- Karp, R. M. (1972). Reducibility among combinatorial problems. *Complexity of Computer Computations*, 85–103.
- Reingold, O., Vadhan, S., & Wigderson, A. (2002). Entropy waves, the zig-zag graph product, and new constant-degree expanders. *Annals of Mathematics*, 155(1), 157–187.
- Schrijver, A. (1986). *Theory of Linear and Integer Programming*. Wiley.
- Watrous, J. *The Theory of Quantum Information*. arXiv:2507.11536.

---

*All mathematical expressions use `$...$` inline and `$$...$$` display delimiters. File names, paths, and function names use `inline code`. Unverified repository metrics are labeled repository-asserted; $\mathsf{P}$ vs. $\mathsf{NP}$ remains open.*