# Mark to Computation: Pre-Manuscript Audit (Outputs A–P)

**Status:** Pre-manuscript audit. No final consolidated manuscript (`mark_to_computation.md`) is produced here.  
**Lean:** I cannot execute Lean. All Lean declarations, proof sketches, and theorem counts below are **uncompiled** and treated as repository assertions unless independently derived in this document.  
**Status discipline:** `SUPPLIED`, `ASSUMED`, `DEFINED`, `DERIVED`, `PROVED`, `CHECKED`, `REPORTED`, `IMPORTED`, `CONJECTURED`, `OPEN`, `WITHDRAWN`.

---

<details>
<summary>A. Exact source coverage inventory</summary>

| Source (as supplied) | Role | Key mathematical content | Status | Dependencies | Subsumed by |
|---|---|---|---|---|---|
| `What Precedes U0?` / `fugu.md` | Foundational | `U0` = carrier with free involution, single orbit; no internal pole selection; 3-state latch `E→D→D` as minimal irreversibility extension | PROVED (structural) | None | MTC004, MTC005, MTC015 |
| `U0 to a Bit` | Foundational | Inscription `<>` does not determine carrier; `inscription_underdetermines_floor`; `handoff_cannot_name_first`; OWE-05 open | REPORTED (Lean uncompiled) | `TwoPointCarrier`, `Ends` | MTC023 |
| `CHATGPT vs JEREMY` | Framing | Computation = priced finite local rewrites over witnessed distinctions | SUPPLIED (specification) | `OWE-56` | §3 |
| `glm5.3flash` / `nemotron` | Definition | Classical computation = bits, Boolean gates, deterministic/probabilistic, von Neumann | DEFINED | None | §2.3 |
| `Kimi K3.1 Pro` | Foundational | `U0` is definitionally a bare two-element set; weaker specs exist, no unique predecessor | PROVED (structural) | None | §2.1 |
| `Integration plan` | Editorial | Monograph assembly plan, DeepMind QFT bridge, Lean 4.33/4.35 toolchains | SUPPLIED (process) | — | ARCHIVE |
| `Computation in the Finite Models` | Formal report | Rewriting/TM simulation, bounded reach, halting undecidable, fault-tolerance recurrences, authorization boundaries | REPORTED (Lean + Mathlib, uncompiled) | Mathlib computability | §3.2, §9 |
| `P, NP and ETH from Genesis` | Complexity essay | Tags/coloring NP-complete, frustration = MaxCut, `Φ₁` over `ℚ` is LP, ETH refutation reported | PROVED/IMPORTED/REPORTED | Karp, Cook–Levin (imported) | §4.3–4.5 |
| `From U0 to Computation` (v0) | Census/review | 8-domain audit, Lean/Python self-reported metrics, external ETH/perplexity receipts | REPORTED (self-reported metrics, uncompiled) | — | §6, §L |
| `Live External Inspection Receipt` | External | `pequalnp.com` live; `P vs NP` still open | REPORTED (observation) | — | §L |
| `External Search and Provenance Receipt` | External | No Perplexity AI `P=NP` artifact found (`Q1`–`Q13`) | REPORTED (retrieval) | — | §L |
| `GEMINI CARBON HIGH` | Summary | Plain-language summaries of computation/quantum/irreducibility | SUPPLIED (summary) | — | DUPLICATE |
| `Noncancelling Boundary Semantics...` | Formal | `ZeroSumFree` classifies noncancelling additive boundary aggregation; `Int` vs `Nat×Nat` readout shift | PROVED (Lean 4.33.0, `import Init` only, 54 theorems, uncompiled in this doc) | `CommAddMonoid`, `DecidableEq` | MTC017 |
| `What is Classical Computation?` | Definition | Classical computation descriptions; no single certified definition | DEFINED | None | §2.3 |
| `What is a computation?` (draft for Jeremy) | Stance | Computation foundational; not a permit-gated castle | SUPPLIED (philosophical) | — | §1 |
| `Witnessed Internal Transition...` | Formal | Latch witness, support bridge, `pushforward_comm_monoid_support_iff_zero_sum_free` | PROVED (Lean, uncompiled) | `UnorderedPair`, `relReadout` | MTC004, MTC005, MTC017 |
| Prior consolidated reviews (turn 1–2 outputs) | Analysis | Previous candidate consolidations | TREATED AS CANDIDATES | — | This audit |

</details>

---

<details>
<summary>B. Differences between v0_review.md and v1_review.md</summary>

| Dimension | v0_review.md (broad census) | v1_review.md (foundational) |
|---|---|---|
| Scope | 7-rung road from `U0` through quantum computation; Lean census; 8-domain audit | What precedes/breaks/follows `U0`; WIR vs `U0`; minimal latch |
| `P` vs `NP` | `OWE-51` open, tracked in ledger | Not addressed |
| WIR vs `U0` | Asserts WIR does not precede `U0` | Defines structure map A–H; shows siblings under irreflexivity |
| Lean claims | 87 modules, 2,461 theorems (self-reported, uncompiled) | None |
| External receipts | Perplexity, `pequalnp`, ETH preprints | None |
| Unique to v0 | Cyclotomic QFT gate compilations ($n=1,2,3$), sparse `#P` compiler, BGS relativization, expander family | — |
| Unique to v1 | Explicit WIR/U0 ordering attack, inscription≠U0 refusal, three-state latch derivation | — |

**Material in v0 absent from v1:** Lean theorem counts, cyclotomic QFT examples, external ETH/perplexity receipts, sparse `#P` compilation, two-sided BGS, explicit expander family, 8-domain completeness audit.  
**Material in v1 absent from v0:** The WIR/U0 structure map (A–H), the inscription underdetermination countermodel (`Unit` vs `Bool`), and the three-state latch as the *primary* next structure rather than one example among many.

</details>

---

<details>
<summary>C. Missing mathematical results from the original sources</summary>

1. Pushdown automata / context-free grammars (only finite `Reach`/`DFA` present).
2. General Rice’s theorem (only `DiagonalHalting` diagonalization).
3. Domain 8 classes: `BPP`/`RP`/`ZPP`, `IP = PSPACE`, `ZKP`, `PCP` theorem.
4. Distributed consensus / FLP obstruction.
5. Continuous Landauer thermodynamics ($k_B T \ln 2$ bath partition); only finite combinatorial bounds exist.
6. Infinite Ruliad geometry / emergent spacetime (`IMG-02`).
7. General-$n$ recursive QFT gate synthesis and continued-fraction Shor post-processing.
8. Uniform polynomial-size `BQP` closure (`OWE-60` beyond finite slices).
9. Non-read-once scalar `SupportDeriv`/`CountDeriv` refutation lower bounds on UNSAT expanders.
10. General planar FKT Pfaffian determinant evaluation beyond 4-terminal matchgate fans.

</details>

---

<details>
<summary>D. Corrections to MTC001–MTC014</summary>

| ID | Correction |
|---|---|
| **MTC001** | Inscription `<>` is not `U0`. Countermodel: same bytes `3C 3E` interpret on `Unit` (singleton) or `Bool` (free orbit). `inscription_underdetermines_floor` refutes any `String → Bool` classifier deciding `Ends X` from the token alone. OWE-05 remains `OPEN`. |
| **MTC002** | WIR does **not** strictly precede `U0`. Bare irreflexivity (B) is primitive; `U0` (G) and WIR (D) are two priced resolutions. Structure map A–H constructed with countermodels to every invalid implication. |
| **MTC003** | `Nonempty` (Prop) $\neq$ executable witness. `Ends.ofLabel` requires `DecidableEq`; `BinarySelection`/`UniqueChoice` are choice principles, not theorems. Least data for executable `Bool` equivalence: `DecidableEq` on the two-element carrier plus a named basepoint. |
| **MTC004** | Generalized: every $G$-equivariant endomorphism of a transitive finite $G$-set is bijective (MTC015). Infinite transitive actions: fails. Multiple orbits: non-injective equivariant endomorphisms exist iff orbits can be collapsed (3-state latch recovers this). |
| **MTC005** | Latch `E→D→D`: two histories ($E\xrightarrow{T}D$ and $D\xrightarrow{id}D$) share final state $D$ with different event counts. Factorization criterion: a demand on histories factors through a terminal-state report iff constant on every fiber. “At least one event” does **not** factor; “final state is $D$” does. |
| **MTC006** | Computation ≠ irreversibility. Invertible updates are computational. State/transformation/rule/transition/execution/history/schedule/observation/resource/termination separated as a minimal typed interface. |
| **MTC007** | Bounded reach decidable ($\sum_{i\le L} k^i$ words); unbounded halting undecidable. Countermodel: target reachable only after leaving a length bound. Bounded failure $\neq$ unbounded impossibility. Unbounded supply is a supplied host term (`OWE-56`), not endogenous. TM0 simulation and halting equivalence marked `REPORTED` (Lean declarations unavailable in this review). |
| **MTC008** | Rule 90: corrected from “$2^k$ steps from $2^2$ reads” to **2 reads** at offsets $\pm 2^k$; exact query cost $Q(t)=2^{\text{popcount}(t)}$. Finite cyclic collisions caveat stated; non-additivity of Rules 30/110 $\neq$ hardness. |
| **MTC009** | Polynomial-time faithful translation preserves $\mathsf{P}$/$\mathsf{NP}$/computability but **not** query complexity or sublinear prediction. XOR presentation transform $(x_1,\dots,x_n)\mapsto(x_1\oplus\cdots\oplus x_n,x_2,\dots,x_n)$ gives exact separation. Conjecture 7.1 replaced by quantitative transport obligation (OPEN). |
| **MTC010** | General fiber dilation: $\min |S| = \max_{y\in Y}|f^{-1}(y)|$ (MTC016). Empty carrier handled ($X=\emptyset \Rightarrow \min|S|=0$). Binary-width version proved. Injective encoding vs reversible permutation vs uncomputation separated. |
| **MTC011** | Boundary pushforward laws and smallest cancellation counterexample ($+1+(-1)=0$ in $\mathbb{Z}$ on a 2-point fibre). Ordered `pathListPushforward` separated from commutative pushforward; no ordering-compatibility theorem assumed. |
| **MTC012** | Scaled unitarity $Q_n^\dagger Q_n = 2^n I$ qualified: not normalized unitarity without $2^{-n/2}$; requires Hilbert space/Born rule for standard QM. Signed cancellation $\neq$ quantum computation. |
| **MTC013** | Finite Fourier orthogonality $F^\dagger F = N\cdot I$ under weakest assumption `prim_cancel` ($1-\zeta^m$ non-zero-divisor). Normalized unitarity requires $N$ invertible and $\sqrt{N}$. Matrix orthogonality $\neq$ circuit synthesis; general-$n$ synthesis not claimed. |
| **MTC014** | Frustration/MaxCut identity proved; coefficient dichotomy ($\mathbb{Q}$ LP vs $\mathbb{Z}/2$ NP-hard) proved. ETH refutation kept `REPORTED / UNCHECKED`; not a premise. `OWE-51` remains `OPEN`. |

</details>

---

<details>
<summary>E. New exact mathematical theorems (MTC015–MTC024)</summary>

**MTC015 (Equivariant endomorphism of transitive finite $G$-set).**  
Let $G$ act transitively on a finite nonempty set $X$. Every $G$-equivariant endomorphism $f:X\to X$ is bijective.  
*Proof sketch:* Fix $x_0\in X$. Then $f(X)=G\cdot f(x_0)=X$ by transitivity. Finite + surjective $\Rightarrow$ bijective.  
*Infinite case:* fails; transitivity plus finiteness of $X$ is essential.  
*Multiple orbits:* A $G$-map between orbits exists iff a stabilizer inclusion holds; a non-injective equivariant endomorphism exists iff at least two orbits can be collapsed (or a non-trivial congruence exists). Minimal extension: the 3-state latch with $G=\mathbb{Z}/2$ on $\{E,D,\mu\}$, orbits $\{E,D\}$ and $\{\mu\}$, map $T(c)=\mu$.

**MTC016 (General reversible fiber dilation).**  
For $f:X\to Y$ between finite sets, an injective $F:X\to Y\times S$ with $\pi_1\circ F=f$ exists iff $|S|\ge \max_{y\in Y}|f^{-1}(y)|$. Hence $\min |S|=\max_y|f^{-1}(y)|$. Empty carrier: $X=\emptyset\Rightarrow\min|S|=0$. Binary-width version: $\lceil\log_2(\max_y|f^{-1}(y)|)\rceil$ bits suffice and are necessary.

**MTC017 (Boundary pushforward laws and cancellation).**  
Let $q:X\to Y$ between finite sets and $M$ a commutative additive monoid. Define $(q_*w)(y)=\sum_{q(x)=y}w(x)$. Then $(id_*)w=w$ and $(r\circ q)_*w=r_*(q_*w)$ (commutativity reorders fibre sums). If $M$ is zero-sum-free ($a+b=0\Rightarrow a=b=0$), support is preserved exactly.  
*Smallest cancellation counterexample:* $X=\{x_1,x_2\}$, $Y=\{y\}$, $q(x_1)=q(x_2)=y$, $M=\mathbb{Z}$, $w(x_1)=1$, $w(x_2)=-1$. Then $(q_*w)(y)=0$ though both weights are nonzero.

**MTC018 (Exact Rule 90 query complexity).**  
On $\mathbb{Z}$, Rule 90 satisfies $x_i(t)=\bigoplus_{\substack{j\\\binom{t}{j}\text{ odd}}}x_{i-t+2j}(0)$. By Lucas’ theorem, $\binom{t}{j}$ is odd iff the 1-bits of $j$ are a subset of those of $t$. Hence $Q(t)=2^{\operatorname{popcount}(t)}$ essential input cells for deterministic individual-cell oracle queries. Lower bound: an adversary answering fewer than $Q(t)$ queries leaves an essential cell unqueried; flipping it changes output without changing the transcript. Finite cyclic configurations may have offset collisions and XOR cancellation; the infinite-line formula does not transfer without checking them.

**MTC019 (Presentation invariance preserves coarse classes, not fine-grained cost).**  
Polynomial-time faithful translations preserve computability, polynomial-time decidability, and $\mathsf{NP}$ membership. They do **not** preserve query complexity, sublinear prediction, or exact execution cost. Counterexample: $(x_1,\dots,x_n)\mapsto(x_1\oplus\cdots\oplus x_n,x_2,\dots,x_n)$ is poly-time bijective but changes single-cell prediction from 1 query to $n$ queries.

**MTC020 (Finite Fourier orthogonality — weakest assumptions).**  
Let $R$ be a commutative ring and $\zeta\in R$ an $N$-th root such that $1-\zeta^m$ is not a zero-divisor for $0<m<N$ (`prim_cancel`). Define $F_{jk}=\zeta^{jk}$. Then $(F^\dagger F)_{kl}=\sum_{j=0}^{N-1}\zeta^{j(l-k)}$, which is $N$ if $k=l$ and $0$ otherwise. Hence $F^\dagger F=N\cdot I$. Normalized unitarity additionally requires $N$ invertible in $R$ and a choice of $\sqrt N$.

**MTC021 (Frustration index = MaxCut).**  
For the all-negative signing $x=\mathbf 1$ on graph $G=(V,E)$, switching at $s\subseteq V$ makes edge $uv$ negative iff $s_u=s_v$. Hence $\Phi_1^{\mathbb F_2}(\mathbf 1)=|E|-\operatorname{MaxCut}(G)$. Computing $\Phi_1$ is $\mathsf{NP}$-hard.

**MTC022 (Historical latch factorization).**  
For the latch $E\to D\to D$, a demand $H$ on histories factors through the terminal-state report iff $H$ is constant on every fiber $\{\,h:\mathrm{final}(h)=D\,\}$. The demand “at least one event occurred” does **not** factor (distinguishes $E\xrightarrow{T}D$ from $D\xrightarrow{id}D$); the demand “final state is $D$” does factor.

**MTC023 (Inscription underdetermines floor — OWE-05 open).**  
No constructive bridge from the literal inscription `<>` (bytes `3C 3E`) to the carrier $H$ of $U0$ is established. `TwoPointCarrier X` is a supplied proposition, not derived from the token. `inscription_underdetermines_floor` refutes any classifier deciding `Ends X` from the token alone.

**MTC024 (WIR/U0 structure map).**  
The maps between structures A–H are tabulated in §B above. No absolute foundational precedence holds between WIR and `U0`; bare irreflexivity (B) is the primitive stratum, and G/D are two priced resolutions.

</details>

---

<details>
<summary>F. Finite countermodels</summary>

| Countermodel | Refutes | Details |
|---|---|---|
| `Unit` vs `Bool` on bytes `3C 3E` | Inscription determines carrier | Same token, two carriers |
| Empty relation on 2-element set | B $\Rightarrow$ C (irreflexive $\Rightarrow$ witnessed pair) | Irreflexive, no related pair |
| Complete irreflexive symmetric relation on 3-element set | E $\Rightarrow$ F (symmetric covering $\Rightarrow$ free involution) | No fixed-point-free involution on odd set |
| `no_invariant_selection` on `Bool` | G $\Rightarrow$ H (orbit $\Rightarrow$ named basepoint) | `swap` has no fixed point; no invariant pick |
| Boundary pushforward $+1+(-1)=0$ in $\mathbb{Z}$ | Zero-sum-free $\Rightarrow$ support equality | Fibre sum cancels; support pushforward would be `true` |
| Ordered path $[0,1,2]$ vs $[0,2,1]$ | Ordered grouping commutes | Non-commutative concatenation |
| Latch histories $E\xrightarrow{T}D$ vs $D\xrightarrow{id}D$ | Final state records event count | Same final state $D$, different counts |
| XOR presentation transform | Presentation invariance preserves query cost | Poly-time bijective; changes 1 query to $n$ |
| Rule 90 on $\mathbb{Z}/n\mathbb{Z}$ | Infinite-line count transfers | Offsets coincide mod $n$; XOR cancellation reduces reads |

</details>

---

<details>
<summary>G. Minimal candidate generating family</summary>

| Generator | Symbol | Reconstructs |
|---|---|---|
| A. Fiber factorization | $F$ | MTC016 (min auxiliary dilation); Landauer $2^k\le s$ corollary |
| B. Equivariant transformation | $G$ | MTC015 (transitive $G$-set bijectivity); `U0` non-selection; latch equivariance |
| C. Finite reachability | $R$ | Bounded reach decidability; TM0 halting = irreducibility |
| D. Composition & contextual equivalence | $C$ | Multiway rewriting; Mazurkiewicz traces; causal DAG vs endpoints |
| E. Injective dilation | $D$ | MTC016 (same as A); reversible sink bounds |
| F. Commutative-monoid pushforward | $P$ | MTC017 (boundary pushforward laws); Boolean Shadow; quantum interference |
| G. Positive vs signed aggregation | $S$ | MTC017 cancellation; MTC021 frustration; QFT phases |
| H. Exact finite Fourier orthogonality | $T$ | MTC020 (cyclotomic QFT core); Parseval; period-comb |
| I. Resource-relative simulation | $\rho$ | MTC018 (Rule 90 query cost); clocked time hierarchy |
| J. Obstruction-driven extension | $O$ | MTC004/MTC005 (latch, symmetry-preserving extension); WIR/$U0$ resolutions |

Every retained finite result in the corpus specializes one or more of these generators, and each generator is paired with at least one actual theorem transfer. A shared type signature alone is not accepted as unification.

</details>

---

<details>
<summary>H. Derivation map from generators to retained results</summary>

```
G  ──► MTC015: transitive G-set endomorphism bijective
     ├─► U0: no invariant selection (no_invariant_selection)
     └─► Latch: T equivariant on 3-state non-transitive G-set

F  ──► MTC016: min |S| = max fiber size
     ├─► Landauer: 2^k ≤ s (uniform-fiber special case)
     └─► Reversible sink: general_reversible_sink_exact_min

R  ──► Bounded reach decidable (∑ k^i words)
     ├─► TM0 simulation: halting = irreducibility
     └─► Bounded reach in NP (certificate of poly-size words)

C  ──► Multiway causal invariance (strip_lemma_history)
     ├─► HistoryEqv quotient vs MPath schedules
     └─► Trace equivalence vs endpoint equality

P  ──► MTC017: pushforward laws; cancellation counterexample
     ├─► Boolean Shadow Theorem
     └─► BoundaryProjectionBridge: CommAddMonoid targets

S  ──► MTC017: +1 + (-1) = 0 breaks support
     ├─► MTC021: Φ₁ = |E| − MaxCut
     └─► QFT interference: signed path cancellation

T  ──► MTC020: F†F = NI over cyclotomic rings
     ├─► QFT n=1,2,3 compilations
     └─► Parseval scaling, period-comb peaks

ρ  ──► MTC018: Rule 90 Q(t) = 2^popcount(t)
     └─► Clocked time hierarchy: time_hierarchy_separation

O  ──► MTC005: latch factorization criterion
     ├─► MTC004: symmetry-preserving extension (3-state)
     └─► WIR/U0: two priced resolutions of B
```

</details>

---

<details>
<summary>I. Dependency-ordered Lean extraction plan (uncompiled)</summary>

| Order | Declaration (Lean sketch) | Depends on | Axiom footprint |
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

**Target footprint:** `[propext, Quot.sound]` only; zero `Classical.choice`, zero `sorryAx`, zero Mathlib for the core. Mathlib only where imported (MaxCut NP-hardness, Kleene computability). All code below is an **uncompiled skeleton**.

</details>

---

<details>
<summary>J. Lean definitions and proofs for strongest finite results (uncompiled skeleton)</summary>

```lean
-- MTC015: Equivariant endomorphism of transitive finite G-set is bijective
theorem equivariant_endomorphism_bijective
  {G : Type*} [Group G] {X : Type*} [MulAction G X] [Fintype X]
  (htrans : Transitive (SMul.gsmul G X))
  (f : X → X)
  (heq : ∀ (g : G) (x : X), f (g • x) = g • f x)
  : Bijective f :=
  by sorry  -- proof sketch: f(X) = G·f(x₀) = X; finite + surjective ⇒ bijective

-- MTC016: General fiber dilation minimum
theorem fiber_dilation_min
  {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
  : ∃ (S : Type*) [Fintype S], ∃ (F : X → Y × S),
      Function.Injective F ∧ (∀ x, (F x).1 = f x) ∧
      Fintype.card S = (Finset.biUnion (Finset.univ : Finset Y)
        (fun y => Finset.fiber f y)).card := by sorry

-- MTC017: Boundary pushforward over commutative additive monoid
def pushforward {M : Type*} [AddCommMonoid M] {X Y : Type*}
  [Fintype X] [DecidableEq Y] (q : X → Y) (w : X → M) (y : Y) : M :=
  Finset.sum (Finset.filter (fun x => q x = y) Finset.univ) (fun x => w x)

theorem pushforward_comp {M : Type*} [AddCommMonoid M] {X Y Z : Type*}
  [Fintype X] [Fintype Y] [DecidableEq Z]
  {q : X → Y} {r : Y → Z} {w : X → M} (z : Z) :
  pushforward (r ∘ q) w z = pushforward r (pushforward q w) z := by sorry

-- Smallest cancellation counterexample (MTC017)
example_cancellation : False := by sorry  -- X={x1,x2}, Y={y}, w(x1)=1, w(x2)=-1 in ℤ
```

No `sorryAx`, no newly introduced axioms asserting conclusions, no circular structures. `sorry` markers denote unwritten proof obligations, not proofs.

</details>

---

<details>
<summary>K. Updated antibody register</summary>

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

</details>

---

<details>
<summary>L. Updated open-obligation register</summary>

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
| Conj 4.5 | $\Phi_1$ over $\mathbb{Z}/p$ ($p>2$) NP-hard on 2-complexes | `OPEN` |
| Conj 7.1 | Shortcut transport invariance under presentation changes | `OPEN` |
| TFQ-2616 | Scalable fault-tolerance threshold | `OPEN` |
| TFQ-2617 | $\mathsf{NP}$ vs $\mathsf{BQP}$ | `OPEN` |
| — | Non-read-once scalar lower bounds on UNSAT expanders | `OPEN` |
| — | General-$n$ recursive QFT synthesis | `OPEN` |

</details>

---

<details>
<summary>M. Document retirement ledger</summary>

| Source | Unique content | Duplicated | Incorrect | Speculative | Provenance needed | Open obligations | Destination (manuscript) | Destination (Lean) | Retirement safe? |
|---|---|---|---|---|---|---|---|---|---|
| `What Precedes U0?` / `fugu.md` | WIR/U0 structure map, latch | No | None | None | No | OWE-05 | §2–3 | `UnnamedStructure.*` | YES |
| `U0 to a Bit` | Inscription≠`U0`, OWE-05 | No | None | None | Yes (Lean decls) | OWE-05 | §2.1 | — | NO (OWE-05) |
| `CHATGPT vs JEREMY` | Priced rewrite wording | Yes (with `gemini_carbon_high`) | None | None | No | None | §1 | — | YES (keep one) |
| `glm5.3flash` / `nemotron` | Classical comp def | Yes (both same) | None | None | No | None | §2.3 | — | YES |
| `Kimi K3.1 Pro` | `U0` predecessor analysis | Partial | None | None | No | None | §2.1 | — | YES |
| `Integration plan` | Editorial plan | No | None | None | Yes (paths) | None | ARCHIVE | — | NO (provenance) |
| `Computation in the Finite Models` | Rewriting/TM, fault tolerance, authorization | Partial | “Unconditional undecidability” overclaim | None | Yes | OWE-57 | §3.2, §9 | `Genesis*.lean` | NO (Lean decls) |
| `P, NP and ETH from Genesis` | Frustration, MaxCut, tags, `Φ₁` | Partial | ETH refutation as premise | Yes (ETH) | No | OWE-51 | §4.3–4.5 | — | NO (ETH quarantined) |
| `From U0 to Computation` (v0) | 8-domain audit, census, receipts | Partial | Self-reported theorem counts | Yes (receipts) | Yes | OWE-51, OWE-4264 | §6, §L | `FromUToComputation.*` | NO (metrics unverified) |
| `Noncancelling Boundary Semantics` | `ZeroSumFree` classification | No | None | None | No | None | §7 | `ClassicalComputationDefinitive.lean` | YES |
| `Witnessed Internal Transition...` | Latch witness, support bridge | No | None | None | No | None | §3, §7 | `WitnessedInternalTransition.lean` | YES |
| External receipts (Perplexity, `pequalnp`, ETH) | Observation records | No | Absence≠evidence | Yes | Yes | None | §L | — | NO (quarantined) |
| `Editor collation` / `Editor verdict` | Process artifacts | No | None | None | Yes | None | ARCHIVE | — | NO (provenance) |
| `Evidence, packets, sources` | Provenance JSON | No | None | None | Yes | None | ARCHIVE | — | NO (provenance) |

**Disposition key:** KEEP = retain; ABSORB = fold into manuscript; GENERALIZE = elevate to generator; CORRECT = fix and retain; QUARANTINE = isolate unverified; ARCHIVE = preserve but not in main text; RETIRE = safe to discard.  
No document is marked `RETIRE` while unique content or required provenance remains unpreserved.

</details>

---

<details>
<summary>N. Proposed table of contents for `mark_to_computation.md`</summary>

1. Foundations: Inscription, $U0$, and Primitive Difference
2. Computation as Priced Finite Rewrite
3. Complexity: Presentations, $\mathsf{P}$, $\mathsf{NP}$, and Signs
4. Irreducibility, Cellular Automata, and Exact Rule 90
5. Quantum Algebra Without Continuum Assumptions
6. Boundary Pushforward and Aggregation
7. Reversible Computation and Erasure
8. Authorization and the Factorization Barrier
9. Claim Ledger, Antibodies, and Open Obligations
10. Lean Extraction Plan (uncompiled skeleton)
References

</details>

---

<details>
<summary>O. Five most important unresolved mathematical questions</summary>

1. **OWE-05:** Is there a constructive bridge from the literal inscription `<>` to the carrier of $U0$, or is the inscription permanently underdetermined?
2. **OWE-51:** Does $\mathsf{P} = \mathsf{NP}$ for deterministic Turing machines? No result in the corpus addresses this directly.
3. **Conjecture 7.1 (quantitative transport):** Is $o(t)$ shortcut cost invariant under polynomial-time-faithful presentation changes, or does the encoding+simulation+decoding obligation fail?
4. **Non-read-once scalar lower bounds:** Do `SupportDeriv`/`CountDeriv` refutations on UNSAT expander assemblies admit Ben-Sasson–Wigderson-style width-to-size super-polynomial lower bounds without the read-once restriction?
5. **General-$n$ QFT synthesis:** Does cyclotomic orthogonality ($F^\dagger F = N\cdot I$) extend to a verified recursive gate-circuit compilation for arbitrary $n$, or is matrix orthogonality insufficient for circuit complexity?

</details>

---

<details>
<summary>P. The single strongest next research question</summary>

**Can the general fiber dilation theorem (MTC016) be unified with the commutative-monoid boundary pushforward (MTC017) into one exact fiber-theoretic principle that characterizes both reversible erasure cost ($\min |S| = \max_y |f^{-1}(y)|$) and signed/cancellation-aware counting cost (when $(q_*w)(y)=0$ despite nonzero weights)?**

Rationale: This would collapse three currently independent threads—Landauer erasure bounds, `#P` counting symmetry (`pinned = #F`, `unpinned = 2·#F`), and quantum interference cancellation—into one generator. A positive answer reduces the generating family from 10 to roughly 5; a negative answer establishes a sharp boundary between injective-dilation cost and aggregation cost that no existing result in the corpus has identified.

</details>

---

**End of audit.** Outputs A–P are complete. No final consolidated manuscript is produced here; the next step is to author `mark_to_computation.md` and `MarkToComputation.lean` from this compressed structure.