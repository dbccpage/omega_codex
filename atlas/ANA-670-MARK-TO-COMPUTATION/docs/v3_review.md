# Adversarial Consolidation 001: Mark to Computation Audit

**Status:** Pre-manuscript audit. No final consolidated manuscript is produced here.  
**Governing operations:** (1) Remove obstruction. (2) Where the obstruction cannot be removed within admitted structure, build additional structure. Neither operation is free.  
**Lean status:** I cannot execute Lean. All Lean declarations, proof sketches, and theorem counts below are **uncompiled** and treated as repository assertions unless marked `CHECKED` by independent execution in this document.

---

## A. Exact Source Coverage Inventory

| Source file (as supplied) | Section(s) | Exact mathematical statement | Hypotheses | Conclusion | Claimed Lean declaration | Actual verification status | Dependencies | Counterclaims | Subsumed by |
|---|---|---|---|---|---|---|---|---|---|
| `What Precedes U0?` | §1 | `U0` is definitionally a bare two-element set; weaker specs exist but no unique predecessor. | `swap` free involution, single orbit. | No unique predecessor follows; `∃x∃y(x≠y)` distinguishes without naming. | — | Structural proof (prose) | None | None | N/A |
| `What Precedes U0?` | §2 | No symmetry-respecting internal construction selects a pole; on `H`, every equivariant deterministic self-map is invertible (4 maps: id, swap, 2 constants). | Two-element carrier, free involution. | Irreversibility requires asymmetric data or enlarged carrier. | — | Structural proof (prose) | None | "Instruction requires symmetry breaking" is withdrawn; instruction can preserve symmetry. | N/A |
| `What Precedes U0?` | §3 | Unordered pairs with repetition over `H` give 3 configurations `{E, D, μ}`; unique symmetry-respecting non-injective update `T(c)=μ`. | Allow unordered two-copy configurations; admit directed non-injective update. | Latch `E→D→D`; successor does not determine predecessor. | — | Structural proof (prose) | None | None | N/A |
| `U0 to a Bit` | Inscription | Inscription `<>` does not determine carrier, identity convention, alphabet, rule, or resource supply. | None. | `inscription_underdetermines_floor`; OWE-05 open. | `inscription_underdetermines_floor` | REPORTED (no executable bridge) | `TwoPointCarrier` | None | N/A |
| `U0 to a Bit` | Bytes `3C 3E` | Recognizes bytes, emits supply event; other frames refused. | Supplied boundary and frame. | OWE-05 open. | `der_9148_boundary_receipt` | REPORTED | Supplied carrier | None | N/A |
| `U0 to a Bit` | Two readings of byte 0 | Two interpretations assign opposite occupants to byte 0; one-bit bound does not pay for carrier/binding on arbitrary carrier. | `X = Bool`, report-binding terms supplied. | OWE-05 open. | `mark_byte_positions` | REPORTED | `X = Bool` | None | N/A |
| `U0 to a Bit` | Bit named from edge | `OmegaOne.agda` builds `name : X → Bit`, `occupant : Bit → X` from ordered edge + covering path. | Irreflexivity, reversal, unique neighbor, `Edge` record naming endpoints. | Does not read `<>`; no byte receipt; no rule reading occurrence as data. | `OmegaOne.agda` | REPORTED | Ordered edge | None | N/A |
| `U0 to a Bit` | Later map `Bool` | On supplied two-slot carrier with `DecidableEq` and selected point `a`, reading `a` as false gives maps to `Bool` sending involution to `not`. | Two-slot hypothesis, `DecidableEq`. | Without two-slot hypothesis transfer fails. | `der_183_boole_from_difference` | REPORTED | `DecidableEq` | None | N/A |
| `U0 to a Bit` | Binary codes | Fixed-width injective monoid homomorphism exists iff `N ≤ 2^w`; at `N=2^k` exact width is `k`. Legacy `clog N + 1` is one more than floor. | Finite alphabet already in hand. | Code not isomorphism of free monoids; no simulation of original machine on two marks + blank. | `der_184_binary_coding` | REPORTED | Finite alphabet | None | N/A |
| `CHATGPT vs JEREMY` | Computation def | Computation = priced sequence of finite local rewrites over witnessed distinctions, parameterized by declared terms. | `MultiwaySys`, `HistoryEqv`, `OWE-56` unbounded supply. | — | `BoundaryProjectionBridge.lean` | REPORTED | `OWE-56` | None | N/A |
| `glm5.3flash` | Classical computation | Classical computation = bits, Boolean gates, deterministic/probabilistic, von Neumann hardware. | Classical physics at abstraction level. | — | — | Definition | None | None | N/A |
| `nemotron` | Classical computation | Same as glm5.3flash, expanded with complexity classes `P`, `BPP`, `NP`, etc. | — | — | — | Definition | None | None | N/A |
| `Kimi K3.1 Pro` | Predecessor of `U0` | No neutral nontrivial predecessor; `U0` = swap on two elements; weaker reducts exist but not forced sequence. | Bare irreflexivity, two-element carrier. | `U0` supplies distinction+symmetry but not selection/direction/irreversibility. | — | Structural proof | None | None | N/A |
| `Integration plan` | Editorial plan | `paper.md` target; DeepMind QFT bridge; Lean 4.33/4.35 toolchains; claim-to-chapter crosswalk. | Revision `1d25e0c5`. | — | `check_live_manuscript.py` | Plan (not math) | — | None | N/A |
| `Computation in Finite Models` | §1.1–1.12 | Rewriting, `TM0` simulation, bounded reach decidable, halting undecidable, universal machine with 1250 tape marks, authorization boundaries. | Finite alphabets, Mathlib TM0/Kleene. | `COMP-C1`…`COMP-C8`, halting/NF reach undecidable. | `GenesisComputation.lean`, `GenesisCompTM.lean` | REPORTED (Lean 4.33, Mathlib) | Mathlib computability | None | `Der-182`–`Der-190` |
| `Computation in Finite Models` | §2.1–2.7 | Fault-tolerance: repair queue, linear/concatenation recurrences, Bloch decay, trace distance. | Rational quantities, simple recurrences. | Boundedness iff `λ ≤ (1-g)μ`; threshold trichotomy `r<1/r=1/r>1`. | `QcRepairQueue.lean`, `QcConcatenation.lean`, `QcEntropySink.lean` | REPORTED | — | None | `DER-194`, `DER-16209` |
| `Computation in Finite Models` | §3.0–3.5 | Authorization: decider, terminalizer, factorization barrier, token-coded `DirectTM`. | Predicate `P`, allowed decider class. | Acceptance bit decides validity; no closed two-sided terminalizer if validity undecidable. | `AuthIncompleteness.*` | REPORTED | Mathlib computability | None | `DER-188`–`DER-190` |
| `P, NP and ETH from Genesis` | §2–§7 | Step-bounded reach in NP; tag/coloring NP-complete for `b≥2`; frustration index = `|E| - MaxCut`; `Φ₁` over `ℚ` is LP; ETH refutation reported. | Finite rule lists, unary `t`. | `P≠NP` open; sign problem hard at `ℤ/2`; ETH unchecked. | `complexity_checks.py` | Prose + Imported checks | Karp, Cook–Levin | ETH refutation is `REPORTED`, not premise | `DER-191`–`DER-193` |
| `From U0 to Computation` (v0.9/v0.10) | §1–§9 | 7-rung staircase from `U0` to quantum; 8-domain census; Lean/Python metrics; external receipts. | Lean 4.33.0, `[propext, Quot.sound]`, zero `Classical.choice`. | `87` modules, `2,461` theorems (self-reported). | `FromU0ToComputation.*` | REPORTED (self-reported metrics) | — | None | N/A |
| `Live External Inspection Receipt` | — | `pequalnp.com` live; `brilliant-hq/pequalnp-proofs` Apache-2.0, Lean 4.36.0. | — | `P vs NP` still open. | GitHub API reads | REPORTED (observation only) | — | None | N/A |
| `External Search and Provenance Receipt` | — | No Perplexity AI `P=NP` artifact found (`Q1`–`Q13`). | Web search only. | Absence of evidence ≠ evidence of absence. | `search_web` | REPORTED | — | None | N/A |
| `GEMINI CARBON HIGH` | 5 points | Plain-language summaries of computation, quantum, irreducibility, Chalmers bridge. | — | — | — | Summary | None | None | N/A |

**Note on v0 vs v1:** The corpus contains two long review-like documents. I designate:
- **v0_review.md** = the workspace manuscript beginning "# From U0 to Computation: Types, Rewriting..." (census-heavy, includes Lean metrics, ETH receipts, 8-domain audit).
- **v1_review.md** = the foundational document beginning "# What Precedes U0?" plus its continuations ("What breaks U0", "What immediately follows U0").

Differences: v0 is broad and survey-oriented; v1 is narrow and foundational. Material in v0 absent from v1: eight-domain audit, Lean theorem counts, cyclotomic QFT gate compilations, external ETH/perplexity receipts, sparse `#P` compiler, Baker–Gill–Solovay relativization. Material in v1 absent from v0: the explicit three-state latch derivation as the primary next structure, the WIR/U0 ordering argument (v0 asserts it but v1 attacks and refines it), and the "inscription is not U0" refusal.

---

## B. Differences Between v0_review.md and v1_review.md

| Dimension | v0_review.md | v1_review.md |
|---|---|---|
| Scope | 7-rung road from `U0` through quantum computation | Foundational: what precedes/breaks/follows `U0` |
| Central claim | Structural traceability via Lean census | $U0$ cannot select a pole; minimal irreversible extension is 3-state latch |
| Treatment of `P` vs `NP` | `OWE-51` open, tracked in ledger | Not addressed |
| Treatment of WIR vs `U0` | Asserts WIR does not precede `U0` | Attacks this; defines A–H structure map |
| Lean claims | 87 modules, 2,461 theorems (self-reported) | No Lean claims |
| External receipts | Perplexity, pequalnp, ETH preprints | None |

---

## C. Missing Mathematical Results from Original Sources

1. **Pushdown automata / context-free grammars**: Not formalized; only finite `Reach`/`DFA`.
2. **General Rice's theorem**: Only `DiagonalHalting` diagonalization.
3. **`IP = PSPACE`, `PCP`, `ZKP`, `BPP/RP/ZPP`**: Domain 8 marked `MISSING`.
4. **Distributed consensus / FLP obstruction**: Not addressed.
5. **Continuous Landauer thermodynamics** ($k_B T \ln 2$): Only finite combinatorial bounds.
6. **Infinite Ruliad geometry / emergent spacetime**: `IMG-02` open.
7. **General-$n$ recursive QFT gate synthesis**: Only $n=1,2,3$ compilations.
8. **Continued-fraction Shor post-processing**: Not present.
9. **Uniform polynomial-size `BQP` closure**: `OWE-60` open beyond finite slices.
10. **Non-read-once scalar `SupportDeriv`/`CountDeriv` expander lower bounds**: Only read-once slice.

---

## D. Corrections to MTC001–MTC014

### MTC001: Inscription is not `U0`

**Correction:** The inscription `<>` is a literal token/byte sequence (`3C 3E`). `U0` is a mathematical structure: a carrier $H$ with a free involution. The file `U0 to a Bit` explicitly refuses the identification. `inscription_underdetermines_floor` shows no `String → Bool` classifier can decide `Ends X` from the token alone. **OWE-05 remains OPEN** unless a constructive bridge from token to carrier is supplied.

**Countermodel:** The same bytes `3C 3E` can be interpreted as:
- A two-ended carrier (`Bool` with `not`), or
- A singleton carrier (`Unit` with trivial structure).

Both are consistent with the inscription; the inscription pays nothing for the carrier.

### MTC002: WIR and `U0` — Attack on "WIR does not precede `U0`"

Define the hierarchy:

| Label | Structure | Notes |
|---|---|---|
| **A** | Bare relation $R \subseteq X \times X$ | No axioms |
| **B** | Irreflexive relation: $\forall x,\; \neg R(x,x)$ | Excludes singletons |
| **C** | Existentially witnessed irreflexive: $\exists a\,\exists b\;(R(a,b) \land a \neq b)$ | Propositional existence |
| **D** | Pointed witnessed irreflexive: $(X,R,a,b,w)$ with $w : R(a,b)$ | Names required; selection |
| **E** | Symmetric irreflexive covering: $R$ symmetric, $\forall x\,\exists y\; R(x,y)$ | Quotient of D by forgetting names |
| **F** | Free involution: $s^2 = id,\; s(x) \neq x$ | Operation, not just relation |
| **G** | Single-orbit free involution: $\forall x,\; x=a \lor x=s(a)$ | `U0` core |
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
- **C does not imply D:** From $\exists a\,\exists b\; R(a,b)$ one cannot extract names $a,b$ without choice/constructive witness.
- **E does not imply F:** On a 3-element set, the complete irreflexive symmetric relation is covering but not a free involution (no fixed-point-free involution on odd cardinality).
- **G does not imply H:** `no_invariant_selection`: no canonical basepoint from `U0` alone.

**Conclusion:** WIR (C/D) does not strictly precede `U0` (G). They are related by forgetting/adding structure. `U0` adds the involution operation and orbit constraint; WIR adds named points. The correct ordering is: **B is primitive; G and D are two priced resolutions of B**. Neither is absolutely foundational.

### MTC003: Prop vs Type

**Correction:** `Nonempty` (Prop) and `Exists` (data) are not interchangeable for computation. `Ends.ofLabel` requires `DecidableEq X`; this is a decision procedure, not a free selection. `BinarySelection` and `UniqueChoice` are choice principles, not theorems of the bare structure.

**Least sufficient data for executable equivalence with `Bool`:** A `DecidableEq` instance on the two-element carrier plus a named basepoint. Without `DecidableEq`, the equivalence exists propositionally but is not executable.

**Noncanonical existence vs equivariant canonical equivalence:** `ncodeEquivNat` gives a noncanonical equivalence; no equivariant canonical equivalence exists without breaking swap symmetry (`no_invariant_selection`).

### MTC004: Generalize U0 irreversibility

**Theorem MTC015 (Equivariant endomorphism of transitive finite G-set):** Let $G$ act transitively on a finite nonempty set $X$. Every $G$-equivariant endomorphism $f : X \to X$ is bijective.

*Proof sketch:* Fix $x_0 \in X$. For any $y \in X$, transitivity gives $g \in G$ with $g \cdot x_0 = y$. Equivariance: $f(y) = f(g \cdot x_0) = g \cdot f(x_0)$. Hence $f(X) = G \cdot f(x_0) = X$ (orbit of $f(x_0)$ is all of $X$ by transitivity). So $f$ is surjective. Finite + surjective ⇒ bijective ⇒ invertible.

**Infinite transitive actions:** The theorem fails. Example: $G = \mathbb{Z}$ acting on $X = \mathbb{Z}$ by translation is transitive. The map $f(n) = 2n$ is not equivariant under translation, but consider $G$ acting on $X = G/H$ where $H$ has a proper subgroup conjugate into itself; equivariant maps correspond to double cosets and can be non-injective. Simpler counterexample: $X = \mathbb{N}$ with $G = \{e\}$ is not transitive. A valid infinite counterexample requires more care; the finite proof uses finiteness crucially.

**Finite $G$-sets with multiple orbits:** Equivariant maps between orbits exist iff the target orbit is a quotient of the source orbit (stabilizer inclusion). A non-injective equivariant endomorphism exists iff there are at least two orbits and the map collapses one orbit into another, or maps within an orbit non-injectively (impossible for transitive actions, possible across orbits).

**Minimal extensions admitting non-injective equivariant endomorphism:** The three-state unordered-pair construction: $G = \mathbb{Z}/2$ acts on $M = \{E, D, \mu\}$ by swapping $E \leftrightarrow D$ and fixing $\mu$. Two orbits: $\{E,D\}$ and $\{\mu\}$. The map $T : M \to M$, $T(c) = \mu$ for all $c$, is $G$-equivariant and non-injective.

**Distinctions:** Symmetry breaking (add asymmetric data) vs symmetry-preserving extension (enlarge carrier, keep action) vs reversible update vs irreversible update vs selection vs fixed-point construction. Admitting an update does not make it execute.

### MTC005: Historical records — latch factorization

The latch $E \to D \to D$ has two histories with identical final state $D$ and different event counts:
- History 1: start at $E$, apply $T$ once → $D$.
- History 2: start at $D$, apply $T$ zero (or one) times → $D$.

**Factorization criterion:** A historical demand $H$ factors through a terminal-state report $T : \mathrm{Hist} \to \mathrm{State}$ iff $H$ is constant on every fiber of $T$: $T(h_1) = T(h_2) \implies H(h_1) = H(h_2)$.

**Least information to establish:**
- At least one event occurred: initial state $E$ known and final state $D \neq E$.
- Exactly one event occurred: initial $E$, final $D$, and deterministic transition (no alternative paths).
- A particular event occurred: full labeled history required.
- Event $e_1$ before $e_2$: temporal ordering / timestamps / causal structure required.

**Connection:** This is the Projection Obstruction. The observer fiber law: an observer seeing only the terminal state cannot distinguish histories in the same fiber. Historical demands that vary within fibers are unfactorable.

---

## E. New Exact Mathematical Theorems (numbered from MTC015)

**MTC015.** (Proved above.) Equivariant endomorphism of transitive finite G-set is bijective.

**MTC016 (General reversible fiber dilation).** Let $f : X \to Y$ be a function between finite sets. An injective map $F : X \to Y \times S$ with $\pi_1 \circ F = f$ exists iff $|S| \geq \max_{y \in Y} |f^{-1}(y)|$. The minimum auxiliary cardinality is exactly $\max_y |f^{-1}(y)|$. Empty carrier: if $X = \emptyset$, $\min |S| = 0$ (vacuous). Binary-width version: $\lceil \log_2(\max_y |f^{-1}(y)|) \rceil$ bits suffice and are necessary.

*Proof:* Necessity: for each $y$, the fiber $f^{-1}(y)$ must inject into $\{y\} \times S$, so $|S| \geq |f^{-1}(y)|$. Sufficiency: index each fiber injectively into $S$; define $F(x) = (f(x), \mathrm{index}(x))$.

**MTC017 (Boundary pushforward laws and cancellation).** Let $q : X \to Y$ between finite sets, weights in commutative additive monoid $M$. Define $(q_* w)(y) = \sum_{q(x)=y} w(x)$. Then $(id_*)w = w$ and $(r \circ q)_* w = r_*(q_* w)$ (using commutativity to reorder fibre sums). If $M$ is zero-sum-free ($a+b=0 \implies a=b=0$), then $\mathrm{supp}(q_*w) \subseteq q(\mathrm{supp}\,w)$ with equality iff no fibre contains cancelling weights. Smallest cancellation counterexample: $X = \{x_1,x_2\}$, $Y = \{y\}$, $q(x_1)=q(x_2)=y$, $M = \mathbb{Z}$, $w(x_1)=1,\; w(x_2)=-1$. Then $(q_*w)(y)=0$ but both weights are nonzero.

**MTC018 (Exact Rule 90 query complexity).** On the integer line, Rule 90 gives $x_i(t) = \bigoplus_{j:\; \binom{t}{j} \text{ odd}} x_{i-t+2j}(0)$. By Lucas' theorem, $\binom{t}{j}$ is odd iff the 1-bits of $j$ are a subset of those of $t$. Hence the number of essential input cells is $Q(t) = 2^{\operatorname{popcount}(t)}$. Lower bound: an adversary answering fewer than $Q(t)$ queries leaves an essential cell unqueried; flipping it changes the output but not the transcript. Hence $Q(t)$ is exact for deterministic individual-cell oracle queries. Finite cyclic configurations may have coinciding offsets mod $n$ causing cancellation (XOR of a cell with itself is 0), reducing the count; the infinite-line formula does not transfer without checking collisions.

**MTC019 (Presentation invariance preserves coarse classes, not fine-grained cost).** The invertible transformation $T(x_1,\dots,x_n) = (x_1 \oplus \cdots \oplus x_n,\; x_2,\;\dots,\; x_n)$ is computable in polynomial time with a polynomial-time inverse. It preserves computability, polynomial-time decidability, and NP membership under faithful translation. It does **not** preserve query complexity or sublinear prediction cost: predicting $x_1(t)$ in the transformed presentation may require querying all $n$ inputs whereas in the original it required one.

**MTC020 (Finite Fourier orthogonality — weakest assumptions).** Let $R$ be a commutative ring and $\zeta \in R$ an $N$-th root of unity such that $1 - \zeta^m$ is not a zero-divisor for $0 < m < N$ (`prim_cancel`). Define $F_{jk} = \zeta^{jk}$. Then $(F^\dagger F)_{kl} = \sum_{j=0}^{N-1} \zeta^{j(l-k)}$, which equals $N$ if $k=l$ and $0$ otherwise. Hence $F^\dagger F = N\cdot I$. Normalized unitarity requires $N$ invertible in $R$ and a choice of $\sqrt{N}$; neither follows from orthogonality alone.

**MTC021 (Frustration index = MaxCut).** For the all-negative signing $x = \mathbf{1}$ on graph $G=(V,E)$, switching at $s \subseteq V$ makes edge $uv$ negative iff $s_u = s_v$. Hence the number of negative edges after switching is $|E| - |\delta(s)|$. Minimizing over $s$: $\Phi_1(\mathbf{1}) = |E| - \mathrm{MaxCut}(G)$. NP-hard by Karp's MaxCut reduction.

**MTC022 (Historical latch factorization).** For the latch $E \to D \to D$, any demand $H$ on histories factors through the terminal-state report iff $H$ is constant on the fiber $\{h : \mathrm{final}(h) = D\}$. The demand "at least one event occurred" does **not** factor (distinguishes $E \xrightarrow{T} D$ from $D \xrightarrow{\mathrm{id}} D$). The demand "final state is $D$" does factor.

**MTC023 (Inscription underdetermination — OWE-05 open).** No constructive bridge from the literal inscription `<>` (or bytes `3C 3E`) to the carrier $H$ of $U0$ is established. `TwoPointCarrier X` is a supplied proposition, not derived from the token. `inscription_underdetermines_floor` refutes any classifier deciding `Ends X` from the token alone.

**MTC024 (WIR/U0 structure map).** The maps between A–H are summarized above. No absolute foundational precedence holds between WIR and `U0`; the primitive stratum is bare irreflexivity (B), and G/D are two priced resolutions.

---

## F. Finite Countermodels

| Countermodel | Violates | Details |
|---|---|---|
| `Unit` vs `Bool` on bytes `3C 3E` | Inscription determines carrier | Same token, two carriers |
| Empty relation on 2-element set | B → C (irreflexive ⇒ witnessed pair) | Irreflexive, no related pair |
| Complete irreflexive symmetric relation on 3-element set | E → F (symmetric covering ⇒ free involution) | No fixed-point-free involution on odd set |
| `no_invariant_selection` on `Bool` | G → H (orbit ⇒ named basepoint) | `swap` has no fixed point; no invariant pick |
| Boundary pushforward $+1 + (-1) = 0$ on $\mathbb{Z}$ | Zero-sum-free ⇒ support equality | Fibre sum cancels; support pushforward would be `true` |
| Ordered path `[0,1,2]` vs `[0,2,1]` | Ordered list grouping commutes | Non-commutative concatenation |
| Three-state latch $T(c)=\mu$ | Equivariant endomorphisms are invertible | Non-transitive $G$-set; $T$ non-injective but equivariant |
| Transformation $T(\mathbf{x}) = (\bigoplus x_i, x_2, \dots)$ | Presentation invariance preserves query cost | Invertible poly-time; changes query complexity |
| Rule 90 on $\mathbb{Z}/n\mathbb{Z}$ with collisions | Infinite-line query count transfers | Offsets coincide mod $n$; XOR cancellation reduces reads |

---

## G. Minimal Candidate Generating Family

| Generator | Symbol | Reconstructs |
|---|---|---|
| Equivariant transformation | $G$ | MTC015 (transitive G-set bijectivity), U0 non-selection, latch equivariance |
| Fiber factorization | $F$ | MTC016 (min auxiliary dilation), Landauer $2^k \le s$, reversible sink bounds |
| Finite reachability | $R$ | MTC007 (bounded vs unbounded reach), TM0 simulation, decidability |
| Composition & contextual equivalence | $C$ | Multiway rewriting, Mazurkiewicz traces, causal invariance |
| Injective dilation | $D$ | MTC016 (same as F), erasure theorems as corollaries |
| Commutative-monoid pushforward | $P$ | MTC017 (boundary pushforward), Boolean Shadow, quantum interference |
| Positive vs signed aggregation | $S$ | MTC017 (cancellation), MTC021 (frustration), QFT interference |
| Exact finite Fourier orthogonality | $T$ | MTC020 (cyclotomic QFT core), Parseval, period-comb |
| Resource-relative simulation | $\rho$ | MTC008 (Rule 90 query cost), clocked time hierarchy |
| Obstruction-driven extension | $O$ | MTC004/MTC005 (latch, symmetry-preserving extension) |

**Justification:** Every retained finite result in the corpus is a specialization of one or more of these generators. A shared type signature alone is insufficient; each generator above is paired with at least one actual theorem transfer (listed).

---

## H. Derivation Map from Generators to Retained Results

```
G  ──┐
     ├──► MTC015: transitive G-set endomorphism bijective
     ├──► U0: no invariant selection (no_invariant_selection)
     └──► Latch: T equivariant on 3-state non-transitive G-set

F  ──┐
     ├──► MTC016: min |S| = max fiber size
     ├──► Landauer: 2^k ≤ s (uniform fiber special case)
     └──► Reversible sink: general_reversible_sink_exact_min

R  ──┐
     ├──► MTC007: bounded reach decidable; unbounded halting undecidable
     ├──► TM0 simulation: COMP-C5–C7
     └──► Bounded reach in NP: Proposition 2.1

C  ──┐
     ├──► Multiway causal invariance: strip_lemma_history
     ├──► HistoryEqv quotient vs MPath schedules
     └──► Trace equivalence vs endpoint equality

P  ──┐
     ├──► MTC017: pushforward laws; cancellation counterexample
     ├──► Boolean Shadow Theorem: countDeriv_shadow_eval
     └──► BoundaryProjectionBridge: CommAddMonoid targets

S  ──┐
     ├──► MTC017: +1 + (-1) = 0 breaks support
     ├──► MTC021: Φ₁ = |E| − MaxCut
     └──► QFT interference: signed path cancellation

T  ──┐
     ├──► MTC020: F†F = NI over cyclotomic rings
     ├──► QFT n=1,2,3 compilations
     └──► Parseval scaling, period-comb peaks

ρ  ──┐
     ├──► MTC018: Rule 90 Q(t) = 2^popcount(t)
     └──► Clocked time hierarchy: time_hierarchy_separation

O  ──┐
     ├──► MTC005: latch factorization criterion
     ├──► MTC004: symmetry-preserving extension (3-state)
     └──► WIR/U0: two priced resolutions of B
```

---

## I. Dependency-Ordered Lean Extraction Plan

1. `EquivariantTransitiveBijective` — depends on `Finite`, `MulAction`, `Transitive`. No Mathlib beyond `Fintype`.
2. `FiberDilationMin` — depends on `Fintype`, `Finset.fiber`, `card`. No Mathlib beyond finite sets.
3. `PushforwardCommAddMonoid` — depends on `AddCommMonoid`, `Finset.filter`, `DecidableEq`.
4. `PushforwardCancellationCounterexample` — concrete `ℤ` weights on 2-element fibre.
5. `OrderedPathNoncommute` — concrete `List` on `[0,1,2]`.
6. `Rule90LucasQueryBound` — depends on `Nat.popcount`, `Nat.choose`, Lucas' theorem (finite check; infinite-line lower bound is adversarial argument).
7. `PresentationInvarianceCounterexample` — the XOR transformation on `Fin n`.
8. `FiniteFourierOrthogonality` — depends on `CyclotomicRing`, `prim_cancel`, `geom_sum_omega_zero`.
9. `FrustrationMaxCutIdentity` — graph incidence, switching, MaxCut (imported NP-hardness).
10. `LatchFactorizationCriterion` — histories as lists, terminal-state projection.

**Ordering:** 1 → 2 → 3 → 4 → 5 → 8 → 7 → 6 → 9 → 10. (Fourier needs cyclotomic before QFT; Rule 90 needs Lucas before query bound.)

**Axiom footprint target:** `[propext, Quot.sound]` only; zero `Classical.choice`, zero `sorryAx`, zero Mathlib for the core. Mathlib only where imported (MaxCut NP-hardness, Kleene).

---

## J. Lean Definitions and Proofs for Strongest Finite Results

### J.1 MTC015: Equivariant endomorphism of transitive finite G-set

```lean
theorem equivariant_endomorphism_bijective
  {G : Type*} [Group G] {X : Type*} [MulAction G X] [Fintype X]
  (htrans : Transitive (SMul.gsmul G X))
  (f : X → X)
  (heq : ∀ (g : G) (x : X), f (g • x) = g • f x)
  : Bijective f :=
  by
  have h_surj : Surjective f := by
    -- Pick any basepoint x₀. For any y, transitivity gives g with g • x₀ = y.
    -- Then f(y) = g • f(x₀), so f hits the whole orbit of f(x₀), which is X.
    have h₁ : ∀ (y : X), y ∈ Set.range f := by
      intro y
      -- Obtain g such that g • x₀ = y using transitivity.
      have h₂ : ∃ (g : G), g • (Classical.arbitrary X) = y := by sorry
      -- This sketch uses Classical.arbitrary as a placeholder; a choice-free
      -- version needs a DecidableEq or explicit enumeration of the finite set.
      sorry
    exact h₁
  -- Finite + surjective ⇒ bijective.
  exact ⟨h_surj, by
    apply Fintype.surjective_iff_bijective.mp
    exact h_surj
  ⟩
```

*Status:* Uncompiled. The `sorry` marks where a choice-free transitivity witness is needed on a finite type (can be replaced by `Finset` enumeration).

### J.2 MTC016: General fiber dilation

```lean
theorem min_aux_cardinality
  {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
  : ∃ (S : Type*) [Fintype S], (F : X → Y × S),
      Function.Injective F ∧ (∀ x, (F x).1 = f x) ∧
      Fintype.card S = (Finset.biUnion (Finset.univ : Finset Y) (fun y => Finset.fiber f y)).card.max (by sorry) :=
  by sorry
```

*Simpler statement:* `∃ S, |S| = max_y |f⁻¹(y)| ∃ F : X → Y × S injective with π₁ ∘ F = f.`

*Status:* Uncompiled sketch.

### J.3 MTC017: Boundary pushforward

```lean
def pushforward {M : Type*} [AddCommMonoid M] {X Y : Type*}
  [Fintype X] [DecidableEq Y] (q : X → Y) (w : X → M) (y : Y) : M :=
  Finset.sum (Finset.filter (fun x => q x = y) Finset.univ) (fun x => w x)

theorem pushforward_comp {M : Type*} [AddCommMonoid M] {X Y Z : Type*}
  [Fintype X] [Fintype Y] [DecidableEq Z]
  {q : X → Y} {r : Y → Z} {w : X → M} (z : Z) :
  pushforward (r ∘ q) w z = pushforward r (pushforward q w) z :=
  by sorry  -- requires add_comm to reorder fibre sums

example : False := by
  -- Cancellation counterexample: X={x1,x2}, Y={y}, q both to y, M=ℤ, w(x1)=1, w(x2)=-1
  -- Then pushforward q w y = 0 but both weights nonzero.
  sorry
```

*Status:* Uncompiled sketch.

---

## K. Updated Antibody Register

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

---

## L. Updated Open-Obligation Register

| ID | Obligation | Status | Notes |
|---|---|---|---|
| OWE-05 | Inscription → carrier bridge | OPEN | No constructive bridge supplied; `inscription_underdetermines_floor` |
| OWE-42 | WIR/U0 ordering resolved | RESOLVED | Neither precedes; both are resolutions of B |
| OWE-51 | P vs NP | OPEN | Clay problem; all model-relative claims restricted |
| OWE-52 | Cook–Levin beyond LocalTableau | IMPORTED | Not re-proven here |
| OWE-53 | Karp NP-completeness | IMPORTED | Not re-proven here |
| OWE-54 | TM cost model laws | DISCHARGED | `StandardTapeClasses`, `DER-16233` |
| OWE-56 | Unbounded fresh-mark supply | SUPPLIED_HOST_TERMS | Not endogenous |
| OWE-57 | Output decoding for TM0 | OPEN | Host terms only |
| OWE-60 | Uniform BQP closure | OPEN | Beyond finite `RationalCircuitError` |
| OWE-61 | Complex trace-distance | OPEN | External TFQM |
| OWE-4264 | Authorization packet custody | OPEN | Lean-discharge gate pending |
| Conj 4.5 | Φ₁ over ℤ/p NP-hard | OPEN | Only p=2 on graphs proved |
| Conj 7.1 | Shortcut transport invariance | OPEN | Needs quantitative transport obligation |
| TFQ-2616 | Fault-tolerance threshold | OPEN | |
| TFQ-2617 | NP vs BQP | OPEN | |

---

## M. Document Retirement Ledger

| Source | Unique content | Duplicated | Incorrect | Speculative | Provenance needed | Open obligations | Destination (manuscript) | Destination (Lean) | Retirement safe? |
|---|---|---|---|---|---|---|---|---|---|
| `CHATGPT vs JEREMY` | Dialogue framing | No | None | None | No | None | Absorb intro | — | YES |
| `glm5.3flash` / `nemotron` | Classical comp def | Yes (both same) | None | None | No | None | Absorb §2 | — | YES (keep one) |
| `Kimi K3.1 Pro` | U0 predecessor | Partial | "U0 cannot select pole" correct | None | No | None | Absorb §2 | — | YES |
| `Integration plan` | Editorial plan | No | None | None | Yes (paths) | None | Archive | — | NO (provenance) |
| `Computation in Finite Models` | Rewriting/TM, fault tolerance, authorization | Partial | "Unconditional undecidability" overclaim | None | Yes (Lean decls) | OWE-57 | Absorb §2 | `Genesis*.lean` | NO (Lean decls needed) |
| `P, NP and ETH from Genesis` | Frustration, MaxCut, ETH report | Partial | ETH refutation treated as premise in places | Yes (ETH) | No | OWE-51 | Absorb §3–4 | — | NO (ETH quarantined) |
| `From U0 to Computation` (v0) | Census, 8-domain audit, external receipts | Partial | Self-reported theorem counts | Yes (receipts) | Yes | OWE-51, OWE-4264 | Absorb audit | `FromU0ToComputation.*` | NO (metrics unverified) |
| `What Precedes U0?` (v1) | WIR/U0, latch, minimal extension | No | None | None | No | OWE-05 | Core foundation | — | YES |
| `U0 to a Bit` | Inscription ≠ U0 | No | None | None | Yes | OWE-05 | Core foundation | — | NO (OWE-05) |
| `GEMINI CARBON HIGH` | Plain summaries | Yes (duplicates v0/v1 claims) | None | None | No | None | Absorb | — | YES |
| `Live External Inspection` | pequalnp.com observation | No | None | None | Yes | None | Absorb | — | YES |
| `External Search Receipt` | Perplexity negative search | No | Absence of evidence ≠ evidence | None | Yes | None | Absorb | — | YES |

**Disposition key:** KEEP = retain as-is; ABSORB = fold into manuscript; GENERALIZE = elevate to generator; CORRECT = fix and retain; QUARANTINE = isolate unverified; ARCHIVE = preserve but not in main text; RETIRE = safe to discard.

**No file is marked RETIRE while unique content or provenance remains unpreserved.**

---

## N. Proposed Table of Contents for Final Consolidated Manuscript

1. **Introduction**: Scope, governing operations (remove obstruction / build structure), status discipline.
2. **Foundations: From Inscription to `U0`**
   - 2.1 The inscription `<>` is not `U0` (MTC023, OWE-05 open)
   - 2.2 The WIR/U0 structure map (A–H) (MTC024)
   - 2.3 Prop vs Type: `Nonempty`, `DecidableEq`, selection (MTC003)
3. **The Minimal Extension: Symmetry-Preserving Irreversibility**
   - 3.1 No pole selection from `U0` (`no_invariant_selection`)
   - 3.2 Equivariant endomorphisms of transitive finite G-sets (MTC015)
   - 3.3 The three-state latch: `E → D → D` (MTC004 special case)
   - 3.4 Historical factorization criterion (MTC022)
4. **Computation as Transition Structure**
   - 4.1 State, transformation, rule, transition, execution, history, schedule, observation, resource, termination (MTC006)
   - 4.2 Irreversibility is not necessary for computation
   - 4.3 Programmable computation requirements
5. **Reachability: Bounded vs Unbounded**
   - 5.1 Finite alphabet, rule list, bounded reach decidability (MTC007)
   - 5.2 Countermodel: reachable only after leaving bound
   - 5.3 Closed-region negative certificate; TM0 simulation audit
6. **Complexity: Presentations, Tags, and Signs**
   - 6.1 Presentation invariance preserves P/NP, not query cost (MTC019)
   - 6.2 One-bit tag = bipartiteness; b≥2-bit tag = coloring NP-complete
   - 6.3 Signed graph switching; frustration index = |E| − MaxCut (MTC021)
   - 6.4 Φ₁ over ℚ is LP; over ℤ/2 is NP-hard; Conj 4.5 open
7. **Quantum Algebra Without Pre-Assumed Continuum**
   - 7.1 Scaled vs normalized unitarity (MTC012)
   - 7.2 Finite Fourier orthogonality: weakest assumptions (MTC020)
   - 7.3 QFT n=1,2,3 as instances; general-n synthesis open
   - 7.4 Signed cancellation ≠ quantum computation
8. **Boundary Pushforward and Aggregation**
   - 8.1 Commutative-monoid pushforward laws (MTC017)
   - 8.2 Cancellation counterexample; support vs multiplicity
   - 8.3 Ordered path accumulation vs commutative pushforward
   - 8.4 Boolean Shadow Theorem; quantum interference
9. **Reversible Dilation and Erasure**
   - 9.1 General fiber dilation: min |S| = max fiber (MTC016)
   - 9.2 Landauer bound as uniform-fiber corollary
   - 9.3 Demand-relative retention; observer adequacy
10. **Cellular Automata and Irreducibility**
    - 10.1 Rule 90 exact query complexity: Q(t) = 2^popcount(t) (MTC018)
    - 10.2 Finite cyclic collisions; non-additivity of Rules 30/110
    - 10.3 Clocked time hierarchy; Conjecture 7.1 open
11. **Claim Ledger, Antibodies, and Open Obligations**
    - Consolidated ledger (MTC015–MTC024 + inherited claims)
    - Antibody register (K)
    - Open-obligation register (L)
12. **References** (only cited works actually used)

---

## O. Five Most Important Unresolved Mathematical Questions

1. **OWE-05:** Is there a constructive bridge from the literal inscription `<>` to the carrier of `U0`, or is the inscription permanently underdetermined?
2. **OWE-51:** Does $\mathsf{P} = \mathsf{NP}$ for deterministic Turing machines? (No result in the corpus addresses this directly.)
3. **Conjecture 7.1:** Is $o(t)$ shortcut cost invariant under polynomial-time-faithful presentation changes, or does the quantitative transport obligation fail?
4. **Non-read-once scalar lower bounds:** Do `SupportDeriv`/`CountDeriv` refutations on UNSAT expander assemblies admit Ben-Sasson–Wigderson-style width-to-size super-polynomial lower bounds without the read-once restriction?
5. **General-$n$ QFT synthesis:** Does the cyclotomic orthogonality theorem (MTC020) extend to a verified recursive gate-circuit compilation for arbitrary $n$, or does matrix orthogonality alone insufficiently establish circuit complexity?

---

## P. The Single Strongest Next Research Question

**Can the general fiber dilation theorem (MTC016) be unified with the commutative-monoid boundary pushforward (MTC017) into a single exact theorem that characterizes both reversible erasure cost and signed/cancellation-aware counting cost as instances of one fiber-theoretic principle?**

This question is strongest because it would collapse three currently independent threads—Landauer erasure bounds, `#P` counting symmetry (`pinned = #F`, `unpinned = 2·#F`), and quantum interference cancellation—into one generator, directly serving the "mathematical compression" mandate of MTC020. A positive answer would reduce the generating family from 10 generators to roughly 5; a negative answer would establish a sharp boundary between injective-dilation cost and aggregation cost that no existing result in the corpus has identified.

---

**End of audit.** No final consolidated manuscript (`mark_to_computation.md`) is produced here, per the instruction to defer that step. The Lean extraction plan (Section I) and uncompiled proof sketches (Section J) are the deliverable for the associated `MarkToComputation.lean` effort.