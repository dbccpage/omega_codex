# Witnessed-Difference Erasure: Boundary Relations, Local Replacement Obstructions, Matchgate Crossings, Oracle-Tape Relativization, Explicit Expanders, and `CountDeriv` Lower Bounds Around `OWE-51`

**Authoring workspace:** `experiments/computation/witnessed_difference_erasure/`  
**Pinned base revision:** synced with `origin/main` (`04dd962fe` `OWE-54`/`OWE-62` discharge state + `93df4d886` `DER-44985`; PR #526 revision `v0.4`)  
**Target obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)  
**Formal verification:** 13 core-only Lean 4.33.0 modules (`330` public theorems, `68` with zero axioms `[]`, zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all axioms within `[propext, Quot.sound]`), exact integer Python replays (`erasure_census.py`, `check_526.py`, `check_gambit.py`), and offline Rust + explicit Lean 4.35.0 formal replay verification (`tfqm_auth_incompleteness`, `32/32` tests, `auth_incompleteness_replay --formal-replay` `PASS`).

---

## Abstract

In a setting built from self-witnessed differences, a certificate is a witnessed second end: an accepted pair `(x, y)` settles a positive case directly, while a presentation exposing only `x` asks whether an admissible calculation can decide if `x` has any compatible second end, describing the same relational structure without a global clock or a store of unrealized candidates. For a declared calculus, P equals NP precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost (`pequalsnp_iff_second_end_erasure`, `0` axioms `[]`), posing the concrete question: *which local maps preserve decidability at polynomial cost after erasure?*

Holding a two-pole readout fixed (`Bool`), retaining a single witness bit per 3-occurrence report reduces global compatibility to graph bipartiteness ($\mathbb{Z}/2$ gauge balance), whereas erasing that single bit yields Monotone Not-All-Equal 3-SAT (`AllMixed`). Starting from an author-supplied seed formalizing the punctured Fano plane's forced-agreement compression (`×5` interior multiplicity) and incorporating all PR #526 review corrections, companion witnesses, `DER-44985` second-end erasure & run-charge separation, and all four `v0.3` follow-up tests, we develop thirteen core-only Lean 4.33.0 slices (`DER-44977`–`DER-44989`) around `OWE-51`:

1. **Single-Bit Erasure Threshold and Machine Reduction (`DER-44977`):** Formalizes the witness-erasure identity, arbitrary-context `×5` counting compression on boundary-agreeing ambient assignments for punctured Fano patches, equivalence between 1-bit witness retention and `TagColouring` (`DER-192`) / `SignedGraphBalance` (`DER-155`), and an end-to-end reduction from clocked nondeterministic `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets` (`DER-16210`) to pure monotone 3-occurrence `AllMixed` reports of length `22 * nClauses` using a 7-report linear punctured-Fano negation gadget.
2. **Exact Classification of Boundary Relations (`DER-44978`):** Establishes that a finite $k$-ary Boolean relation is boundary-realizable by a finite monotone 3-occurrence difference patch (`BoundaryRealized`, permitting repeated ports) if and only if it is invariant under global pole flip $b \mapsto \neg b$, alongside concrete multiplicity contrasts (5-vertex non-linear `EQ_2` with multiplicity `4`, and a 2-edge tree on 4 boundary ports with multiplicity histogram `0:2, 1:10, 2:4`) and the baseline 16-mask ternary census (`9` linear, `7` non-linear).
3. **Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`):** Exhibits Fano-free unsatisfiable linear 3-hypergraphs (`AG(2,3)` / $\mathrm{STS}(9)$, 9 vertices, 12 lines, in which every 7-vertex subset spans at most 5 lines); shows that deleting any two intersecting lines from `AG(2,3)` yields a strictly linear, Fano-free, **parsimonious (`×1`)** forced-equality patch with a unique interior realization `(a, !a, !a, a, !a, !a)` and exact arbitrary-context count preservation on boundary-agreeing ambient assignments; and establishes the **Hyperforest 3-Boundary Transparency Theorem** on **Boolean support** (`|B| = 4` is the exact threshold for excluding a boundary assignment on a non-edge boundary, whereas exact multiplicity already detects structure at `|B| = 2`).
4. **Pole-Flip Involution, Sign Cancellation, and Modular Blindness (`DER-44980`):** Connects global pole flip to `SignCancellation.involution_cancel` (`DER-12901`), establishes `totalCountHead = 2 * halfCount`, and exhibits finite countermodels showing blindness of mod-2 and mod-5 model counts to satisfiability.
5. **Cost-Model Independence (`DER-44981`):** Constructs a finite-AST adaptive bounded-query oracle algebra `OProg` with an explicit total coding and computable stage-diagonalizing oracle `diagOracle`, showing that `searchLang diagOracle` lies in `NP` but not `P` of `oModel diagOracle`. Paired with `PolyTimeClasses.fnModel_PEqualsNP` (`DER-191`), this shows that `PEqualsNP` is independent of the four abstract cost-model and pairing laws (`CostModel`, `PairLen`, `Projection`, `PairTransport`).
6. **Arbitrary-Arity Strictly Linear `×1` Parsimonious Patch Algebra (`DER-44982`, Track B Part 1):** Upgrades `DER-44978` to **strict 3-uniform linearity** and **exact `×1` parsimony** for **every** arity $k \in \mathbb{N}$ and decidable pole-flip-invariant $R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool}$ (`arbitrary_arity_linear_parsimonious`), using a deterministic 3-clause self-dual gate `relOr3` (`detGate_iff`) and an `ag23TenPatch` variable-chain compiler (`compileLinear`), plus mechanizing the 27-vertex, 30–34-triple strictly linear `×1` ternary census across all 16 masks (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`).
7. **Fano Dual-Interface Retraction, Matchgate Crossing Algebra, and Affine-Cover Lower Bound (`DER-44983`, Track B Part 2):** Mechanizes all 19 theorems of the Holographic Retraction Gambit (surviving-line cover, `3^m` three-rotation count, conditional fixed-target `PEqualsNP` equivalence over `PolyTimeClasses`, section coexisting with failed `LGGR.PrimitiveDifference.DeltaCongruent`, Walsh–Hadamard NAE table `[6, 0, -2, 0]`, 4-terminal Pfaffian residual `1250` and repair `X = F + 50P`), extends it with unit-wire crossing cancellation (`X_u ∘ X_u = I`, collapsing `4 -> 1` terms in every external linear closure), `k`-crossing single-wire fan collapse (`2^k -> 2` planar pinned terms), disjoint crossing closure contrast, and a full Lean mechanization of the exponential binary-affine-cover lower bound on the easy `m`-link NAE chain (`3^m ≤ sectors.length * 2^m`).
8. **Local-Replacement Cost Systems and Bounded-Degree Graph Reversal Defect Barrier (`DER-44984`, Track C + Reversal Barrier):** Formalizes two local-replacement systems (`SupportDeriv` vs. `CountDeriv`) with explicit `peakArity` and `totalEntries` costs, separating them on the single-edge fixture `NAE(0, 1, 2)` (flat `true` vs. `(1, 2, 2, 1)` at `peakArity = 3, totalEntries = 12`), lifting hyperforest 3-boundary transparency into `SupportDeriv` blindness (`supportDeriv_hyperforest_le3_trivial`), and exhibiting an explicit Fano refutation (`peakArity = 7, totalEntries = 599`); mechanizes all 5 `Review526.lean` witnesses, upgrades the all-length `t`-copy chain gluing argument to an inductive theorem for every `t : Nat` (`chain_reversal_peak_le_two`, peak `≤ 2`), and establishes the bounded-degree graph / expander reversal defect lower bound (`graph_expander_reversal_barrier`), instantiated on the 3-regular Petersen graph (`10` vertices, `15` edges, `150` reports, max occurrence degree `≤ 9`, exhaustive bisection `≥ 5` over all `1,024` cuts, forcing `≥ 5` simultaneous defects vs. the 15-block chain's `≤ 2`).
9. **Second-End Erasure Equivalence, Admitted-Grammar vs Run-Charge Separation, and Shared-First-End Two-Target Symmetry (`DER-44985`):** Checks directly from `InP`, `NP`, and `PEqualsNP` (`0` axioms `[]`) that `PEqualsNP` holds iff erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost (`pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`); qualifies `fnModel` constructively as host decidability `Nonempty (DecidablePred L)` (`0 Classical.choice`, retaining distinct occurrences and opposite answers); equips `OProg` + `diagOracle` with the **exact same output-length charge on every run** (`oOutLenModel diagOracle`) and same `tpair` to show `searchLang diagOracle ∈ NP \ P` (`1` oracle query when `y` is supplied), separating **(a) what a calculation may do (admitted grammar)** from **(b) what it pays for doing it (run charge)**; and establishes on `SmallestSharedFirstEnd` (`0` axioms `[]`) that a lift-recognizing section exists while **no deterministic section respects record-exchange symmetry `swap`**, giving the Fano gambit two distinct targets (recognizing lift existence vs returning a lift respecting declared changes of presentation), alongside syncing `lean4/Computation/PolyTimeClasses.lean` header comments to `main` (`04dd962fe`: `OWE-54` and `OWE-62` discharged via `StandardTapeClasses.lean` `p_iff`, `np_iff`, while `OWE-51` remains `OPEN`).
10. **Strictly 3-Uniform Linear Machine Compiler (`DER-44986`):** Closes the repeated-port linearity gap of `DER-44977` directly on `LocalTableau.Machine` (`DER-16200`) by compiling arbitrary CNF through three distinct reference wires `ref0, ref1, ref2` into distinct-variable signed NAE-3 (`cnfToDistinctSigned`) and then through `compileLinear` (`DER-44982`), over the exact finite tableau carrier `BoundedTableauVar w t` (`local_machine_to_strictly_linear_monotone`: strictly 3-uniform linear `StrictlyLinear`, equisatisfiable, polynomial in `(w, t)` at fixed tap arity `k`).
11. **Unbounded-Loop Oracle-Tape Baker–Gill–Solovay Separation (`DER-44987`):** Extends `StandardTapeClasses` (`DER-16233`) with an explicit write/clear/query oracle tape (`OracleP`, `OracleNP`, `OraclePEqualsNP`) conserving `StandardP`/`StandardNP` identically at the empty oracle (`oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`), constructs an explicit 20-state quadratic-time verifier placing `oracleSearchLang O ∈ OracleNP O`, and constructs a computable stage-diagonalizing oracle `bgsOracle` via total specification coding establishing `¬ OraclePEqualsNP bgsOracle` (`bgs_separating_oracle`, resolving `WDE-15`).
12. **Treewidth / Balanced-Cut and Exact-Integer Factor-Rank Lower Bounds on `CountDeriv` (`DER-44988`):** Establishes the `1/3–2/3` balanced-subtree separator bound for read-once `ContractionDeriv` (`contraction_lower_bound_of_balanced_boundary`), lifts bounded-degree `[n/16, 15n/16]` graph expansion via exhaustive interior connectivity of `ag23TenPatch` (`ag23Ten_interior_connected`, `graphAssembly_balanced_boundary_from_cut`), contrasts it with an explicit constant-arity chain upper bound (`chain_countDeriv_bounded_arity`: `peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`), and mechanizes exact `Int` Gaussian elimination (`int_linear_dep_of_lt`, `identity_factor_rank_ge`) to establish a `peakArity ≥ 2k`, `totalEntries ≥ 2^(2k)` lower bound on **general** `CountDeriv` (permitting arbitrary report reuse) computing `k`-wire parallel equality (`parallel_eq_countDeriv_ports_ge`).
13. **Explicit Infinite Constant-Degree Zig-Zag Expander Family (`DER-44989`):** Mechanizes an explicit infinite family `expanderG t` (`N_t = 37^{6 + 8t}`, fixed uniform degree `expanderD = 37⁴ = 1,874,161`, vertex incidence `≤ 3,748,322` independent of `t`, uniform `SpectralBound (expanderG t) 3 5`) 100% over `Int` via `rotSq`, `rotZigZag`, `𝔽_37`, and `𝔽_37[√2] = 𝔽_1369`, lifting `DER-44984`'s reversal defect barrier to `≥ 370,000 * N_t` (`infinite_bounded_degree_expander_reversal_barrier`) and instantiating `DER-44988`'s read-once `ContractionDeriv` barrier to `peakArity ≥ N_t / 43` and `totalEntries ≥ 2^(N_t / 43)` (`expander_contraction_lower_bound`).

Finally, a complete 42-file LF-SHA-256 reconciliation of `C:\.ana\authorization_an_incompleteness_theory` against `dag/derivations/29_computation/` confirms that all 11 external Lean files (79 theorems) are already accounted for in `DER-188`–`DER-190`, repairs the stale archive paths and missing `lean-toolchain` in `code/rust/src/auth_incompleteness/` (`32/32` offline tests passing), and records an explicit Lean 4.35.0 formal-replay receipt (`evidence/auth_incompleteness_formal_replay.json`). **`OWE-51` remains open.**

---

## 1. Witnessed-Difference Presentations and the Single-Bit Erasure Threshold (`DER-44977`)

### 1.1 Two Presentations of Second-End Erasure Without a Global Clock (`DER-44985`)

In the Witnessed Difference setting, **a certificate is a witnessed second end**. Rather than assuming an external clock or a store of unrealized candidates, compare two presentations of the same relational structure ($q = f \circ r$):

- **Paired presentation `(x, y)`:** An accepted pair `(x, y)` within the polynomial length bound `|y| ≤ c * (|x| + 1)^k` settles a positive case directly (`accepted_pair_settles_first_end`, `0` axioms `[]`).
- **First-end presentation `x` (`EraseRelSecondEnd`, `EraseSecondEnd`):** A presentation exposing only `x` asks whether an admissible calculation in the declared calculus can decide if `x` has any compatible second end.

Unfolding `InP`, `NP`, and `PEqualsNP` in `lean4/Computation/WitnessedOccurrenceCost.lean` checks directly with **`0` axioms (`[]`)** (`pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`):

> For a declared calculus, P equals NP precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost.

This zero-axiom equivalence holds in every declared `(CostModel, pair)` and isolates the concrete structural question investigated across Slices 1–13: **which local maps preserve decidability at polynomial cost after erasure?**

Holding a two-pole readout fixed (`Bool`, with unnamed poles `false` and `true`), consider a report over three occurrences `(a, b, c)`:

- **Witnessed (`Marked`):** The report retains 1 witness bit `b : Bool` indicating which pair with anchor `a` differs: `b = false` records `a ≠ b'`, and `b = true` records `a ≠ c`.
- **Erased (`Mixed`):** Forgetting that 1 witness bit leaves only `a ≠ b' ∨ a ≠ c` (equivalently, `a`, `b'`, `c` are not all equal: Monotone NAE-3-SAT).

In `lean4/Computation/WitnessedDifferenceErasure.lean`, `forget_marks` checks directly (0 axioms) that `Mixed a b c ↔ ∃ w : Bool, Marked w a b c`.

### 1.2 Retaining One Witness Bit: Bipartiteness and $\mathbb{Z}/2$ Gauge Balance

When each triple retains its witness bit `w`, each marked report specifies a single disequality edge `markedEdge` (`(a, b)` when `w = false`, `(a, c)` when `w = true`). We establish three exact bridges to existing Omega Codex computation and WDP modules:

- `marked_iff_gauge`: A marked report holds under readout `ρ` iff the induced edge is negative in `WitnessedDifference.SignedGraphBalance` (`DER-155`), i.e., `ρ u ≠ ρ v`.
- `marked_sat_iff_two_colourable`: A list of marked reports is simultaneously satisfiable iff its induced undirected edge list is 2-colourable in `Computation.TagColouring` (`DER-192`).
- `marked_sat_implies_even_closed`: Any satisfiable marked report system forces every closed walk in its induced edge graph to have even length (`SignedGraphBalance.balanced_implies_even_negative_closed`).

Thus, with 1 witness bit per report retained, global compatibility is decidable by parity propagation on the induced graph.

### 1.3 Punctured Fano Plane: Exact Decision and $\times 5$ Counting Compression

Arrange seven occurrences `0..6` in the seven triples of the Fano plane ($\mathrm{PG}(2,2)$):
`(0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,4,6), (2,3,6), (2,4,5)`.

- **Seven-report obstruction (`seven_impossible`, `fanoComplete_unsat`):** No two-pole assignment satisfies all seven triples (0 axioms). Under any split of 7 points into $k$ and $7-k$, the number of monochromatic pairs is $\binom{k}{2} + \binom{7-k}{2} \ge \binom{3}{2} + \binom{4}{2} = 9 > 7$, whereas seven NAE triples can absorb at most one monochromatic pair each.
- **Six-report forced agreement (`six_forces_agreement`, `six_realizes_agreement`, `boundary_iff`, `extension_count`):** Erasing the triple `(0,1,2)` leaves six reports (`fanoPatch`) whose boundary `{0,1,2}` is forced to satisfy `a = b = c`. Both `000` and `111` admit exactly **5** interior assignments on `{3,4,5,6}`, while the other 6 boundary tuples admit **0** (all 0 axioms).
- **Arbitrary-context compression (`replace_in_context`, `replace_fano_in_reports`, `countModels_fano_compression`):** In any larger difference hypergraph `ctx` supported on ports `< n` and meeting a punctured Fano patch only at boundary ports `(a, b, c)`, replacing the 6 patch reports by identifying `a = b = c` (`mergePort`) preserves satisfiability exactly and scales the exact count of **boundary-agreeing** ambient assignments by **5**:
  $$\mathrm{countModels}(n + 4, \mathrm{fanoPatch}(a, b, c, n, n+1, n+2, n+3) \cup \mathrm{ctx}) = 5 \cdot \bigl|\{\,\rho \in \{0,1\}^n \mid \mathrm{AllMixed}(\rho, \mathrm{ctx}) \land \rho(a) = \rho(b) = \rho(c)\,\}\bigr|.$$
  Equivalently, quotienting the three boundary coordinates `(a, b, c)` into a single boundary coordinate on `n - 2` bits recovers `5 × countModels(n - 2, ctx / (a = b = c))`. The equality filter $\rho(a) = \rho(b) = \rho(c)$ is essential: on an empty context (`ctx = []`, `n = 3`), unfiltered `countModels 3 [] = 8`, whereas `countModels 7 fanoPatch = 10 = 5 × 2` (`empty_context_counts` in `DER-44984`).

### 1.4 End-to-End Core Reduction from Clocked Nondeterministic Machines

Previously, `Computation.LocalTableau` (`DER-16200`) and `Computation.SATGraphGadgets` (`DER-16210`) reduced clocked local Boolean machines (`LocalTableau.Machine`) to CNF and then to **signed** NAE-3-SAT (`cnf_to_nae`). To eliminate all negative literals into pure monotone 3-occurrence reports, we introduce a 7-report negation gadget `negGadget(x, y)`:

- Six reports form a punctured Fano patch forcing three boundary ports `(x, x_1, x_2)` to agree (`x = x_1 = x_2`), where `x_1, x_2` are fresh interior ports.
- A seventh report `(x_1, x_2, y)` forces `y ≠ x_1 = x`.

Because `(x_1, x_2)` is the omitted seventh Fano line `(0,1,2)` replaced by `(x_1, x_2, y)` with `y` outside the patch, every pair of triples in an individual `negGadget` has 3 distinct ports and intersects in at most one occurrence (`negGadget_uniform_and_linear`). Chaining this gadget with `SATGraphGadgets.cnf_to_nae` yields:

- `signedToMonotone_length` & `signed_nae_iff_monotone_mixed`: Any signed NAE-3-SAT list of `nClauses` triples compiles to an equisatisfiable pure monotone 3-occurrence `AllMixed` report list of exact length **`22 * nClauses`** (emitting one 7-report `negGadget` list per literal occurrence and one monotone triple per clause. Occurrences of the same variable reuse gadget ports).
- `local_machine_iff_monotone_mixed`: A clocked local machine `M` accepts input `inp` in `T` steps iff the explicitly constructed pure monotone 3-occurrence `AllMixed` report list is satisfiable (strictly within `[propext, Quot.sound]`, zero `Classical.choice`).
- **Linearity scope note:** Strict 3-uniform linearity is checked here for each individual `negGadget` (`negGadget_uniform_and_linear`), while the machine pipeline emits general 3-occurrence reports because `SATGraphGadgets.cnf_to_nae` itself produces repeated-port clauses such as `(flag, bot, bot)`. A checked strictly linear `×1` compiler from distinct-variable signed NAE-3 is established separately in `DER-44982` (§6).

---

## 2. Exact Classification of Boundary Relations (`DER-44978`)

The punctured Fano patch forces ternary equality `a = b = c` solely from difference reports. A natural question arises: **what is the exact clone of $k$-ary boundary relations that finite monotone witnessed-difference patches can force?**

In `lean4/Computation/DifferencePatchAlgebra.lean`, we define `BoundaryRealized R` to mean there exists a finite number of interior vertices `m` and a finite monotone 3-occurrence report list `rs` on `k + m` ports (permitting repeated ports within a triple) whose projection onto the `k` boundary ports equals `R : (Fin k → Bool) → Prop`.

### 2.1 Necessity and Sufficiency (`boundary_relation_classification`)

- **Necessity (`boundaryRealized_poleFlip_invariant`):** Because `Mixed (!a) (!b) (!c) ↔ Mixed a b c` (`mixed_flip`), flipping every vertex preserves `AllMixed` (`allMixed_flip`). Hence every boundary-realizable relation is invariant under global pole flip $b \mapsto \neg b$.
- **Sufficiency (`poleFlip_invariant_boundaryRealized`):** Conversely, every decidable pole-flip-invariant $k$-ary relation `R` is realizable. For each antipodal forbidden pair $\{b, \neg b\}$ with `R b = false`, construct a signed NAE clause forbidding exactly $b$ and $\neg b$, split any width $> 3$ clause into width-3 signed NAE clauses via Tseitin auxiliary variables (`splitNae_spec`, `chainSplits_spec`), and compile all signed literals to pure monotone 3-occurrence `AllMixed` using `negGadget` from Slice 1.

Combining both directions gives the exact characterization:
$$\text{For every } k \in \mathbb{N} \text{ and decidable } R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool},\quad \mathrm{BoundaryRealized}(R) \iff \forall b,\; R(\neg b) = R(b).$$

### 2.2 Multiplicity Contrasts and Baseline Ternary Census

Realizability of a relation does not fix its interior multiplicity or linearity:

- **Non-linear 5-vertex `EQ_2` (`eq2NonLinear_boundary_iff`, `eq2NonLinear_count`, 0 axioms):** Six non-linear triples on 5 vertices (`K_5`-style overlap around 3 interior vertices) force binary equality `a = b` with interior multiplicity **4** on `(0,0)` and `(1,1)` (and `0` on `(0,1),(1,0)`).
- **2-edge tree on 4 boundary ports (`twoEdgeTree_boundary_iff`, `twoEdgeTree_count_histogram`, 0 axioms):** Two triples `(a, b, x)` and `(c, d, x)` sharing one interior vertex `x` forbid exactly `(0,0,1,1)` and `(1,1,0,0)`—producing a **non-uniform** multiplicity profile across the 16 boundary tuples: `2` tuples with count `0`, `10` tuples with count `1`, and `4` tuples with count `2`.
- **Baseline ternary census (`erasure_census.py` -> `evidence/erasure_census.json`):** All 16 ternary pole-flip-invariant relations are explicitly realized and checked by exact integer replay, yielding **9** strictly linear constructions (`mults ∈ {1, 5, 25, 125}`) and **7** non-linear constructions (`mults ∈ {0, 5, 25}`). In §6 (`DER-44982`), all 16 ternary masks—and indeed every pole-flip-invariant relation of arbitrary arity $k$—are upgraded to strictly 3-uniform, strictly linear, exact **`×1`** parsimonious patches.

---

## 3. Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`)

The motivating algorithmic question asks whether a uniform polynomial-time procedure can discover and compose local replacements (such as punctured-Fano contractions) to decide arbitrary witnessed-difference diagrams. In `lean4/Computation/LocalReplacementObstructions.lean`, we formalize three structural obstructions and one exact parsimonious gadget.

### 3.1 Fano-Free Unsatisfiable Linear Hypergraphs: `AG(2,3)` ($\mathrm{STS}(9)$)

A rewrite engine driven by punctured-Fano contractions (`6` triples on `7` vertices) fails to fire on unsatisfiable diagrams that contain no 7-vertex, 6-triple subpatch:

- **Non-linear $K_5^{(3)}$ (`k5_unsat`):** All $\binom{5}{3} = 10$ triples on 5 vertices are unsatisfiable with only 5 vertices (hence Fano-free).
- **Linear affine plane `AG(2,3)` (`ag23_uniform_and_linear`, `ag23_no_7v_6e_subpatch`, `ag23_unsat`):** The 12 lines of the finite affine plane of order 3 on 9 points form a strictly linear 3-uniform Steiner triple system ($\mathrm{STS}(9)$). It has **zero** satisfying 2-colourings (`ag23_unsat`), yet an exhaustive check over all $\binom{9}{7} = 36$ seven-vertex subsets confirms that **every 7-vertex subset of `AG(2,3)` spans at most 5 lines** (`ag23_no_7v_6e_subpatch`). Deleting any single line still leaves an unsatisfiable 11-line linear hypergraph (`ag23_eleven_impossible`, 0 axioms; all 12 single-deletions checked UNSAT in `erasure_census.json`).

### 3.2 Exact Parsimonious (`×1`) Linear Forced-Equality Patch from Double-Punctured `AG(2,3)`

Deleting **two intersecting lines** from `AG(2,3)`—for instance `(0,1,2)` and `(0,3,6)`, sharing point `0`—leaves **10 strictly linear, Fano-free triples** (`ag23TenPatch`) on 9 points with boundary `(0, 1, 2)` and interior `{3, 4, 5, 6, 7, 8}`:

- `ten_forces_agreement` & `ten_realizes_agreement` & `ten_boundary_iff` (all 0 axioms): `ag23TenPatch` holds iff `a = b = c` on boundary `(0, 1, 2)`.
- `ten_interior_unique` & `ten_extension_count` (all 0 axioms): For each `a ∈ Bool`, there is a **unique** interior assignment—namely `(a, !a, !a, a, !a, !a)` on `(3, 4, 5, 6, 7, 8)`—giving interior multiplicity **1** on `000` and `111` and **0** on the other six boundary tuples.
- `countModels_ten_parsimonious` (`[propext, Quot.sound]`): Replacing `ag23TenPatch` in any ambient hypergraph `ctx` supported on ports `< n` is **parsimonious**—it preserves the exact count of **boundary-agreeing** ambient assignments with multiplier **1**:
  $$\mathrm{countModels}(n + 6, \mathrm{ag23TenPatch}(a, b, c, n, \dots, n+5) \cup \mathrm{ctx}) = \bigl|\{\,\rho \in \{0,1\}^n \mid \mathrm{AllMixed}(\rho, \mathrm{ctx}) \land \rho(a) = \rho(b) = \rho(c)\,\}\bigr|.$$
  On an empty context (`ctx = []`, `n = 3`), `countModels 9 ag23TenPatch = 2 = 1 × 2` (`empty_context_counts` in `DER-44984`).

By symmetry of `AG(2,3)`, all **54** intersecting line pairs produce parsimonious `×1` forced-equality patches, whereas the **12** parallel line pairs each yield `6` extensions on `(0,0,0)` and `(1,1,1)` (`erasure_census.json`).

### 3.3 The Hyperforest 3-Boundary Transparency Theorem (Boolean Support vs. Multiplicity)

Any finite library of bounded-size cyclic patches (such as punctured Fano or double-punctured `AG(2,3)`) cannot match inside a diagram whose girth exceeds the library's maximum cycle length, leaving only **acyclic** (hyperforest) local neighbourhoods. We formalize finite 3-uniform hyperforests inductively (`Hyperforest`): starting from an empty edge set, each new 3-edge shares **at most one** vertex with the existing forest and introduces at least two fresh vertices.

- **`hyperforest_three_boundary_transparent` (`[propext, Quot.sound]`):** For *every* finite 3-uniform hyperforest `H` and *every* three distinct ports `a, b, c` (with `¬ isEdge H a b c`), **every** boundary assignment `f : Nat → Bool` on `{a, b, c}` extends to a full satisfying `AllMixed` assignment of `H`.
- **Corollaries (Boolean support):**
  - `hyperforest_sat`: Every finite 3-uniform hyperforest is satisfiable.
  - `hyperforest_forces_no_binary_relation`: No finite 3-uniform hyperforest of arbitrary size can exclude any assignment on 2 distinct boundary ports.
  - `hyperforest_forces_no_nonedge_ternary_relation`: No finite 3-uniform hyperforest of arbitrary size can exclude any assignment on 3 distinct boundary ports that do not already form a single hyperedge.

**Boolean-support qualifier:** Paired with `twoEdgeTree_boundary_iff` (`DER-44978`), where a 2-edge tree already excludes `(0,0,1,1)` and `(1,1,0,0)` on 4 boundary ports, this identifies **`|B| = 4` as the exact arity threshold for Boolean-support exclusion** on non-edge boundaries of acyclic patches. On **exact multiplicity**, structure already appears at `|B| = 2`: a single report `NAE(a, b, x)` projected onto `(a, b)` has extension counts `(1, 2, 2, 1)` on `(00, 01, 10, 11)` (`singleEdge_support_vs_count` in `DER-44984`, §8.1). Any complete **Boolean-support** local-replacement decision procedure on high-girth 3-chromatic hypergraphs (whose existence for every girth is cited as `IMPORTED`, Erdős–Hajnal 1966) must therefore track boundary relations of arity $\ge 4$ or traverse cycles; lower bounds for exact-multiplicity replacement require their own analysis (§8.1).

---

## 4. Global Pole-Flip Involution, Sign Cancellation, and Modular Blindness (`DER-44980`)

In `lean4/Computation/ErasureCountingAndBarriers.lean`, we analyze exact model counts and signed sums under global pole flip `flipVec`:

- **Exact doubling (`totalCountHead_eq_two_mul_halfCount`, `totalCountHead_mod_two_zero`):** Because `flipVec` is a fixed-point-free involution on nonempty bitvectors preserving `AllMixed`, the total satisfying count on $n+1$ vertices is always `2 * halfCount` (fixing vertex `0` to `false`), hence always even.
- **Direct `SignCancellation` bridge (`signed_sum_vanishes`):** Assigning any weight `f` that flips sign under `flipVec` (`f (flipVec v) = - f v`), `Computation.SignCancellation.involution_cancel` (`DER-12901`) gives `Σ_{v ∈ allBitsHead (n+1)} f v = 0` because `flipVec` has zero fixed points on nonempty vectors.
- **Modular blindness countermodels:**
  - `mod2_blindness_countermodel`: `eq2NonLinear` has `halfCount = 4 ≡ 0 (mod 2)` while `fanoComplete` has `halfCount = 0 ≡ 0 (mod 2)`—so parity of `halfCount` cannot distinguish satisfiable from unsatisfiable diagrams.
  - `mod5_blindness_countermodel`: `fanoPatch` has `halfCount = 5 ≡ 0 (mod 5)` while `fanoComplete` has `halfCount = 0 ≡ 0 (mod 5)`—so mod-5 counts are blind to satisfiability whenever a punctured Fano patch appears.
  - By contrast, `ag23Ten_halfCount_one` has `halfCount = 1` (total `2`), showing that `×1` linear patches avoid introducing a nontrivial modulus factor.

---

## 5. Cost-Model Independence via Constructive Bounded-Query Oracle Algebra (`DER-44981`)

`Computation.PolyTimeClasses` (`DER-191`) defines `InP M L`, `NP M pair L`, and `PEqualsNP M pair` relative to four abstract structures: `CostModel`, `PairLen`, `Projection`, and `PairTransport`. In `DER-191`, `fnModel_PEqualsNP` already shows that all four structures are satisfied by a model in which `PEqualsNP` **holds**.

In `lean4/Computation/CostModelIndependence.lean`, we construct a separating model in which all four structures hold and `PEqualsNP` **fails**, without `Classical.choice`:

1. **Adaptive bounded-query oracle algebra (`OProg`):** Inductive finite AST closed under `id`, `const`, `proj1`, `querySameLen`, `pmap`, `guard`, `comp`, and `branch`, evaluated by `evalWithLog O p w` returning `(output, stepCost, queryLog)`.
2. **Exact structural laws:** Every `OProg` satisfies `evalWithLog_size_law`, static query bound `(evalWithLog O p w).2.2.length ≤ queryBudget p` (`queries_le_budget`), and exact query locality (`evalWithLog_agree`). For every oracle `O : Word → Bool`, `(oModel O, tpair)` instantiates `CostModel`, `PairLen`, `Projection`, and `PairTransport`.
3. **NP membership (`searchLang_in_NP`):** For every `O`, the unary-length search language `searchLang O x := ∃ y, y.length = x.length ∧ O y = true` lies in `NP (oModel O) tpair`, verified by `.querySameLen` in linear cost and 1 oracle query.
4. **Constructive stage diagonalization (`diagOracle`):** Using explicit total coding/decoding `encodeOProg`/`decodeOProg` (`decode_encodeOProg`) and constructive pigeonhole choice `firstUnqueried` (`firstUnqueried_some`), we build a computable length-separated stage sequence `stage : Nat → Nat × List Word` and freeze `diagOracle w := (stage (w.length + 1)).2.contains w`. At stage `e = encodeOProg p`, choosing `L = curLen + queryBudget p + 1` ensures `queryBudget p < 2^L` and diagonalizes `p` on `0^L` while keeping all earlier stages unchanged (`diagOracle_eq_stage`).
5. **Independence theorem (`no_oprog_decides_diag`, `diag_not_PEqualsNP`, `pequalsnp_independent_of_costmodel_laws`):** No `p : OProg` decides `searchLang diagOracle` at any cost, so `¬ PEqualsNP (oModel diagOracle) tpair`. Paired with `fnModel_PEqualsNP`, `PEqualsNP` is independent of the four abstract `PolyTimeClasses` laws.

### 5.1 Repository Status Sync (`04dd962fe`): `OWE-54` and `OWE-62` Discharged, `OWE-51` Open

On `main` (`04dd962fe` / `dag/terms_ledger.md`), both **`OWE-54`** (`tm_cost_model_laws`: concrete binary tape machine `CostModel`, `PairLen`, `Projection`, `PairTransport` across `DER-16212`, `DER-16223`, `DER-16229`–`DER-16239`) and **`OWE-62`** (`standard_complexity_class_equivalence`: two-way equivalences `p_iff` and `np_iff` between `InP model` / `NP model tpair` and conventional state-accepting binary Turing machines `StandardP` / `StandardNP` in `lean4/Computation/StandardTapeClasses.lean`, `DER-16233`) are **discharged** (`DISCHARGED_PROOF_OBLIGATION`), whereas **`OWE-51`** (`p_versus_np_open_question`) **remains `OPEN`** (`OPEN_PROOF_OBLIGATION`). Header and declaration docstrings in `lean4/Computation/PolyTimeClasses.lean` are synced in this revision to record that exact state.

### 5.2 Holding Run Charge Fixed at Output Length: Admitted Grammar vs Run Charge (`DER-44985`)

In `lean4/Computation/WitnessedOccurrenceCost.lean`, we test whether `fnModel_PEqualsNP` arises from charging output length `(out e w).length` by equipping **both** `fnModel` (`Word → Word`) and the bounded-query diagonal-oracle algebra (`oOutLenModel diagOracle`) with the **exact same output-length charge on every run** (`SameRunChargeAsOutputLength`: `steps e w = (out e w).length`) and **same pairing `tpair`**, satisfying all four repository structures (`CostModel`, `PairLen`, `Projection`, `PairTransport`):

| Admitted programs | Charge on every run | Checked result |
|---|---|---|
| All host functions `Word → Word` (`fnModel`) | Output length `(out e w).length` | `PEqualsNP fnModel tpair` holds; for every `L`, both `InP fnModel L` and `NP fnModel tpair L` coincide with `Nonempty (DecidablePred L)` (`0 Classical.choice`, retaining distinct occurrences and opposite answers) |
| Bounded-query oracle programs `OProg` with `diagOracle` (`oOutLenModel diagOracle`) | Output length `(out p w).length` | `¬ PEqualsNP (oOutLenModel diagOracle) tpair`: `searchLang diagOracle` (`∃ y` of length `|x|` receiving `true` from `diagOracle`) lies in `NP` (`1` oracle query when `y` is supplied) and outside `P` when `y` is erased |

Checked together in `grammar_vs_output_length_charge_separation` (`fnModel_inP_iff_decidablePred`, `fnModel_np_iff_decidablePred`, `fnModel_retains_distinct_occurrences_and_opposite_verdicts`, `querySameLen_single_query_on_supplied_second_end`, `searchLang_in_NP_outLen`, `no_oprog_decides_diag_outLen`, `diag_outLen_not_PEqualsNP`), this separates **(a) what a calculation may do (admitted grammar)** from **(b) what it pays for doing it (run charge)**: in Lean's constructive core (`0 Classical.choice`), `fnModel` retains `[true] ≠ [false]` and opposite verdicts while collapsing cost distinctions onto host decidability `Nonempty (DecidablePred L)`, whereas restricting the admitted grammar to `OProg` leaves the diagonal failure intact under the exact same output-length charge when `y` is erased.

### 5.3 Smallest Shared-First-End / Fano Gambit Two-Target Symmetry (`DER-44985`)

Complementing the 5-lift Fano sign-descent obstruction in §7.2 (`DER-44983`), `SmallestSharedFirstEnd` in `lean4/Computation/WitnessedOccurrenceCost.lean` (`0` axioms `[]`) isolates the smallest shared-first-end symmetry package: two actual witnessed occurrences `o0 ≠ o1` sharing the same first end (`fst o0 = fst o1`) with record-exchange symmetry `swap` fixing everything visible at the first end (`fst ∘ swap = fst`) and exchanging the two records (`swap o0 = o1`, `swap o1 = o0`). Then:

- **Target 1 — Recognizing lift existence (`section_exists_on_shared_first_end`, `[]`):** A deterministic section exists (`∃ s, ∀ x, fst (s x) = x`).
- **Target 2 — Respecting presentation symmetry (`no_section_on_two_fibre_respects_swap`, `no_section_respects_swap`, `no_section_fixed_by_swap`, `[]`):** **No deterministic section respects `swap`** (`shared_first_end_two_targets`, instantiated on single-report witness bits `(false, true, true)` and antipodal punctured-Fano realizations in `fano_two_witness_shared_first_end`, `[]`; finite check in `erasure_census.json`).

This gives the Fano gambit two distinct targets—recognizing that a lift exists versus returning a lift respecting declared changes of presentation—showing why failure of an equivariant section does not by itself obstruct deciding lift existence.

**Explicit scope boundary:** Because `OProg` programs have a static per-program query budget `queryBudget p` (independent of input length), this is an independence theorem for the abstract `PolyTimeClasses` interface (`CostModel` + pairing laws) via a bounded-query oracle algebra—**not** a full Turing-machine Baker–Gill–Solovay theorem for unbounded-loop oracle Turing machines over `StandardTapeClasses` (`DER-16233`), which remains an explicit follow-up target.

---

## 6. Arbitrary-Arity Strictly Linear `×1` Parsimonious Patch Algebra (`DER-44982`, Track B Part 1)

Slice 2 (`DER-44978`) characterized boundary relations using repeated-port triples and non-unit multiplicities. In `lean4/Computation/ParsimoniousPatchAlgebra.lean` (20 public theorems, 4 with 0 axioms, `[propext, Quot.sound]`), we strengthen both requirements simultaneously to **strict 3-uniform linearity** (`StrictlyLinear`: 3 distinct ports per report and at most 1 shared port between any two distinct reports) and **exact `×1` parsimony** (`LinearParsimoniousRealized`: unique interior realization on every allowed boundary tuple, zero on every forbidden tuple).

### 6.1 Mechanized 27-Vertex, 30–34-Triple Ternary Census (All 16 Masks)

Following `sources/review_526_witnesses/check_526.py`, `ternaryPatch27 mask` places three disjoint copies of `ag23TenPatch` (`27` ports, `30` base triples) on the three boundary coordinates—each copy supplying four agreed ports `{1, 2, 3, 6}` and four negated ports `{4, 5, 7, 8}` with unique interior realization—and attaches one fresh-port extra NAE triple for each forbidden antipodal pair (`0` to `4` extra triples):

- `ternaryPatch27_strictlyLinear_all16`: Every mask `mask : Fin 16` satisfies `StrictlyLinear (ternaryPatch27 mask)` with `30 ≤ length ≤ 34`.
- `ternaryPatch27_exact_one`: For every `mask : Fin 16` and every `(a, b, c) : Bool^3`, `ternaryPatch27 mask` admits a unique extension `blockVal27 a b c` when `ternaryRelOfMask mask a b c = true` and zero extensions when `false`.

### 6.2 Deterministic Self-Dual 3-to-1 Gate and Variable-Chain Linear Compiler

Standard Tseitin NAE splitting fails `×1` parsimony because an auxiliary bit is unconstrained (multiplicity `2`) whenever both halves of a split clause are already mixed. To obtain exact `×1` parsimony at every arity $k \ge 3$, we introduce the self-dual 3-to-1 gate relative to anchor pole $u_1$:
$$\mathrm{relOr3}(u_1, u_2, u_3) := \begin{cases} u_1 & \text{if } u_2 = u_1 \land u_3 = u_1, \\ \neg u_1 & \text{otherwise.} \end{cases}$$

- **`detGate_iff` (0 axioms):** Three distinct-variable width-3 signed NAE clauses `NAE(u₂, u₃, !t) ∧ NAE(u₁, !u₂, t) ∧ NAE(u₁, !u₃, t)` uniquely determine `t = relOr3 u₁ u₂ u₃` across all 16 Boolean inputs.
- **`antipodalSplitClauses_distinct` & `antipodalSplitClauses_iff`:** Chaining `m = k - 3` deterministic gates splits any width-`k` antipodal-pair exclusion into `3(k - 3) + 1` distinct-variable signed NAE-3 clauses with every auxiliary variable uniquely fixed by the boundary `b`.
- **`compileLinear_strictlyLinear` & `compileLinear_allMixed_iff`:** Expanding every variable `v` into a chain of `L` linked `ag23TenPatch` equality blocks (`ChainPort V L`) and reading each clause literal from a never-reused non-junction port (`slot 1` = port `2` for positive, `slot 3` = port `4` for negated) compiles any distinct-variable signed NAE-3 system into a strictly 3-uniform, strictly linear monotone patch with exact `×1` unique lift.

### 6.3 Main Arbitrary-Arity Characterization (`arbitrary_arity_linear_parsimonious`)

Combining `k = 0, 1` (empty patch / `ag23Lines`), `k = 2` (a single `ag23TenFin` on ports `(0, 1)` for `EQ_2` and `(0, 4)` for `NEQ_2`), and `k = m + 3` (`antipodalSplitClauses` + `compileLinear`) yields:
$$\text{For every } k \in \mathbb{N} \text{ and decidable } R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool},\quad \mathrm{LinearParsimoniousRealized}(R) \iff \forall b,\; R(\neg b) = R(b).$$

---

## 7. Fano Dual-Interface Retraction, Matchgate Crossing Algebra, and Exponential Affine-Cover Lower Bound (`DER-44983`, Track B Part 2)

In `lean4/Computation/FanoRetractionAndMatchgates.lean` (29 public theorems, 11 with 0 axioms, `[propext, Quot.sound]`), we integrate all 19 theorems of the Holographic Retraction Gambit (`sources/fano_retraction_gambit/FanoRetractionProbe.lean`) and resolve its two open formal targets (multi-crossing cancellation algebra and the exponential binary-affine-cover lower bound on the easy chain).

### 7.1 Dual-Interface Fano Cover and Conditional Fixed-Target Completeness

- **Surviving-line cover (`canonical_present_line`, `present_line_iff`, `all_rows_lift_iff`, `present_line_count`):** Exposing a surviving line `(a, u, v)` of the same 6-report punctured Fano patch realizes `mixedBit a u v` directly (with extension count `3` when `u = v ≠ a` and `1` when `u ≠ v`). Putting three anchor-rotated copies in parallel yields uniform multiplicity **`3`** per legal triple (`three_rotations`, `fixed_readout_weight`) and scales total counts on any `m`-report instance by **`3^m`** (`total_rotated_count`).
- **Fixed-target completeness (`encoder_spec`, `reduces_iff_inP`, `universality_iff_pequalsnp`):** Over `PolyTimeClasses` (`DER-191`), assuming the declared `CostModel` can decide the fixed 3-bit deleted-line Fano boundary language in polynomial time and recode acceptance/rejection words to `000`/`001` in polynomial time, polynomial-time reduction of every NP language to that fixed Fano boundary target is equivalent to `PEqualsNP`.

### 7.2 Explicit Section Coexisting with Failed Sign Descent

- **`exchange_global_flip`, `section_and_failed_sign_descent`, `no_binary_exchange_factor`, `odd_fibre_survives_signs`:** Under the pole-flip-invariant exchange sign `(-1)^((u xor a)(v xor a))`, each 5-element legal fibre of `fanoPatch` has `2` positive and `3` negative lifts (and more generally any 5 unit signs have nonzero sum). Instantiating `LGGR.PrimitiveDifference` (`DER-16038`) on legal lifts with residual recording boundary-pole difference and exchange-sign difference exhibits an explicit constant-size section while `DeltaCongruent` fails, ruling out a binary quotient residual factor.

### 7.3 Matchgate Crossing Repair, Double-Crossing Cancellation, and Single-Wire Fan Collapse

- **Walsh–Hadamard NAE table and Pfaffian repair (`walsh_nae_table`, `wire_is_weighted_equality`, `crossing_residuals`, `crossing_and_correction`, `closed_cancellation`):** The unnormalized Walsh transform of a single NAE report grouped by Hamming weight is `[6, 0, -2, 0]`. For 4-terminal weighted equality wires `W(a,b) = 5[a=b]`, the ordinary crossing `X = W(a,c)W(b,d)` has Pfaffian residual `1250`, whereas the fermionic crossing `F = (-1)^(ab) X`, the adjacent closure `C`, and the `1111`-pin `P` all have residual `0`, satisfying `X = F + 50P`. Closing `F` against `C` cancels `1,250` ordinary completions to signed sum `0`.
- **Unit-wire crossing cancellation (`unit_crossing_algebra`, `double_crossing_cancels_in_any_closure`):** For unit equality wires `X_u = F_u + 2P`, composition of 4-terminal 2-to-2 transfer operators satisfies `F_u ∘ F_u = I`, `F_u ∘ P = P ∘ F_u = -P`, and `P ∘ P = P` (0 axioms). Consequently, two consecutive crossings of the same carried wire pair satisfy `(F_u + 2P) ∘ (F_u + 2P) = I` identically inside **any** external 4-terminal linear closure `ext : Bool → Bool → Bool → Bool → Int`—collapsing the naive `4`-term expansion to **`1`** planar term.
- **`k`-crossing single-wire fan collapse (`crossing_fan_two_terms`):** Conditioning on the carried bit of a single wire crossing `k` parallel wires (`k` arbitrary) decomposes the `k`-crossing fan into **`2`** planar pinned terms (wire = `0` vs. wire = `1`), beating the naive `2^k` expansion for every `k ≥ 2`, with construction linear in `k`.
- **Disjoint-pair contrast (`disjoint_crossings_closure`):** By contrast, two crossings on disjoint wire pairs closed in parallel yield four distinct nonzero term contributions (`+625, -625, -625, +625`, cancelling to `0` signed vs. `2500` unsigned), showing cancellation requires shared-pair topology rather than applying automatically to arbitrary disjoint crossings.

### 7.4 Mechanized Exponential Binary-Affine-Cover Lower Bound on the Easy Chain

- **`chainLinkTuples_length`, `chainRelReadouts_length`, `easy_chain_linear_witness`, `chainRelReadouts_legal`, `affine_subspace_chain_card_le`, `easy_chain_affine_cover_lower_bound`:** Consider the loose `m`-link chain `NAE(x_{i-1}, y_i, x_i)` (`i = 1..m`), which admits a trivial linear-time satisfying assignment (`x_i = false, y_i = true`, `easy_chain_linear_witness`). Under the invertible binary linear recoding `(x_0, (y_i ⊕ x_{i-1}, x_i ⊕ x_{i-1}))`, the legal support is `Bool × ({01, 10, 11})^m` of exact size `2 · 3^m`. Any binary affine subspace contained in this support has cardinality at most `2 · 2^m` (`affine_subspace_chain_card_le`, established by induction on `m` using coset-size splitting on each 2-bit block). Therefore every finite list of binary affine subspaces contained in the legal support that covers all legal readouts satisfies:
  $$3^m \le \mathrm{sectors.length} \cdot 2^m \qquad \bigl(\text{i.e., } \mathrm{sectors.length} \ge \lceil (3/2)^m \rceil\bigr).$$
  Thus an exponential blowup in explicit global affine-sector covers occurs already on a linearly decidable chain and does not by itself separate hard from easy instances.

---

## 8. Local-Replacement Cost Systems and Bounded-Degree Graph Reversal Barrier (`DER-44984`, Track C + Reversal Barrier)

In `lean4/Computation/ReplacementCostAndReversalBarrier.lean` (26 public theorems, 3 with 0 axioms, `[propext, Quot.sound]`), we formalize Track C's two local-replacement cost systems and establish the single-occurrence-flip reversal defect barrier across chains, stars, and bounded-degree graphs.

### 8.1 Two Local-Replacement Systems: `SupportDeriv` vs. `CountDeriv`

We define two inductive derivation trees over any finite report list `rs : List (Report Nat)`:
- **`SupportDeriv rs`:** Leaves are input reports (`3` ports, Boolean `mixedBit`), combined by pointwise `&&` (`combine`) and existential projection `||` over `x ∈ {false, true}` (`project`).
- **`CountDeriv rs`:** Leaves are `0/1` indicator tables of input reports, combined by exact `Nat` multiplication (`combine`) and exact `Nat` summation over `x ∈ {false, true}` (`project`).

Both systems carry explicit cost measures: `peakArity` (maximum table arity across the derivation) and `totalEntries` (sum of `2^{|ports|}` across all nodes), and both support sound refutations. On a satisfying assignment `supportDeriv_sound` gives `true` and `countDeriv_sound` gives a positive weight. Project port `2` of `NAE(0, 1, 2)` twice: the first projection gives the true extension count `1` at `00`, and the second gives `2` on the same boundary. Thus an arbitrary derivation can overcount.

- **Single-edge separation (`singleEdge_support_vs_count`, `singleEdge_two_system_fixture`):** On `rs = [Report.mk 0 1 2]` projected onto `[0, 1]`, both derivations have identical `peakArity = 3` and `totalEntries = 8 + 4 = 12`, yet `dSup` evaluates to constant `true` while `dCnt` outputs `(1, 2, 2, 1)` on `(00, 01, 10, 11)`.
- **Acyclic `|B| ≤ 3` blindness of `SupportDeriv` (`supportDeriv_local`, `supportDeriv_hyperforest_le3_trivial`):** Lifting `hyperforest_three_boundary_transparent` (`DER-44979`), any `SupportDeriv H` over any finite 3-uniform hyperforest `H` whose output ports lie inside three distinct non-edge ports `{a, b, c}` evaluates identically to `true` on every assignment.
- **Concrete Fano refutation cost (`fano_support_refutation`):** An explicit `SupportDeriv` tree refutes `fanoComplete` (`ports = []`, `eval ρ = false` for all `ρ`) at `peakArity = 7` and `totalEntries = 599`.

### 8.2 Reversal Defect Barrier: All-Length Chain Gluing vs. Star vs. Bounded-Degree Graphs

Join `ag23TenPatch` blocks at equal-value ports and consider reversing the unique satisfying state on an assembly to its global pole complement by flipping **one occurrence per step**, charging the peak number of **simultaneously violated reports** along the walk:

- **PR #526 companion witnesses (`empty_context_counts`, `chain_route`, `hub_flip_cost`, `hub_sum`, `star_peak`):** All 5 theorems of `Review526.lean` are verified inside the core library: a single block reverses between `79` and `432` with peak defect `2` (`chainSteps9 = [0, 4, 2, 5, 3, 6, 7, 8, 1]`), while flipping the shared hub port `0` of a `t`-copy star forces `beforeHub + afterHub ≥ 2t` and hence peak defect **`≥ t`** even along walks that revisit states.
- **All-length `t`-copy chain gluing theorem (`chain_reversal_peak_le_two`):** Upgrading the companion's prose gluing argument to an inductive Lean theorem for **every** `t : Nat`, the `t`-copy chain (`8t + 1` ports, `10t` reports) has zero defect at `chainPoleVal false` and `chainStageState t` (the full pole complement on all `8t + 1` ports) and admits an explicit single-port `FlipWalk` whose simultaneous defect **never exceeds `2`**.
- **Bounded-degree graph / expander reversal lower bound (`cross_edge_has_defect`, `graphDefect_ge_cutSize`, `graph_discrete_ivt`, `graph_expander_reversal_barrier`):** Resolving the bounded-degree reversal conjecture: given ANY graph `G = (Fin n, edges)`, attach one disjoint `ag23TenPatch` block per edge `e = (u, v)` connecting shared vertex ports `u, v` at patch ports `0, 1` with `7` private interior ports. Every vertex `v` of graph degree `d` belongs to at most `3d` reports when `d` counts incident edge ends. Each private port occurs in at most four reports, so the whole assembly has maximum occurrence degree at most `max(4, 3Δ(G))`. A single edge attains four at private port `4`. Every crossing edge `ρ(u) ≠ ρ(v)` forces at least `1` violated report in its disjoint block (`cross_edge_has_defect`), so `totalDefect ρ ≥ cutSize edges (fun v => ρ (.vertex v))` (`graphDefect_ge_cutSize`). Because any single-port flip increases vertex popcount by at most `1`, the discrete intermediate value theorem (`graph_discrete_ivt`) forces every reversal path from all-`false` vertices to all-`true` vertices to pass through a `target`-vertex cut—yielding peak simultaneous defect at least the `target`-cut expansion `h` (`graph_expander_reversal_barrier`).
- **Concrete 3-regular Petersen witness (`petersen_3regular`, `petersen_bisection_ge_five`, `petersen_reversal_barrier`):** On the 3-regular Petersen graph (`10` vertices, `15` edges, `150` reports, max occurrence degree `≤ 9`), an exhaustive kernel-checked sweep over all `2^10 = 1,024` vertex subsets verifies that every 5-vertex cut crosses at least `5` edges (`petersen_bisection_ge_five`). Hence every single-port reversal path on the Petersen assembly suffers peak defect **`≥ 5`**, strictly separating it from the equal-size `15`-block chain (`150` reports, peak **`≤ 2`**) while maintaining uniform bounded occurrence degree (`≤ 9`).

---

## 9. Strictly 3-Uniform Linear Machine Compiler (`DER-44986`)

Slice 1 (`DER-44977`) compiled `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets.cnf_to_nae` (`DER-16210`), which emitted repeated-port triples such as `(flag, bot, bot)`. In `lean4/Computation/LinearMachineCompiler.lean` (20 public theorems, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we build a direct strictly 3-uniform linear compiler on `LocalTableau.Machine` using `compileLinear` from `DER-44982`:

- **Three distinct reference wires (`refEqClauses_distinct`, `refEqClauses_iff`):** Over the finite carrier `FinLinWire V C M`, three distinct constant reference wires `ref0, ref1, ref2` are pinned equal by four distinct-variable signed NAE-3 clauses, eliminating every repeated port in empty, unit, binary, and arbitrary-width clause splits (`chainDistinct_distinct`, `topClauseDistinct_distinct`, `cnfToDistinctSigned_distinct`, `cnfToDistinctSigned_length`, `cnfToDistinctSigned_iff`).
- **Occurrence-copy linear compilation (`compileLinear_length`, `cnfToLinearMonotone_strictlyLinear`, `cnfToLinearMonotone_iff`, `cnfToLinearMonotone_length`):** Piping `cnfToDistinctSigned f` through `compileLinear` (`DER-44982`) yields a strictly 3-uniform, strictly linear pure monotone `AllMixed` hypergraph of exact report count `10 * (|baseVars| + C * M + 3) * (4 + C + Σ|c|) + (4 + C + Σ|c|)`.
- **Direct finite-carrier `LocalTableau.Machine` reduction (`mem_allBoundedTableauVars`, `allBoundedTableauVars_length`, `boundedFormula_iff`, `boundedFormula_size`, `local_machine_to_strictly_linear_monotone`):** Bounding the tableau variable carrier to `BoundedTableauVar w t` (`(t + 1) * w + t` variables) compiles EVERY clocked nondeterministic `LocalTableau.Machine w` (with tap arity `≤ k`) directly into `compileMachineLinear m s t` satisfying `StrictlyLinear`, exact acceptance equisatisfiability, clause count `≤ w + t * (w * 2^(k + 1)) + 1`, and max clause width `≤ k + 2`.

---

## 10. Unbounded-Loop Oracle-Tape Baker–Gill–Solovay Separation on `StandardTapeClasses` (`DER-44987`)

Slice 5 (`DER-44981`) and Slice 9 (`DER-44985`) established independence of `PolyTimeClasses.PEqualsNP` using the static-budget oracle AST `OProg`. In `lean4/Computation/OracleTapeBGS.lean` (21 public theorems, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we extend `Computation.StandardTapeClasses` (`DER-16233`) directly with an explicit write/clear/query oracle tape supporting arbitrary unbounded loops and adaptive polynomial-time queries:

- **Conservative equivalence at the empty oracle (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`):** At `O = fun _ => false`, `OracleP O` coincides identically with `StandardP`, `OracleNP O` with `StandardNP`, and `OraclePEqualsNP O` with `∀ lang, StandardNP lang → StandardP lang`.
- **20-state quadratic-time verifier (`matchActive_tpair`, `searchVerifier_in_OracleP`, `searchLang_in_OracleNP`):** An explicit 20-state single-tape oracle TM checks `tpair x y = dbl x ++ [true, false] ++ y`, copies `y` onto the oracle tape, runs a ping-pong length-matching loop verified via fuel-driven `matchActiveFuel` (zero well-founded recursion, zero `Classical.choice`), and queries `O y` in `≤ 5 * (|w| + 1)² + 4 * |w| + 4` steps, placing `oracleSearchLang O ∈ OracleNP O` for every oracle `O`.
- **Total specification coding and constructive BGS diagonalization (`decode_encodeNatList`, `decode_encodeInstr`, `decodeSpec_encodeSpec`, `prev_lt_diagLength`, `poly_lt_two_pow_diagLength`, `bgsOracle_eq_stage`, `no_otm_decides_bgs`, `bgs_separating_oracle`):** Encoding all `(n, p, start, accept, c, d)` decider specs via total Cantor coding and picking diagonalization length `L` with `c * (L + 1)^d < 2^L`, the computable stage-diagonalizing oracle `bgsOracle` yields `∃ B, OracleNP B (oracleSearchLang B) ∧ ¬ OracleP B (oracleSearchLang B) ∧ ¬ OraclePEqualsNP B`, discharging `WDE-15`.

---

## 11. Treewidth and Exact-Integer Factor-Rank Lower Bounds on `CountDeriv` (`DER-44988`)

In `lean4/Computation/CountDerivLowerBounds.lean` (34 public theorems, 2 with 0 axioms `[]`, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we test weighted local replacement `CountDeriv` (`DER-44984`) against both treewidth (balanced vertex cuts) and integer factor-rank across the displayed input partition:

- **Read-once `ContractionDeriv` balanced-separator lower bound (`ContractionDeriv.leaves_nodup`, `shared_port_mem_ports`, `contraction_balanced_subtree`, `contraction_lower_bound_of_balanced_boundary`):** Every complete read-once contraction derivation over `rs` (`rs.length ≥ 2`) contains a `1/3–2/3` balanced subtree whose live ports include every port shared across the cut, forcing `peakArity ≥ b` and `totalEntries ≥ 2^b` whenever every balanced report subset has at least `b` boundary ports.
- **Graph-assembly boundary lifting vs. constant-arity chain upper bound (`ag23Ten_interior_connected`, `graphAssembly_balanced_boundary_from_cut`, `chainBlockCountDeriv_eval`, `chain_countDeriv_bounded_arity`):** Exhaustively checking all `1,024` report subsets of `ag23TenPatch` shows every nonempty proper subset shares an interior port; hence on any bounded-degree graph (`deg ≤ D`, `2E = Dn`) with `[n/16, 15n/16]` cut expansion `≥ cCut`, every balanced report subset of `graphAssemblyNat edges` has `≥ min (E/12) (min (n/16) (cCut/D))` boundary ports. By contrast, `chainAssembly (t + 1)` admits an explicit `CountDeriv` computing endpoint equality at constant `peakArity ≤ 9` and linear `totalEntries ≤ 9020 * (t + 1)` for every `t : Nat`.
- **General `CountDeriv` exact-`Int` factor-rank lower bound (`int_linear_dep_of_lt`, `identity_factor_rank_ge`, `parallel_eq_factor_rank_ge_two_pow`, `countDeriv_factorRank_le_left`, `countDeriv_factorRank_le_right`, `parallel_eq_countDeriv_ports_ge`):** Mechanizing zero-choice integer Gaussian elimination establishes `rank_Int(I_N) ≥ N`. For **any** `CountDeriv` (permitting arbitrary report reuse, without read-once restriction), factor-rank across `(0..k-1 | k..2k-1)` is bounded above by `2^|leftPorts|` and `2^|rightPorts|`, whereas `k`-wire parallel equality has factor-rank `≥ 2^k`—forcing `ports.length ≥ 2k`, `peakArity ≥ 2k`, and `totalEntries ≥ 2^(2k)`.

---

## 12. Explicit Infinite Constant-Degree Zig-Zag Expander Family (`DER-44989`)

In `lean4/Computation/ExplicitExpanderFamily.lean` (61 public theorems, 16 with 0 axioms `[]`, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we mechanize an explicit infinite constant-degree spectral expander family 100% over exact `Int` arithmetic (zero floats, zero Mathlib) to lift both the reversal barrier (`DER-44984`) and the read-once contraction lower bound (`DER-44988`) from finite witnesses to explicit infinite asymptotic families:

- **Exact integer spectral graph toolkit (`cauchy_schwarz`, `sq_finSum_le`, `weighted_sum_normSq_le`, `adjOp_symm`, `adjOp_contraction`, `cheeger_cutSize_ge`, `spectralBound_sq`, `spectralBound_cube`, `spectralBound_zigzag`):** Formalizes rotation-map graphs `RotGraph N D`, integer spectral expansion `SpectralBound G p q`, integer Cheeger edge expansion `2 * (q - p) * D * k * (N - k) ≤ q * N * cutSize`, graph squaring/cubing, and the Reingold–Vadhan–Wigderson zig-zag product spectral bound via orthogonal `fPar`/`fPerp` decomposition over `Int`.
- **Finite-field affine plane base expanders (`FinField.*`, `affineFieldGraph_spectralBound`, `baseH2_spectral`, `baseH1_spectral`, `baseB_spectral`, `baseH4_spectral`):** Constructs `𝔽_37` (`field37`, `baseH2`: `37²` vertices, degree `37`, `λ ≤ 1/6`) and its quadratic extension `𝔽_37[√2] = 𝔽_1369` (`field1369`, `baseH1`: `37⁴` vertices, degree `37²`, `λ ≤ 1/36`), and combines them into `baseB = baseH1 ⓩ baseH2` (`|V| = 37⁶`, `deg = 37²`, `λ ≤ 6/25`) and `baseH4 = baseB ⓩ baseH2` (`|V| = 37⁸ = expanderD²`, `deg = 37²`, `λ ≤ 101/300`).
- **Fixed-degree infinite iteration and asymptotic barriers (`expanderG_spectralBound`, `expanderG_bounded_degree`, `expanderG_bisection_linear`, `expanderG_balanced16_linear`, `infinite_bounded_degree_expander_reversal_barrier`, `expander_contraction_lower_bound`):** Iterating `expanderG 0 = rotSq baseB`, `expanderG (t + 1) = rotZigZag (rotSq (expanderG t)) baseH4` preserves fixed uniform degree `expanderD = 37⁴ = 1,874,161` (every vertex incident to `≤ 3,748,322` edges independent of `t`), unbounded vertex count `N_t = 37^{6 + 8t}`, and uniform `SpectralBound (expanderG t) 3 5` for every `t : Nat`. Consequently, for EVERY `t : Nat`:
  1. Every bisection crosses `≥ 370,000 * N_t` edges, forcing EVERY single-port reversal walk on `graphAssembly (edgesOfRot (expanderG t))` to hit `≥ 370,000 * N_t` (`Ω(N_t)`) simultaneously violated reports.
  2. Every `[N_t/16, 15 N_t/16]` cut crosses `≥ 87,850 * N_t` edges, forcing EVERY complete read-once `ContractionDeriv` on `graphAssemblyNat (edgesOfRot (expanderG t))` to have **`peakArity ≥ N_t / 43`** and **`totalEntries ≥ 2 ^ (N_t / 43)`**, separating constant-degree expanders exponentially from arbitrary-length chains (`peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`).

---

## 13. Reconciliation of `dag/derivations/29_computation/` and `authorization_an_incompleteness_theory`

An LF-SHA-256 audit of all 42 files in `C:\.ana\authorization_an_incompleteness_theory` against the pinned Omega Codex revision (`evidence/auth_incompleteness_audit.json`) found:

- **All 11 `.lean` files (79 theorems) are already present in Omega Codex:** 10/11 are LF-SHA-256 identical verbatim under `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and `dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/`; the 11th (`formal/primitive_difference_p0_bridge.lean`) differs only by the namespace rename `GrokPdNight20260814` $\to$ `ProjectionFiber`. All 79 theorems are already core-reconstructed in `DER-188` (`DiagonalHalting.lean`), `DER-189` (`AuthorizationBoundary.lean`), and `DER-190` (`AuthorizationMachines.lean`). No theorem was missing or needed re-import.
- **25/42 files** are LF-SHA-256 identical; **13/42** differ only by recovery banners, namespace rename, or directory prefix rename (`projection_obstruction/` $\to$ `002_projection_obstruction/`); **4/42** are non-theorem support logs containing no claims beyond the archived v0.14 ledger.
- **Concrete Rust defect repaired & explicit Lean 4.35.0 formal replay recorded (`code/rust/src/auth_incompleteness/`):** Updating the four Rust files to `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and restoring the exact LF `evidence/reconstructed/lean-toolchain` (`leanprover/lean4:v4.32.2\n`, SHA-256 `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`) restored **32/32 offline tests passing** (`carrier_candidates`: 8/8; `replay_packet`: 24/24). Because `replay_packet.rs:382` returns early if `elan` is absent, we additionally executed `auth_incompleteness_replay --formal-replay` directly with `elan 4.1.2 (58e8d545e 2025-05-26)` and `leanprover/lean4:v4.35.0` and archived the CLI report with `elan_version` and `formal_replay_toolchain` added as run metadata at `evidence/auth_incompleteness_formal_replay.json` (`"verification_status": "verified"`, `"formal_replay": "pass"`, `"terminal": "open"`). Under `validate_derivation_dag` (`validate.rs:860`), `OWE-4264` stays open in the DAG with its Rust repair and explicit formal-replay receipt documented in `dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`.

---

## 14. Claim Hygiene Summary and Next Tests Needed

1. **What this work supports:**
   - Core-only Lean 4.33.0 verification (**330 public theorems**, **68** with zero axioms `[]`, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) across 13 modules (`DER-44977`–`DER-44989`): the 1-bit witness-erasure threshold and monotone 3-occurrence machine compiler (`DER-44977`), pole-flip-invariant boundary relation classification (`DER-44978`), Fano-free linear `AG(2,3)` obstructions + parsimonious `×1` double-punctured `AG(2,3)` patch + Boolean-support hyperforest 3-boundary transparency (`DER-44979`), global pole-flip involution doubling and mod-2/mod-5 blindness (`DER-44980`), abstract `PolyTimeClasses` cost-model independence via a bounded-query oracle algebra (`DER-44981`), arbitrary-arity strictly linear `×1` parsimonious realization (`DER-44982`), Fano dual-interface retraction + matchgate crossing cancellation (`4 -> 1` and `2^k -> 2`) + exponential binary-affine-cover lower bound on the easy chain (`DER-44983`), `SupportDeriv` vs. `CountDeriv` cost-system separation + all-length `t`-copy chain gluing (`peak ≤ 2`) + bounded-degree graph reversal defect barrier (`DER-44984`), `0`-axiom second-end erasure equivalence + fixed-output-length-charge separation between `fnModel` `Nonempty (DecidablePred L)` and `oOutLenModel diagOracle` + shared-first-end two-target symmetry (`DER-44985`), direct strictly 3-uniform linear compilation of `LocalTableau.Machine` (`DER-44986`), unbounded-loop oracle-tape extension of `StandardTapeClasses` with conservative empty-oracle equivalence and constructive Baker–Gill–Solovay separating oracle `bgsOracle` (`DER-44987`), read-once `ContractionDeriv` treewidth/balanced-cut lower bounds + explicit constant-arity chain upper bound (`≤ 9`) + exact-`Int` factor-rank lower bounds on general `CountDeriv` with arbitrary report reuse (`DER-44988`), and an explicit infinite constant-degree zig-zag expander family `expanderG t` (`N_t = 37^{6 + 8t}`, uniform degree `1,874,161`, `λ ≤ 3/5`) lifting reversal defects to `≥ 370,000 * N_t` and read-once contraction entries to `≥ 2 ^ (N_t / 43)` (`DER-44989`).
   - Verified 42-file LF-SHA-256 provenance audit of `C:\.ana\authorization_an_incompleteness_theory`, `32/32` offline `tfqm_auth_incompleteness` tests, and explicit Lean 4.35.0 `auth_incompleteness_replay --formal-replay` `PASS` receipt.
2. **What this work does not support:**
   - It does **not** resolve `OWE-51` ($\mathsf{P}$ vs. $\mathsf{NP}$ for deterministic Turing machines), does **not** establish a super-polynomial lower bound on general polynomial-time algorithms or on non-read-once scalar (`ports = []`) `CountDeriv` refutations of UNSAT expanders, does **not** mechanize a collapsing PSPACE oracle `A` with `OraclePEqualsNP A` inside `OracleTapeBGS`, does **not** mechanize Erdős–Hajnal high-girth 3-chromatic hypergraphs or general planar matchgate FKT contraction in Lean (cited as `IMPORTED` / open targets), and does **not** assert minimum patch size or optimal expander degree.
3. **Narrowest defensible claim:**
   - For a declared calculus, `PEqualsNP` is equivalent (`0` axioms `[]`) to polynomial-cost preservation under bounded second-end erasure, and admitted grammar separates from run charge even at fixed output-length charge (`DER-44985`); erasing 1 witness bit per 3-occurrence difference report separates bipartite parity checking (`DER-155`/`DER-192`) from clocked nondeterministic computation compiled directly to strictly 3-uniform linear monotone hypergraphs (`DER-44977`, `DER-44986`); every decidable pole-flip-invariant $k$-ary Boolean relation is realized by a finite strictly 3-uniform, strictly linear, exact `×1` parsimonious difference patch (`DER-44982`); local Boolean-support replacement (`SupportDeriv`) is blind to all `|B| ≤ 3` non-edge boundaries on hyperforests while `CountDeriv` already detects structure at `|B| = 2` (`(1, 2, 2, 1)`); consecutive same-pair matchgate crossings cancel `4 -> 1` and `k`-crossing single-wire fans collapse `2^k -> 2` in any external closure while global binary-affine covers blow up as `⌈(3/2)^m⌉` even on an easy chain (`DER-44983`); unbounded-loop oracle Turing machines conservatively extend `StandardTapeClasses` at the empty oracle and admit a computable separating oracle `bgsOracle` (`¬ OraclePEqualsNP bgsOracle`, `DER-44987`); and on the explicit infinite constant-degree expander family `expanderG t` (`N_t = 37^{6 + 8t}`, `λ ≤ 3/5`, `DER-44989`), every single-port reversal walk suffers `≥ 370,000 * N_t` simultaneous defects and every complete read-once `ContractionDeriv` requires `peakArity ≥ N_t / 43` and `totalEntries ≥ 2 ^ (N_t / 43)` (separating expanders from chains at `peak defect ≤ 2`, `peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`), while general `CountDeriv` with arbitrary report reuse requires `peakArity ≥ 2k` and `totalEntries ≥ 2^(2k)` on `k`-wire parallel equality (`DER-44988`).
4. **Next tests needed:**
   - Test whether **non-read-once** scalar (`ports = []`) `CountDeriv` refutations on UNSAT high-treewidth / expander assemblies (where reports may be multiplied repeatedly and projected to `0` ports without maintaining an explicit high-rank output interface) admit a super-polynomial lower bound or a subexponential shortcut.
   - Mechanize the companion **collapsing** oracle `A` (`OraclePEqualsNP A`, e.g., a clocked PSPACE-complete halting oracle) inside `Computation.OracleTapeBGS` to complete both sides of the Baker–Gill–Solovay relativization theorem on `StandardTapeClasses`.
   - Extend `compileMachineLinear` (`DER-44986`) with deterministic self-dual gate splitting (`relOr3` from `DER-44982`) to test exact `×1` `#P`-parsimonious compilation of clocked nondeterministic `LocalTableau.Machine` witnesses.
   - Explore explicit low-degree Ramanujan / Cayley expanders (e.g., degree `≤ 6`) and planar FKT matchgate contraction inside core Lean to tighten concrete constants and test non-planar crossing barriers beyond shared-pair cancellation.
