# Witnessed-Difference Erasure: Boundary Relations, Local Replacement Obstructions, Matchgate Crossings, Two-Sided Oracle-Tape Relativization, Explicit Expanders, Representation Shortcuts, Sparse `#P` Compilation, and Boundary Pushforwards Around `OWE-51`

**Authoring workspace:** `experiments/computation/witnessed_difference_erasure/`  
**Pinned base revision:** synced with `origin/main` (`1ceeb9a30` + `b3549fd7c` U0 monograph integration; manuscript revision `v0.5`)  
**Target obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)  
**Formal verification:** 16 core-only Lean 4.33.0 modules (`459` public theorems [`76` with zero axioms `[]`]; `727` total receipt-checked theorems including private helpers [`149` zero-axiom `[]`]; zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all axioms within `[propext, Quot.sound]`), exact integer Python replays (`erasure_census.py`, `review_bridges_check.py`, `check_526.py`, `check_gambit.py`), and offline Rust + explicit Lean 4.35.0 formal replay verification (`tfqm_auth_incompleteness`, `32/32` tests, `auth_incompleteness_replay --formal-replay` `PASS`).

---

## Abstract

In a setting built from self-witnessed differences, a certificate is a witnessed second end: an accepted pair `(x, y)` settles a positive case directly, while a presentation exposing only `x` asks whether an admissible calculation can decide if `x` has any compatible second end, describing the same relational structure without a global clock or a store of unrealized candidates. For a declared calculus, P equals NP precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost (`pequalsnp_iff_second_end_erasure`, `0` axioms `[]`), posing the concrete question: *which local maps and representations preserve decidability or witness multiplicity at polynomial cost after erasure?*

Holding a two-pole readout fixed (`Bool`), retaining a single witness bit per 3-occurrence report reduces global compatibility to graph bipartiteness ($\mathbb{Z}/2$ gauge balance), whereas erasing that single bit yields Monotone Not-All-Equal 3-SAT (`AllMixed`). Starting from an author-supplied seed formalizing the punctured Fano plane's forced-agreement compression (`×5` interior multiplicity) and integrating all PR #526 and post-PR mathematical review repairs, countermodels, and bridge theorems (`WDE_review_and_integration`), we develop sixteen core-only Lean 4.33.0 slices (`DER-44977`–`DER-44992`) around `OWE-51`:

1. **Single-Bit Erasure Threshold and Machine Reduction (`DER-44977`):** Formalizes the witness-erasure identity, arbitrary-context `×5` counting compression on boundary-agreeing ambient assignments for sealed-interior punctured Fano patches, equivalence between 1-bit witness retention and `TagColouring` (`DER-192`) / `SignedGraphBalance` (`DER-155`), and an end-to-end reduction from clocked nondeterministic `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets` (`DER-16210`) to pure monotone 3-occurrence `AllMixed` reports of length `22 * nClauses` using a 7-report linear punctured-Fano negation gadget.
2. **Exact Classification of Boundary Relations (`DER-44978`):** Establishes that a finite $k$-ary Boolean relation is boundary-realizable by a finite monotone 3-occurrence difference patch (`BoundaryRealized`, permitting repeated ports) if and only if it is invariant under global pole flip $b \mapsto \neg b$, alongside concrete multiplicity contrasts (5-vertex non-linear `EQ_2` with multiplicity `4`, and a 2-edge tree on 4 boundary ports with multiplicity histogram `0:2, 1:10, 2:4`) and the baseline 16-mask ternary census (`9` linear, `7` non-linear).
3. **Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`):** Exhibits Fano-free unsatisfiable linear 3-hypergraphs (`AG(2,3)` / $\mathrm{STS}(9)$, 9 vertices, 12 lines, in which every 7-vertex subset spans at most 5 lines); shows that deleting any two intersecting lines from `AG(2,3)` yields a strictly linear, Fano-free, **parsimonious (`×1`)** forced-equality patch with a unique interior realization `(a, !a, !a, a, !a, !a)` and exact arbitrary-context count preservation on boundary-agreeing ambient assignments; and establishes the **Hyperforest 3-Boundary Transparency Theorem** on **Boolean support** (`|B| = 4` is the exact threshold for excluding a boundary assignment on a non-edge boundary, whereas exact multiplicity already detects structure at `|B| = 2`).
4. **Pole-Flip Involution,Parity Obstruction, and Sealed-Interior Modular Blindness (`DER-44980`):** Connects global pole flip to `SignCancellation.involution_cancel` (`DER-12901`), establishes `totalCountHead = 2 * halfCount` and the odd-count parity obstruction ruling out raw `×1` `#P` parsimony into unpinned monotone NAE (`x ∨ y` has `3` models, `x_or_y_three_models_unpinned_impossible`), and pairs mod-2 / mod-5 blindness countermodels on sealed-interior patches with breached-interior counterexamples (`halfCount = 4` on `7` vertices and strictly linear `halfCount = 1` on `14` vertices, `fano_unsealed_interior_breaks_mod5`).
5. **Cost-Model Independence (`DER-44981`):** Constructs a finite-AST adaptive bounded-query oracle algebra `OProg` with an explicit total coding and computable stage-diagonalizing oracle `diagOracle`, showing that `searchLang diagOracle` lies in `NP` but not `P` of `oModel diagOracle`. Paired with `PolyTimeClasses.fnModel_PEqualsNP` (`DER-191`), this shows that `PEqualsNP` is independent of the four abstract cost-model and pairing laws (`CostModel`, `PairLen`, `Projection`, `PairTransport`).
6. **Arbitrary-Arity Strictly Linear `×1` Parsimonious Patch Algebra on Explicit Finite Carriers (`DER-44982`):** Upgrades `DER-44978` to **strict 3-uniform linearity** and **exact `×1` parsimony** over an explicit finite duplicate-free port enumeration `allPorts` and canonically on `Fin (k + m)` (`LinearParsimoniousRealizedFin`, `arbitrary_arity_linear_parsimonious_fin`) for **every** arity $k \in \mathbb{N}$ and decidable pole-flip-invariant $R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool}$, using the deterministic 3-clause self-dual gate `relOr3` (`detGate_iff`) and `compileLinear`, plus the 27-vertex, 30–34-triple ternary census (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`).
7. **Fano Dual-Interface Retraction, Planar Matchgate Fan Geometry, Both Crossing Normalizations, and Affine-Cover Lower Bound (`DER-44983`):** Mechanizes the Holographic Retraction Gambit, unit-wire crossing cancellation (`X_u ∘ X_u = I`, `4 -> 1`), `k`-crossing single-wire fan collapse (`2^k -> 2`) together with an explicit non-crossing planar chord layout and zero Pfaffian residual (`planarFanChords_planar_noncrossing`, `planar_fan_ordinary_and_fermionic`), reconciles both disjoint-crossing normalizations (`1,562,500` & `±390,625` under weight-5 `adjacent` vs `2,500` & `±625` under `unitAdjacent`, `disjoint_two_crossings_normalizations`), and establishes the exponential binary-affine-cover lower bound on the easy `m`-link NAE chain (`3^m ≤ sectors.length * 2^m`).
8. **Local-Replacement Cost Systems and Bounded-Degree Graph Reversal Defect Barrier (`DER-44984`):** Formalizes `SupportDeriv` vs. `CountDeriv` (`peakArity`, `totalEntries`), separating them on `NAE(0, 1, 2)` (`true` vs. `(1, 2, 2, 1)`), lifting hyperforest 3-boundary transparency into `SupportDeriv` blindness, and exhibiting a `599`-entry Fano refutation; and under explicit permitted moves (single-occurrence flips) and charged defects (simultaneously violated reports), separates all-length chains (`≤ 2`, `chain_reversal_peak_le_two`) from `t`-stars (`≥ t`) and the 3-regular Petersen graph (`≥ 5`, `petersen_reversal_barrier`).
9. **Second-End Erasure Equivalence, Grammar vs Run-Charge Separation, and Three-Target Equivariant Symmetry (`DER-44985`):** Checks (`0` axioms `[]`) `pequalsnp_iff_second_end_erasure`, separates admitted grammar (`fnModel` vs `oOutLenModel diagOracle`) at identical output-length run charge, and separates **three** symmetry targets—decision (`FibreDecision`), witness selection (`IsSection`), and equivariant selection (`IsEquivariantSection` with both `actE` and `actB` named)—contrasting forgotten-base `Bool → Unit` (`2` sections, `0` swap-equivariant) against actual punctured-Fano boundary projection (`0` fixed full colorings, `25` ordinary sections, **`5` equivariant sections**, `fano_boundary_projection_equivariant_sections`).
10. **Strictly 3-Uniform Linear Machine Compiler (`DER-44986`):** Compiles `LocalTableau.Machine` (`DER-16200`) into strictly 3-uniform linear monotone hypergraphs via `ref0, ref1, ref2`, `cnfToDistinctSigned`, and `compileLinear` over `BoundedTableauVar w t` (`local_machine_to_strictly_linear_monotone`), documenting the `2^U` unused-flag multiplicity (`U = Σ_c (M - |c|)` in rectangular `FinLinWire`) removed in Slice 15 (`DER-44991`).
11. **Full Two-Sided Baker–Gill–Solovay Oracle-Tape Relativization (`DER-44987`):** Extends `StandardTapeClasses` (`DER-16233`) with an unbounded-loop write/clear/query oracle tape conserving `StandardP`/`StandardNP` at the empty oracle, constructs a computable separating oracle `bgsOracle` (`¬ OraclePEqualsNP bgsOracle`), and constructs a computable bounded-simulation collapsing oracle `bgsCollapseOracle` (`OraclePEqualsNP bgsCollapseOracle`), completing both directions of Baker–Gill–Solovay (1975) (`bgs_full_relativization`).
12. **Exact Live-Port-Indexed `ContractionDeriv` Marginals, Boolean Shadow Theorem, and Factor-Rank Lower Bounds (`DER-44988`):** Indexes read-once `ContractionDeriv rs L P` by live ports (`hlive : x ∈ P` in `project`, blocking the `12 ≠ 6` double-projection overcount `double_projection_guard_and_overcount_witness`), derives exact marginal evaluation (`contractionDeriv_eval_eq_marginal`), establishes the **Boolean Shadow Theorem** (`countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`: every zero-count scalar `CountDeriv` refutation projects to a same-cost `SupportDeriv` refutation; `signed_addition_breaks_shadow`), and establishes treewidth (`≥ b`, `2^b`) and exact-`Int` Gaussian-elimination factor-rank (`≥ 2k`, `2^{2k}`) lower bounds.
13. **Explicit Infinite Constant-Degree Zig-Zag Expander Family (`DER-44989`):** Mechanizes an explicit Reingold–Vadhan–Wigderson (2002) zig-zag expander family `expanderG t` (`N_t = 37^{6 + 8t}`, fixed degree `37⁴ = 1,874,161`, `SpectralBound (expanderG t) 3 5`) 100% over `Int`, lifting single-port reversal defects to `≥ 370,000 * N_t` and read-once `ContractionDeriv` entries to `≥ 2^(N_t / 43)`.
14. **Equality-Assembly Component Shortcut and Quantitative `r`-Erased-Mark Regimes (`DER-44990`):** Establishes `#Models(graphAssembly G) = 2^{c(G)}` (`graphAssembly_models_count_eq_two_pow_components`), giving exact model count `2` via `numComponents = 1` on `expanderG t` right beside read-once `ContractionDeriv`'s `≥ 2^{N_t/43}` (`expanderG_shortcut_beside_contraction`), plus compact `k`-wire parallel equality (`k` comparisons vs `2^{2k}` table rank) and an explicit `T(n, m, r) ≤ 2^r (2n + 6m + 2)` solver (`solvePartialErasure_spec`, `quantitative_erasure_regimes`) across `r` erased witness bits out of `m` reports.
15. **Sparse Symmetry-Normalized `#P` Compiler, Linear ETH Exponent Transfer, and Binary Runtime Accounting (`DER-44991`):** Eliminates rectangular flag padding (`SparseWire`, `U = 0`) and quadratic occurrence grids (`compileLinearSparse`, `31 * cs.length` reports, `O(|V| + Σ|c|)`), establishing exact symmetry-normalized `#P` parsimony (`pinnedSparseModelCount = #F` and `unpinnedSparseModelCount = 2 · #F`, `sparse_counting_compiler_main`, `local_machine_sparse_counting`), linear ETH exponent transfer (`eth_linear_vs_quadratic_exponent_transfer`), `O(m log N)` binary encoding (`encodeReportBin_length_le`), `3m` linear-work verification (`verifyColoringLinear_spec`), and unary `t` vs binary `log t` clock accounting (`clock_value_vs_bitlength`).
16. **Unified Finite Boundary Projection Across Computation Stages (`DER-44992`):** Formalizes finite pushforward `(q_* w)(b) = Σ_{q(e)=b} w(e)` (`pushforward_comp`, `pushforward_hom`, `support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`, `schedule_vs_quotient_class_multiplicity`, `diamond_schedule_vs_class_counts`, `fibre_descent_vs_fibre_aggregation`), separating fibre descent (`w = wBar ∘ q`) from fibre aggregation (`q_* w`) across retained lists, `Bool`, `Nat`, `Int`, and `GI = ℤ[i]`.

Finally, a complete 42-file LF-SHA-256 reconciliation of `C:\.ana\authorization_an_incompleteness_theory` against `dag/derivations/29_computation/` confirms that all 11 external Lean files (79 theorems) are already accounted for in `DER-188`–`DER-190`, repairs the stale archive paths and missing `lean-toolchain` in `code/rust/src/auth_incompleteness/` (`32/32` offline tests passing), and records an explicit Lean 4.35.0 formal-replay receipt (`evidence/auth_incompleteness_formal_replay.json`). **`OWE-51` remains open.**

---

## 1. Witnessed-Difference Presentations and the Single-Bit Erasure Threshold (`DER-44977`)

### 1.1 Two Presentations of Second-End Erasure Without a Global Clock (`DER-44985`)

In the Witnessed Difference setting, **a certificate is a witnessed second end**. Rather than assuming an external clock or a store of unrealized candidates, compare two presentations of the same relational structure ($q = f \circ r$):

- **Paired presentation `(x, y)`:** An accepted pair `(x, y)` within the polynomial length bound `|y| ≤ c * (|x| + 1)^k` settles a positive case directly (`accepted_pair_settles_first_end`, `0` axioms `[]`).
- **First-end presentation `x` (`EraseRelSecondEnd`, `EraseSecondEnd`):** A presentation exposing only `x` asks whether an admissible calculation in the declared calculus can decide if `x` has any compatible second end.

Unfolding `InP`, `NP`, and `PEqualsNP` in `lean4/Computation/WitnessedOccurrenceCost.lean` checks directly with **`0` axioms (`[]`)** (`pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`):

> For a declared calculus, P equals NP precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost.

This zero-axiom equivalence holds in every declared `(CostModel, pair)` and isolates the concrete structural question investigated across Slices 1–16: **which local maps and representations preserve decidability or witness multiplicity at polynomial cost after erasure?**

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

## 4. Global Pole-Flip Involution, Parity Obstruction, and Sealed-Interior Modular Blindness (`DER-44980`)

In `lean4/Computation/ErasureCountingAndBarriers.lean` (`17` public theorems, `2` zero-axiom `[]`, `21` receipt-checked declarations), we analyze exact model counts and signed sums under global pole flip `flipVec`:

- **Exact doubling and odd-count parity obstruction (`totalCountHead_eq_two_mul_halfCount`, `totalCountHead_mod_two_zero`, `unpinned_count_even_on_nonempty`, `x_or_y_three_models_unpinned_impossible`):** Because `flipVec` is a fixed-point-free involution on nonempty bitvectors preserving `AllMixed`, the total satisfying count on $n+1$ vertices equals `2 * halfCount` (fixing vertex `0` to `false`), hence is always even (`% 2 = 0`), while the empty carrier $n = 0$ has at most $1$ assignment. Consequently, **no unpinned monotone NAE instance on any carrier size can have `3` models**, ruling out raw `×1` `#P` parsimony for arbitrary Boolean formulas such as $x \lor y$ (`3` satisfying assignments); `#P` reductions into monotone NAE must therefore target either pinned counts (`ref0 = false`), global-complement orbits (`halfCount`), or the controlled raw identity `#(compile F) = 2 · #F` (§14, `DER-44991`).
- **Direct `SignCancellation` bridge (`signed_sum_vanishes`):** Assigning any weight `f` that flips sign under `flipVec` (`f (flipVec v) = - f v`), `Computation.SignCancellation.involution_cancel` (`DER-12901`) gives `Σ_{v ∈ allBitsHead (n+1)} f v = 0` because `flipVec` has zero fixed points on nonempty vectors.
- **Modular blindness on sealed-interior patches and breached-interior countermodels (`mod2_blindness_countermodel`, `mod5_blindness_countermodel`, `fano_unsealed_interior_breaks_mod5`):**
  - `mod2_blindness_countermodel`: `eq2NonLinear` has `halfCount = 4 ≡ 0 (mod 2)` while `fanoComplete` has `halfCount = 0 ≡ 0 (mod 2)`—so parity of `halfCount` cannot distinguish satisfiable from unsatisfiable diagrams.
  - `mod5_blindness_countermodel`: when a punctured Fano patch has a **sealed interior** (the surrounding context meets the patch exclusively through its declared boundary `{a, b, c}`, as required by `countModels_fano_compression` in §1.3), every boundary-agreeing assignment extends in `5` ways, so `fanoPatch` has `halfCount = 5 ≡ 0 (mod 5)` while `fanoComplete` has `halfCount = 0 ≡ 0 (mod 5)`.
  - **Counterexamples / Excluded Scope (`fano_unsealed_interior_breaks_mod5`, `0` axioms `[]`):** *Countermodel:* Adding the report `NAE(0, 1, 3)` touching interior vertex `3` (`fanoBreached7Nat`, `7` vertices, `7` reports) leaves `8` models (`halfCount = 4 ≢ 0 (mod 5)`); within the **strictly 3-uniform linear** class, attaching an `ag23TenPatch` equality block between boundary port `0` and interior port `3` with fresh remaining ports (`fanoBreachedLinear14Nat`, `14` vertices, `16` reports, `StrictlyLinear`) leaves `2` models (`halfCount = 1 ≢ 0 (mod 5)`). *Obstructs:* Inferring mod-5 blindness from the syntactic presence of six punctured-Fano triples without checking that all interior ports `{3, 4, 5, 6}` are sealed from outside occurrences.
  - By contrast, `ag23Ten_halfCount_one` has `halfCount = 1` (total `2`) even with a sealed interior, showing that `×1` linear patches avoid introducing a nontrivial modulus factor.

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

### 5.3 Three Symmetry Targets with Both Base and Total-Space Actions Named (`DER-44985`)

A section $s : B \to E$ of a projection $q : E \to B$ is already a **witness selector**, not a mere decision predicate. To avoid conflating witness existence with witness selection or forgetting the base action, `lean4/Computation/WitnessedOccurrenceCost.lean` (`22` public theorems, `11` zero-axiom `[]`) separates **three** explicit targets with both actions `actE : E → E` and `actB : B → B` named:

1. **Decision (`FibreDecision q d`):** Does the fibre over $b \in B$ contain at least one legal witness ($\exists e,\; q(e) = b \iff d(b) = \mathrm{true}$)?
2. **Ordinary witness selection (`IsSection q s`):** Can we return a deterministic witness $s(b) \in E$ satisfying $q(s(b)) = b$?
3. **Equivariant witness selection (`IsEquivariantSection q actE actB s`):** Can we return a section intertwining the specified actions on **both** spaces, $s(\mathrm{actB}(b)) = \mathrm{actE}(s(b))$?

Naming both `actE` and `actB` distinguishes two different projections that arise around the punctured Fano patch (`erasure_census.json`):

- **Forgotten-base two-occurrence projection (`minimalBoolSharedFirstEnd`, `shared_first_end_two_targets`, `fano_two_witness_shared_first_end`, `0` axioms `[]`):** Over $q : \mathrm{Bool} \to \mathrm{Unit}$ with $\mathrm{actE} = \mathrm{not}$ and trivial base action $\mathrm{actB} = \mathrm{id}_{\mathrm{Unit}}$, decision is trivial, **`2`** ordinary deterministic sections exist (`section_exists_on_shared_first_end`), and **`0`** equivariant sections exist (`no_section_on_two_fibre_respects_swap`).
- **Actual punctured-Fano boundary projection (`fano_boundary_projection_equivariant_sections`, `0` axioms `[]`):** Projecting the `10` legal 7-port colourings (`5` above `000` and `5` above `111`) onto the two legal boundary poles $\{000, 111\} \cong \mathrm{Bool}$, global pole flip $\rho \mapsto \neg\rho$ acts non-trivially on **both** total space (`fanoActE`) and boundary (`actB = not`, exchanging `000 ↔ 111`). Although **`0`** full 7-port colourings are fixed by global pole flip, there are **`25`** ($5 \times 5$) ordinary sections and **`5`** equivariant sections—each choosing any legal interior lift $e_0$ over `000` and pairing it with $\neg e_0$ over `111`.
- **Counterexamples / Excluded Scope:** *Countermodel:* `fano_boundary_projection_equivariant_sections` (`0` fixed full colourings coexisting with `5` equivariant sections under `actB = not`). *Obstructs:* Inferring absence of equivariant boundary sections from absence of global-flip-fixed full colourings without checking whether `actB` acts freely on the base.

**Scope note on oracle models:** In §5 and §5.2, `OProg` carries a static per-program query budget `queryBudget p` to test the abstract `PolyTimeClasses` laws; the full unbounded-loop Turing-machine relativization over `StandardTapeClasses` (`DER-16233`)—both separating and collapsing—is established in §10 (`DER-44987`).

---

## 6. Arbitrary-Arity Strictly Linear `×1` Parsimonious Patch Algebra (`DER-44982`, Track B Part 1)

Slice 2 (`DER-44978`) characterized boundary relations using repeated-port triples and non-unit multiplicities. In `lean4/Computation/ParsimoniousPatchAlgebra.lean` (`27` public theorems, `4` zero-axiom `[]`, `43` receipt-checked declarations, `[propext, Quot.sound]`), we strengthen both requirements simultaneously to **strict 3-uniform linearity** (`StrictlyLinear`: 3 distinct ports per report and at most 1 shared port between any two distinct reports) and **exact `×1` parsimony** over an **explicitly finite carrier**: `LinearParsimoniousRealized R` carries an exhaustive, duplicate-free finite port list `allPorts : List P` (`allPorts_nodup`, `mem_allPorts`), and `linearParsimonious_iff_fin` (`relabel_fin_patch`) establishes exact two-way equivalence with the canonical `Fin (k + m)` predicate `LinearParsimoniousRealizedFin R` (boundary embedded as `Fin.castAdd m`, unique `ext : Fin m → Bool` on allowed boundaries, zero on forbidden boundaries).

### 6.1 Mechanized 27-Vertex, 30–34-Triple Ternary Census (All 16 Masks)

Following `sources/review_526_witnesses/check_526.py`, `ternaryPatch27 mask` places three disjoint copies of `ag23TenPatch` (`27` ports, `30` base triples) on the three boundary coordinates—each copy supplying four agreed ports `{1, 2, 3, 6}` and four negated ports `{4, 5, 7, 8}` with unique interior realization—and attaches one fresh-port extra NAE triple for each forbidden antipodal pair (`0` to `4` extra triples):

- `ternaryPatch27_strictlyLinear_all16`: Every mask `mask : Fin 16` satisfies `StrictlyLinear (ternaryPatch27 mask)` with `30 ≤ length ≤ 34`.
- `ternaryPatch27_exact_one`: For every `mask : Fin 16` and every `(a, b, c) : Bool^3`, `ternaryPatch27 mask` admits a unique extension `blockVal27 a b c` when `ternaryRelOfMask mask a b c = true` and zero extensions when `false`.

### 6.2 Deterministic Self-Dual 3-to-1 Gate and Variable-Chain Linear Compiler

Standard Tseitin NAE splitting fails `×1` parsimony because an auxiliary bit is unconstrained (multiplicity `2`) whenever both halves of a split clause are already mixed. To obtain exact `×1` parsimony at every arity $k \ge 3$, we introduce the self-dual 3-to-1 gate relative to anchor pole $u_1$:
$$\mathrm{relOr3}(u_1, u_2, u_3) := \begin{cases} u_1 & \text{if } u_2 = u_1 \land u_3 = u_1, \\ \neg u_1 & \text{otherwise.} \end{cases}$$

- **`detGate_iff` (0 axioms):** Three distinct-variable width-3 signed NAE clauses `NAE(u₂, u₃, !t) ∧ NAE(u₁, !u₂, t) ∧ NAE(u₁, !u₃, t)` uniquely determine `t = relOr3 u₁ u₂ u₃` across all 16 Boolean inputs.
- **`antipodalSplitClauses_distinct` & `antipodalSplitClauses_iff`:** Chaining `m = k - 3` deterministic gates splits any width-`k` antipodal-pair exclusion into `3(k - 3) + 1` distinct-variable signed NAE-3 clauses with every auxiliary variable uniquely fixed by the boundary `b`.
- **`compileLinear_strictlyLinear` & `compileLinear_allMixed_iff`:** Expanding every variable `v` into a chain of `L` linked `ag23TenPatch` equality blocks (`ChainPort V L`) and reading each clause literal from a never-reused non-junction port (`slot 1` = port `2` for positive, `slot 3` = port `4` for negated) compiles any distinct-variable signed NAE-3 system into a strictly 3-uniform, strictly linear monotone patch with exact `×1` unique lift, equipped with an explicit duplicate-free finite port enumeration (`allChainPorts_nodup`, `mem_allChainPorts`).

### 6.3 Main Arbitrary-Arity Characterization (`arbitrary_arity_linear_parsimonious`, `arbitrary_arity_linear_parsimonious_fin`)

Combining `k = 0, 1` (empty patch / `ag23Lines`), `k = 2` (a single `ag23TenFin` on ports `(0, 1)` for `EQ_2` and `(0, 4)` for `NEQ_2`), and `k = m + 3` (`antipodalSplitClauses` + `compileLinear`) yields on both `allPorts`-enumerated carriers and canonical `Fin (k + m)`:
$$\text{For every } k \in \mathbb{N} \text{ and decidable } R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool},\quad \mathrm{LinearParsimoniousRealizedFin}(R) \iff \mathrm{LinearParsimoniousRealized}(R) \iff \forall b,\; R(\neg b) = R(b).$$

---

## 7. Fano Dual-Interface Retraction, Planar Matchgate Fan Geometry, Crossing Normalizations, and Affine-Cover Lower Bound (`DER-44983`, Track B Part 2)

In `lean4/Computation/FanoRetractionAndMatchgates.lean` (`34` public theorems, `13` zero-axiom `[]`, `39` receipt-checked declarations, `[propext, Quot.sound]`), we integrate all 19 theorems of the Holographic Retraction Gambit (`sources/fano_retraction_gambit/FanoRetractionProbe.lean`), formalize explicit planar fan chord geometry and both disjoint-crossing normalizations, and establish the exponential binary-affine-cover lower bound on the easy chain.

### 7.1 Dual-Interface Fano Cover and Conditional Fixed-Target Completeness

- **Surviving-line cover (`canonical_present_line`, `present_line_iff`, `all_rows_lift_iff`, `present_line_count`):** Exposing a surviving line `(a, u, v)` of the same 6-report punctured Fano patch realizes `mixedBit a u v` directly (with extension count `3` when `u = v ≠ a` and `1` when `u ≠ v`). Putting three anchor-rotated copies in parallel yields uniform multiplicity **`3`** per legal triple (`three_rotations`, `fixed_readout_weight`) and scales total counts on any `m`-report instance by **`3^m`** (`total_rotated_count`).
- **Fixed-target completeness (`encoder_spec`, `reduces_iff_inP`, `universality_iff_pequalsnp`):** Over `PolyTimeClasses` (`DER-191`), assuming the declared `CostModel` can decide the fixed 3-bit deleted-line Fano boundary language in polynomial time and recode acceptance/rejection words to `000`/`001` in polynomial time, polynomial-time reduction of every NP language to that fixed Fano boundary target is equivalent to `PEqualsNP`.

### 7.2 Explicit Section Coexisting with Failed Sign Descent

- **`exchange_global_flip`, `section_and_failed_sign_descent`, `no_binary_exchange_factor`, `odd_fibre_survives_signs`:** Under the pole-flip-invariant exchange sign `(-1)^((u xor a)(v xor a))`, each 5-element legal fibre of `fanoPatch` has `2` positive and `3` negative lifts (and more generally any 5 unit signs have nonzero sum). Instantiating `LGGR.PrimitiveDifference` (`DER-16038`) on legal lifts with residual recording boundary-pole difference and exchange-sign difference exhibits an explicit constant-size section while `DeltaCongruent` fails, ruling out a binary quotient residual factor.

### 7.3 Matchgate Crossing Repair, Planar Fan Chord Geometry, and Disjoint-Crossing Normalizations

- **Walsh–Hadamard NAE table and Pfaffian repair (`walsh_nae_table`, `wire_is_weighted_equality`, `crossing_residuals`, `crossing_and_correction`, `closed_cancellation`):** The unnormalized Walsh transform of a single NAE report grouped by Hamming weight is `[6, 0, -2, 0]`. For 4-terminal weighted equality wires `W(a,b) = 5[a=b]`, the ordinary crossing `X = W(a,c)W(b,d)` has Pfaffian residual `1250`, whereas the fermionic crossing `F = (-1)^(ab) X`, the adjacent closure `C`, and the `1111`-pin `P` all have residual `0`, satisfying `X = F + 50P`. Closing `F` against `C` cancels `1,250` ordinary completions to signed sum `0`.
- **Unit-wire crossing cancellation (`unit_crossing_algebra`, `double_crossing_cancels_in_any_closure`):** For unit equality wires `X_u = F_u + 2P`, composition of 4-terminal 2-to-2 transfer operators satisfies `F_u ∘ F_u = I`, `F_u ∘ P = P ∘ F_u = -P`, and `P ∘ P = P` (0 axioms). Consequently, two consecutive crossings of the same carried wire pair satisfy `(F_u + 2P) ∘ (F_u + 2P) = I` identically inside **any** external 4-terminal linear closure `ext : Bool → Bool → Bool → Bool → Int`—collapsing the naive `4`-term expansion to **`1`** planar term.
- **`k`-crossing single-wire fan collapse and explicit planar chord geometry (`crossing_fan_two_terms`, `planarFanChords_length`, `planarFanChords_planar_noncrossing`, `planar_fan_ordinary_and_fermionic`):** Conditioning on the carried bit `b ∈ {false, true}` of a single wire crossing `k` parallel wires (`k` arbitrary) decomposes both the ordinary fan (`fanOrdinary`) and the fermionic fan (`fanFermionic`) into **`2`** pinned terms (`pin = false` vs. `pin = true`), beating the naive `2^k` expansion for every `k ≥ 2`. Moreover, `planarFanChords k` constructs the explicit `k + 1` cyclic boundary chords (`(0, 1)` on the carried ends and `(2i + 2, 2i + 3)` on each parallel wire) in linear `O(k)` list length, verifies pairwise non-crossing (`planarChordsNonCrossing (planarFanChords k) = true`), and checks `residual4 = 0` on every 4-terminal block (`planar_fan_ordinary_and_fermionic`).
- **Disjoint-pair contrast and explicit wire-weight normalizations (`disjoint_crossings_closure`, `disjoint_two_crossings_normalizations`, `0` axioms `[]`):** Two crossings `X = F + 50P` on disjoint wire pairs cancel to signed sum `0`, showing that `4 -> 1` survival requires shared-pair topology rather than applying to disjoint pairs; the unsigned magnitudes depend on the closing-wire normalization:
  - **Weight-5 `adjacent` closure (`W(a,b) = 5[a=b]`, matching `closed_cancellation`'s `1,250` per copy):** Two independent copies give unsigned total $1250^2 = \mathbf{1{,}562{,}500}$ and four signed contributions **`+390,625, -390,625, -390,625, +390,625`** summing to `0`.
  - **Unit-weight `unitAdjacent` closure (`[a=b]`, giving `50` per copy):** Two independent copies give unsigned total $50^2 = \mathbf{2{,}500}$ and four signed contributions **`+625, -625, -625, +625`** summing to `0`.

### 7.4 Mechanized Exponential Binary-Affine-Cover Lower Bound on the Easy Chain

- **`chainLinkTuples_length`, `chainRelReadouts_length`, `easy_chain_linear_witness`, `chainRelReadouts_legal`, `affine_subspace_chain_card_le`, `easy_chain_affine_cover_lower_bound`:** Consider the loose `m`-link chain `NAE(x_{i-1}, y_i, x_i)` (`i = 1..m`), which admits a trivial linear-time satisfying assignment (`x_i = false, y_i = true`, `easy_chain_linear_witness`). Under the invertible binary linear recoding `(x_0, (y_i ⊕ x_{i-1}, x_i ⊕ x_{i-1}))`, the legal support is `Bool × ({01, 10, 11})^m` of exact size `2 · 3^m`. Any binary affine subspace contained in this support has cardinality at most `2 · 2^m` (`affine_subspace_chain_card_le`, established by induction on `m` using coset-size splitting on each 2-bit block). Therefore every finite list of binary affine subspaces contained in the legal support that covers all legal readouts satisfies:
  $$3^m \le \mathrm{sectors.length} \cdot 2^m \qquad \bigl(\text{i.e., } \mathrm{sectors.length} \ge \lceil (3/2)^m \rceil\bigr).$$
  Thus an exponential blowup in explicit global affine-sector covers occurs already on a linearly decidable chain and does not by itself separate hard from easy instances.

---

## 8. Local-Replacement Cost Systems and Bounded-Degree Graph Reversal Barrier (`DER-44984`, Track C + Reversal Barrier)

In `lean4/Computation/ReplacementCostAndReversalBarrier.lean` (`26` public theorems, `3` zero-axiom `[]`, `51` receipt-checked declarations, `[propext, Quot.sound]`), we formalize Track C's two local-replacement cost systems and establish the single-occurrence-flip reversal defect barrier across chains, stars, and bounded-degree graphs.

### 8.1 Two Local-Replacement Systems: `SupportDeriv` vs. `CountDeriv`

We define two inductive derivation trees over any finite report list `rs : List (Report Nat)`:
- **`SupportDeriv rs`:** Leaves are input reports (`3` ports, Boolean `mixedBit`), combined by pointwise `&&` (`combine`) and existential projection `||` over `x ∈ {false, true}` (`project`).
- **`CountDeriv rs`:** Leaves are `0/1` indicator tables of input reports, combined by exact `Nat` multiplication (`combine`) and exact `Nat` summation over `x ∈ {false, true}` (`project`).

Both systems carry explicit cost measures: `peakArity` (maximum table arity across the derivation) and `totalEntries` (sum of `2^{|ports|}` across all nodes), and both support sound refutations. On a satisfying assignment `supportDeriv_sound` gives `true` and `countDeriv_sound` gives a positive weight. In unrestricted `CountDeriv`, projecting a non-live port a second time scales the table by `2` (`(1, 2, 2, 1) -> (2, 4, 4, 2)` on `NAE(0, 1, 2)`, §11); §11 (`DER-44988`) indexes read-once `ContractionDeriv` by its live port list so exact marginalization forbids double projection, and establishes that **every** nonnegative `CountDeriv` projects onto a same-shape, same-cost `SupportDeriv` Boolean shadow (`countDeriv_shadow_eval`).

- **Single-edge separation (`singleEdge_support_vs_count`, `singleEdge_two_system_fixture`):** On `rs = [Report.mk 0 1 2]` projected onto `[0, 1]`, both derivations have identical `peakArity = 3` and `totalEntries = 8 + 4 = 12`, yet `dSup` evaluates to constant `true` while `dCnt` outputs `(1, 2, 2, 1)` on `(00, 01, 10, 11)`.
- **Acyclic `|B| ≤ 3` blindness of `SupportDeriv` (`supportDeriv_local`, `supportDeriv_hyperforest_le3_trivial`):** Lifting `hyperforest_three_boundary_transparent` (`DER-44979`), any `SupportDeriv H` over any finite 3-uniform hyperforest `H` whose output ports lie inside three distinct non-edge ports `{a, b, c}` evaluates identically to `true` on every assignment.
- **Concrete Fano refutation cost (`fano_support_refutation`):** An explicit `SupportDeriv` tree refutes `fanoComplete` (`ports = []`, `eval ρ = false` for all `ρ`) at `peakArity = 7` and `totalEntries = 599`.

### 8.2 Reversal Defect Barrier Under Single-Port Flips and Simultaneous Report Defects

Every reversal lower bound below holds relative to an explicit **task** (transitioning from a satisfying colouring to its global pole complement), **permitted move** (**single-occurrence flips** `FlipWalk`, changing at most one port per step), and **cost measure** (**peak simultaneously violated reports** `totalDefect` along the walk):

- **PR #526 companion witnesses (`empty_context_counts`, `chain_route`, `hub_flip_cost`, `hub_sum`, `star_peak`):** All 5 theorems of `Review526.lean` are verified inside the core library: a single block reverses between `79` and `432` with peak defect `2` (`chainSteps9 = [0, 4, 2, 5, 3, 6, 7, 8, 1]`), while flipping the shared hub port `0` of a `t`-copy star forces `beforeHub + afterHub ≥ 2t` and hence peak defect **`≥ t`** even along walks that revisit states.
- **All-length `t`-copy chain gluing theorem (`chain_reversal_peak_le_two`):** Upgrading the companion's prose gluing argument to an inductive Lean theorem for **every** `t : Nat`, the `t`-copy chain (`8t + 1` ports, `10t` reports) has zero defect at `chainPoleVal false` and `chainStageState t` (the full pole complement on all `8t + 1` ports) and admits an explicit single-port `FlipWalk` whose simultaneous defect **never exceeds `2`**.
- **Bounded-degree graph / expander reversal lower bound (`cross_edge_has_defect`, `graphDefect_ge_cutSize`, `graph_discrete_ivt`, `graph_expander_reversal_barrier`):** Given any graph `G = (Fin n, edges)`, attach one disjoint `ag23TenPatch` block per edge `e = (u, v)` connecting shared vertex ports `u, v` at patch ports `0, 1` with `7` private interior ports (`max(4, 3Δ(G))` occurrence degree). Every crossing edge `ρ(u) ≠ ρ(v)` forces at least `1` violated report in its disjoint block (`cross_edge_has_defect`), so `totalDefect ρ ≥ cutSize edges (fun v => ρ (.vertex v))` (`graphDefect_ge_cutSize`). Because any single-port flip increases vertex popcount by at most `1`, the discrete intermediate value theorem (`graph_discrete_ivt`) forces every single-port reversal walk from all-`false` vertices to all-`true` vertices to pass through a `target`-vertex cut—yielding peak simultaneous defect at least the `target`-cut expansion `h` (`graph_expander_reversal_barrier`).
- **Concrete 3-regular Petersen witness (`petersen_3regular`, `petersen_bisection_ge_five`, `petersen_reversal_barrier`):** On the 3-regular Petersen graph (`10` vertices, `15` edges, `150` reports, max occurrence degree `≤ 9`), an exhaustive kernel-checked sweep over all `2^10 = 1,024` vertex subsets verifies that every 5-vertex cut crosses at least `5` edges (`petersen_bisection_ge_five`). Hence every single-port reversal walk on the Petersen assembly suffers peak defect **`≥ 5`**, separating it from the equal-size `15`-block chain (`150` reports, peak **`≤ 2`**).
- **Representation-sensitive scope note:** A large single-port reversal barrier does **not** make decision or model counting hard on `graphAssembly G`: changing the permitted move from local single-port flips to global connected-component parity propagation computes `#Models(graphAssembly G) = 2^{c(G)}` directly (§13, `DER-44990`).

---

## 9. Strictly 3-Uniform Linear Machine Compiler and Unused-Flag Accounting (`DER-44986`)

Slice 1 (`DER-44977`) compiled `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets.cnf_to_nae` (`DER-16210`), which emitted repeated-port triples such as `(flag, bot, bot)`. In `lean4/Computation/LinearMachineCompiler.lean` (`20` public theorems, `27` receipt-checked declarations, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we build a direct strictly 3-uniform linear equisatisfiable compiler on `LocalTableau.Machine` using `compileLinear` from `DER-44982`:

- **Three distinct reference wires (`refEqClauses_distinct`, `refEqClauses_iff`):** Over the rectangular finite carrier `FinLinWire V C M`, three distinct constant reference wires `ref0, ref1, ref2` are pinned equal by four distinct-variable signed NAE-3 clauses, eliminating every repeated port in empty, unit, binary, and arbitrary-width clause splits (`chainDistinct_distinct`, `topClauseDistinct_distinct`, `cnfToDistinctSigned_distinct`, `cnfToDistinctSigned_length`, `cnfToDistinctSigned_iff`).
- **Occurrence-copy linear compilation (`compileLinear_length`, `cnfToLinearMonotone_strictlyLinear`, `cnfToLinearMonotone_iff`, `cnfToLinearMonotone_length`):** Piping `cnfToDistinctSigned f` through `compileLinear` (`DER-44982`) yields a strictly 3-uniform, strictly linear pure monotone `AllMixed` hypergraph of exact report count `10 * (|baseVars| + C * M + 3) * (4 + C + Σ|c|) + (4 + C + Σ|c|)`.
- **Direct finite-carrier `LocalTableau.Machine` reduction (`mem_allBoundedTableauVars`, `allBoundedTableauVars_length`, `boundedFormula_iff`, `boundedFormula_size`, `local_machine_to_strictly_linear_monotone`):** Bounding the tableau variable carrier to `BoundedTableauVar w t` (`(t + 1) * w + t` variables) compiles every clocked nondeterministic `LocalTableau.Machine w` (with tap arity `≤ k`) directly into `compileMachineLinear m s t` satisfying `StrictlyLinear`, exact acceptance equisatisfiability, clause count `≤ w + t * (w * 2^(k + 1)) + 1`, and max clause width `≤ k + 2`.
- **Unused-flag `2^U` factor on `FinLinWire` (`finLinWire_unused_flag_doubles_witness` in `DER-44991`):** Because `FinLinWire V C M` allocates `M` flag slots per clause for the common maximum clause width `M` while clause `c` constrains only `|c|` slots, `U = Σ_c (M - |c|)` unused flags remain unconstrained—introducing an extra factor $2^U$ on satisfiable inputs (alongside non-deterministic Tseitin split multiplicities and quadratic `(|V| + C·M) · |cs|` chain sizing). Equisatisfiability in `DER-44986` is unaffected; §14 (`DER-44991`) replaces both `FinLinWire` and `compileLinear` with `SparseWire` (`U = 0`), `relOr3` deterministic splits, and sparse per-variable occurrence chains (`O(|V| + Σ|c|)`).

---

## 10. Full Two-Sided Baker–Gill–Solovay Oracle-Tape Relativization on `StandardTapeClasses` (`DER-44987`)

Slice 5 (`DER-44981`) and Slice 9 (`DER-44985`) established independence of `PolyTimeClasses.PEqualsNP` using the static-budget oracle AST `OProg`. In `lean4/Computation/OracleTapeBGS.lean` (`37` public theorems, `93` receipt-checked declarations, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we extend `Computation.StandardTapeClasses` (`DER-16233`) with an explicit write/clear/query oracle tape supporting arbitrary unbounded loops and adaptive polynomial-time queries, and mechanize **both** directions of **Baker, Gill, and Solovay (1975)**:

- **Conservative equivalence at the empty oracle (`standardP_subset_oracleP`, `standardNP_subset_oracleNP`, `oracleP_empty_iff_standardP`, `oracleNP_empty_iff_standardNP`, `oraclePEqualsNP_empty_iff`):** At `O = fun _ => false`, `OracleP O` coincides identically with `StandardP`, `OracleNP O` with `StandardNP`, and `OraclePEqualsNP O` with `∀ lang, StandardNP lang → StandardP lang`.
- **Separating oracle `B` (`searchVerifier_in_OracleP`, `searchLang_in_OracleNP`, `decodeSpec_encodeSpec`, `bgsOracle_eq_stage`, `no_otm_decides_bgs`, `bgs_separating_oracle`):** A 20-state single-tape oracle TM verifies `tpair x y` in `≤ 5(|w| + 1)² + 4|w| + 4` steps, placing `oracleSearchLang O ∈ OracleNP O` for every `O`, while total Cantor specification coding and stage diagonalization at `c(L + 1)^d < 2^L` construct a computable `bgsOracle` satisfying `¬ OraclePEqualsNP bgsOracle`.
- **Collapsing oracle `A` (`otmTrace_init_query_len_lt`, `bgsCollapseFuel_stabilize`, `bgsCollapseOracle_query`, `oracleP_of_cleanQuery`, `collapseQueryClean`, `bgs_collapsing_oracle`):** Encoding verified bounded-acceptance queries `(code, x, 1^T)` via prefix-tagged bit-doubling `[true] ++ dbl(encodeNPSpec spec) ++ [false, true] ++ dbl x ++ [false, true] ++ replicate T false`, every oracle query issued from a fresh empty oracle tape during `< T` steps has length strictly `< T`, whereas the encoded query itself has length `≥ T + 5` (`otmTrace_init_query_len_lt`). Bounded fuel iteration `bgsCollapseFuel` therefore stabilizes at fuel `|w| + 1` (`bgsCollapseFuel_stabilize`), yielding a **total computable** collapsing oracle `bgsCollapseOracle` that decides whether there exists a certificate `y` of length `≤ T` accepted within `T` steps (`bgsCollapseOracle_query`). Compiling the polynomial-step query constructor `collapseQueryFn` (`≤ 60(|x| + 1)^{k + d + 2}` clean tape steps, `collapseQueryClean`) into a deterministic `OTMProg` via `oracleP_of_cleanQuery` yields `bgs_collapsing_oracle : OraclePEqualsNP bgsCollapseOracle`.

#### WDE-35: Two-Sided Oracle-Tape Relativization (`bgs_full_relativization`)

**Statement** `bgs_full_relativization` exhibits computable oracles `A = bgsCollapseOracle` and `B = bgsOracle` over the unbounded-loop oracle-tape extension of `StandardTapeClasses` such that `(∀ lang, OracleNP EmptyOracle lang ↔ StandardNP lang) ∧ (∀ lang, OracleP EmptyOracle lang ↔ StandardP lang)` holds alongside `OraclePEqualsNP A` and `¬ OraclePEqualsNP B`.

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) over `Computation.StandardTapeClasses` (`DER-16233`).

**Discharges / Extends** Completes both sides of Baker–Gill–Solovay (1975) inside Omega Codex's core Turing-machine stack (`DER-44987`), discharging the collapsing-oracle follow-up left open in `v0.4`.

**Counterexamples / Excluded Scope** *Countermodel:* `bgsCollapseOracle` (`OraclePEqualsNP bgsCollapseOracle`) paired with `bgsOracle` (`¬ OraclePEqualsNP bgsOracle`). *Obstructs:* Any proof strategy for or against `OWE-51` (`StandardP` vs `StandardNP`) whose steps relativize unchanged to arbitrary oracle-tape machines `OTMProg`.

**Lean / Rust / Receipt Pointers** [`lean4/Computation/OracleTapeBGS.lean`](../../../lean4/Computation/OracleTapeBGS.lean), [`der_44987_oracle_tape_bgs.md`](../../../dag/derivations/29_computation/der_44987_oracle_tape_bgs.md), [`computation_oracle_tape_bgs_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_oracle_tape_bgs_verification.json).

---

## 11. Exact Live-Port `ContractionDeriv` Marginals, the Boolean Shadow Theorem, and Factor-Rank Lower Bounds (`DER-44988`)

In `lean4/Computation/CountDerivLowerBounds.lean` (`54` public theorems, `4` zero-axiom `[]`, `97` receipt-checked declarations, `[propext, Quot.sound]`), we repair the exact read-once contraction interface, relate nonnegative counting derivations to Boolean support derivations, and establish both treewidth and exact-`Int` factor-rank lower bounds:

- **Live-port-indexed `ContractionDeriv` and exact marginal semantics (`ContractionDeriv`, `contractionDeriv_ports_nodup`, `contractionDeriv_eval_eq_marginal`, `double_projection_guard_and_overcount_witness`):**
  - *Interface repair:* Indexing `ContractionDeriv rs : List Nat → List Nat → Type` by both absorbed report indices `L` and current live ports `P`, `ContractionDeriv.project` requires **both** closure (`hclosed : ∀ i < rs.length, x ∈ reportPorts rs[i] → i ∈ L`) **and** liveness (`hlive : x ∈ P`), updating live ports to `P.erase x` (`contractionDeriv_ports_nodup`).
  - *Exact marginal theorem (`contractionDeriv_eval_eq_marginal`):* Every `d : ContractionDeriv rs L P` evaluates on every `ρ : Nat → Bool` to the exact sum of `absorbedCount rs L` over all Boolean assignments to the eliminated variables `eliminatedVars rs L P = dedup(leafPorts L) \ P` agreeing with `ρ` on `P`; at `P = []` and `L = range rs.length`, `d` outputs the exact model count.
  - *Counterexamples / Excluded Scope (`double_projection_guard_and_overcount_witness`, `0` axioms `[]`):* *Countermodel:* On the single report `NAE(0, 1, 2)` (`6` satisfying assignments), projecting `2` once yields `(1, 2, 2, 1)` on `(00, 01, 10, 11)`, while projecting `2` a second time in unguarded `CountDeriv` yields `(2, 4, 4, 2)` and total `12 ≠ 6`. *Obstructs:* Treating closure (`x` absent outside `L`) without liveness (`x ∈ P`) as sufficient for exact read-once marginalization.
- **Boolean Shadow Theorem (`countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`, `signed_addition_breaks_shadow`):**
  - Because `(ℕ, +, ·, 0, 1) → ({false, true}, ∨, ∧, false, true)` (`n ↦ decide (0 < n)`) is a semiring homomorphism with trivial additive and multiplicative zero-kernels (`a + b > 0 ↔ a > 0 ∨ b > 0`, `a · b > 0 ↔ a > 0 ∧ b > 0`), mapping every `CountDeriv` node by `CountDeriv.toSupport` commutes identically with evaluation (`countDeriv_shadow_eval`) while preserving `ports`, `peakArity`, and `totalEntries` (`toSupport_ports`, `toSupport_peakArity`, `toSupport_totalEntries`).
  - Consequently, **nonnegative multiplicity cannot shorten zero-count refutations** (`countDeriv_zero_refutation_iff_support_refutation`): a scalar (`ports = []`) `CountDeriv` evaluates to `0` iff its identical-cost `SupportDeriv` shadow evaluates to `false`, connecting nonnegative `CountDeriv` refutation width/size directly to Boolean width/size transfer in the sense of **Ben-Sasson and Wigderson (1999)**. By contrast, signed addition `(+1) + (-1) = 0` (`signed_addition_breaks_shadow`, `0` axioms `[]`) breaks zero-kernel triviality, isolating cancellation (`ℤ`, `𝔽_2`, `ℤ[i]`) as the algebraic ingredient needed to bypass the Boolean shadow.
- **Read-once balanced-separator and general `Int` factor-rank lower bounds (`contraction_lower_bound_of_balanced_boundary`, `graphAssembly_balanced_boundary_from_cut`, `chain_countDeriv_bounded_arity`, `int_linear_dep_of_lt`, `identity_factor_rank_ge`, `parallel_eq_countDeriv_ports_ge`):** Strengthening `ContractionDeriv` with `hlive : x ∈ P` preserves the `1/3–2/3` balanced-subtree separator bound (`peakArity ≥ b`, `totalEntries ≥ 2^b`) and bounded-degree graph cut lifting (`ag23Ten_interior_connected`), contrasted with `chainAssembly (t + 1)` (`peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`), while zero-choice `Int` Gaussian elimination forces `ports.length ≥ 2k`, `peakArity ≥ 2k`, and `totalEntries ≥ 2^{2k}` on **any** `CountDeriv` (with arbitrary report reuse) computing the full `k`-wire parallel-equality table.

#### WDE-36: Exact Live-Port Marginalization and Boolean Shadow Equivalence

**Statement** Every `d : ContractionDeriv rs L P` evaluates to `marginalEval rs L P ρ` (`contractionDeriv_eval_eq_marginal`), and every `d : CountDeriv rs` satisfies `decide (0 < d.eval ρ) = d.toSupport.eval ρ` with `d.toSupport.peakArity = d.peakArity` and `d.toSupport.totalEntries = d.totalEntries` (`countDeriv_shadow_eval`, `countDeriv_zero_refutation_iff_support_refutation`).

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Repairs the v0.4 `ContractionDeriv` double-projection gap (`hlive : x ∈ P`) and resolves how scalar zero-count `CountDeriv` refutations relate to `SupportDeriv` refutations (`countDeriv_zero_refutation_iff_support_refutation`).

**Counterexamples / Excluded Scope** *Countermodel:* `signed_addition_breaks_shadow` (`(1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 0 ∧ (1 : Int) + (-1) = 0`). *Obstructs:* Extending the Boolean shadow equivalence to signed (`ℤ`), modular (`𝔽_2`), or complex/Gaussian-integer (`ℤ[i]`) derivation systems where opposite-sign paths cancel.

**Lean / Rust / Receipt Pointers** [`lean4/Computation/CountDerivLowerBounds.lean`](../../../lean4/Computation/CountDerivLowerBounds.lean), [`review_bridges_check.py`](code/review_bridges_check.py), [`computation_count_deriv_lower_bounds_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json).

---

## 12. Explicit Infinite Constant-Degree Zig-Zag Expander Family (`DER-44989`)

In `lean4/Computation/ExplicitExpanderFamily.lean` (`61` public theorems, `16` zero-axiom `[]`, `89` receipt-checked declarations, `[propext, Quot.sound]`), we mechanize an explicit infinite constant-degree spectral expander family 100% over exact `Int` arithmetic following **Reingold, Vadhan, and Wigderson (2002)** to lift both the single-port reversal barrier (`DER-44984`) and the read-once `ContractionDeriv` lower bound (`DER-44988`) to explicit infinite asymptotic families:

- **Exact integer spectral graph toolkit (`cauchy_schwarz`, `sq_finSum_le`, `weighted_sum_normSq_le`, `adjOp_symm`, `adjOp_contraction`, `cheeger_cutSize_ge`, `spectralBound_sq`, `spectralBound_cube`, `spectralBound_zigzag`):** Formalizes rotation-map graphs `RotGraph N D`, integer spectral expansion `SpectralBound G p q`, integer Cheeger edge expansion `2 * (q - p) * D * k * (N - k) ≤ q * N * cutSize`, graph squaring/cubing, and the Reingold–Vadhan–Wigderson (2002) zig-zag product spectral bound via orthogonal `fPar`/`fPerp` decomposition over `Int`.
- **Finite-field affine plane base expanders (`FinField.*`, `affineFieldGraph_spectralBound`, `baseH2_spectral`, `baseH1_spectral`, `baseB_spectral`, `baseH4_spectral`):** Constructs `𝔽_37` (`field37`, `baseH2`: `37²` vertices, degree `37`, `λ ≤ 1/6`) and `𝔽_37[√2] = 𝔽_1369` (`field1369`, `baseH1`: `37⁴` vertices, degree `37²`, `λ ≤ 1/36`), and combines them into `baseB = baseH1 ⓩ baseH2` (`|V| = 37⁶`, `deg = 37²`, `λ ≤ 6/25`) and `baseH4 = baseB ⓩ baseH2` (`|V| = 37⁸ = expanderD²`, `deg = 37²`, `λ ≤ 101/300`).
- **Fixed-degree infinite iteration and model-specific asymptotic barriers (`expanderG_spectralBound`, `expanderG_bounded_degree`, `expanderG_bisection_linear`, `expanderG_balanced16_linear`, `infinite_bounded_degree_expander_reversal_barrier`, `expander_contraction_lower_bound`):** Iterating `expanderG 0 = rotSq baseB`, `expanderG (t + 1) = rotZigZag (rotSq (expanderG t)) baseH4` preserves fixed uniform degree `expanderD = 37⁴ = 1,874,161` (`≤ 3,748,322` incident edge ends per vertex), vertex count `N_t = 37^{6 + 8t}`, and uniform `SpectralBound (expanderG t) 3 5` for every `t : Nat`:
  1. **Under single-port flips charging simultaneous report violations:** Every bisection crosses `≥ 370,000 * N_t` edges, forcing every `FlipWalk` reversing `graphAssembly (edgesOfRot (expanderG t))` between opposite poles to hit **`≥ 370,000 * N_t`** (`Ω(N_t)`) simultaneously violated reports (vs. `≤ 2` on chains).
  2. **Under live-port-indexed read-once `ContractionDeriv`:** Every `[N_t/16, 15 N_t/16]` cut crosses `≥ 87,850 * N_t` edges, forcing every complete read-once `ContractionDeriv` on `graphAssemblyNat (edgesOfRot (expanderG t))` to have **`peakArity ≥ N_t / 43`** and **`totalEntries ≥ 2 ^ (N_t / 43)`** (vs. `peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)` on chains).

---

## 13. Representation-Sensitive Shortcuts and Quantitative `r`-Erased-Mark Regimes (`DER-44990`)

To demonstrate explicitly that the exponential lower bounds of §§11–12 are **representation- and operation-specific** rather than intrinsic hardness of the underlying equality-assembly or parallel-equality instances, `lean4/Computation/ShortcutsAndQuantitativeErasure.lean` (`24` public theorems, `2` zero-axiom `[]`, `36` receipt-checked declarations, `[propext, Quot.sound]`) places polynomial-time shortcuts right beside those lower bounds and quantifies partial witness erasure across `r` erased marks:

1. **Connected-component shortcut on `graphAssembly G` (`graphAssembly_models_count_eq_two_pow_components`, `expanderG_shortcut_beside_contraction`, `triangleParityConflict_unsat`):**
   - Because each `ag23TenPatch` block forces vertex agreement `ρ(u) = ρ(v)` with a unique interior lift (`×1`), satisfying colourings of `graphAssembly edges` biject onto assignments constant on every connected component of `G`:
     $$\#\mathrm{Models}\bigl(\mathrm{graphAssembly}(G)\bigr) = 2^{c(G)},$$
     where `numComponents n edges` (`c(G)`) is computed constructively by finite reachability closure (`compRep`).
   - On the infinite constant-degree expander family `expanderG t` (`DER-44989`), positive bisection/cut expansion implies connectedness (`numComponents_eq_one_of_positive_cuts`, `expanderG_connected`: `c(expanderG t) = 1`), so component collapse determines **`#Models = 2`** directly (`expanderG_shortcut_beside_contraction`) on the **exact same** hypergraph family where every read-once `ContractionDeriv` requires `≥ 2^{N_t / 43}` table entries! Attaching a single `negGadget` (`x ≠ y`) across a connected component immediately collapses `AllMixed` to `0` models (`triangleParityConflict_unsat`, `0` axioms `[]`—the frustration/odd-cycle regime).
2. **Compact `k`-wire parallel equality vs. flat table rank (`parallel_eq_compact_and_bit_flip_sensitive`):** Direct circuit/query evaluation `parallelEqCircuit` decides `k`-wire parallel equality in **`k` coordinate comparisons**, while flipping any single one of the `2k` input bits flips a satisfied state to `false` (`2k` flip sensitivity), contrasting compact circuit representation with `CountDeriv`'s explicit truth-table factor-rank lower bound `2^{2k}` (`DER-44988`).
3. **Quantitative `r`-erased-mark interpolation (`bipartiteAdjCheck_spec`, `solvePartialErasure_spec`, `quantitative_erasure_regimes`):** Given `m_marked` witnessed triples (`MarkedReport`: 1 disequality edge per triple) and `r` erased triples (`Report Nat`: choosing `w ∈ {false, true}` selects `(a, b)` vs `(a, c)`), `solvePartialErasure` branches over all `2^r` mark completions and runs constructive BFS 2-colouring (`bipartiteAdjCheck_spec`) on each induced `(m_marked + r)`-edge graph in bounded work $T(n, m, r) \le 2^r (2n + 6m + 2)$:

| Erased marks $r$ (out of $m$ triples on $n$ ports) | Induced problem | Verified `solvePartialErasure` work bound |
|---|---|---|
| $r = 0$ (all witness bits retained) | Pure 2-colouring / $\mathbb{Z}/2$ gauge balance (`DER-192`, `DER-155`) | $\le 2n + 6m + 2 = O(n + m)$ (`r = 0` specialization) |
| $r = O(1)$ (constant erased marks) | Constant-branch bipartite check | $2^r (2n + 6m + 2) = O(n + m)$ |
| $r \le c \log_2(n + m)$ (logarithmic erasure) | Polynomial-branch bipartite check | $\le (n + m)^c (2n + 6m + 2) = O\bigl((n + m)^{c+1}\bigr)$ |
| $r = m$ (complete witness erasure) | Full Monotone NAE-3-SAT (`DER-44977`, `DER-44991`) | $\le 2^m (2n + 6m + 2)$ |

#### WDE-38: Representation Shortcut on Expanders and Quantitative Partial Erasure

**Statement** For every finite graph `(n, edges)`, `graphAssemblyModelCount n edges = 2 ^ numComponents n edges` (`graphAssembly_models_count_eq_two_pow_components`), specializing to `2` on `expanderG t` beside `totalEntries ≥ 2 ^ (N_t / 43)` for read-once `ContractionDeriv` (`expanderG_shortcut_beside_contraction`); and `solvePartialErasure n marked erased` decides `PartiallyMarkedSat` in work `≤ 2 ^ erased.length * (2 * n + 6 * (marked.length + erased.length) + 2)` (`solvePartialErasure_spec`).

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Establishes representation sensitivity of the `DER-44988`–`DER-44989` lower bounds and bridges `r = 0` (`DER-44977`) continuously to `r = m` across `r`.

**Counterexamples / Excluded Scope** *Countermodel:* `expanderG_shortcut_beside_contraction` (`2` models via component collapse vs `≥ 2^{N_t/43}` entries in `ContractionDeriv`) and `triangleParityConflict_unsat` (`0` models when one disequality `negGadget` closes an odd parity loop). *Obstructs:* Inferring Turing-machine or circuit intractability of an instance family from a lower bound on explicit truth-table contraction (`ContractionDeriv` / `CountDeriv`) or single-port `FlipWalk` defect alone.

**Lean / Rust / Receipt Pointers** [`lean4/Computation/ShortcutsAndQuantitativeErasure.lean`](../../../lean4/Computation/ShortcutsAndQuantitativeErasure.lean), [`review_bridges_check.py`](code/review_bridges_check.py), [`computation_shortcuts_and_quantitative_erasure_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_shortcuts_and_quantitative_erasure_verification.json).

---

## 14. Sparse Symmetry-Normalized `#P` Compiler, Linear ETH Transfer, and Binary Runtime Accounting (`DER-44991`)

Section 4 (`x_or_y_three_models_unpinned_impossible`) ruled out raw `×1` `#P` parsimony into unpinned monotone NAE, and Section 9 (`finLinWire_unused_flag_doubles_witness`) isolated the `2^U` unused-flag factor and quadratic rectangular occurrence grid of `DER-44986`. In `lean4/Computation/SparseCountingCompiler.lean` (`39` public theorems, `61` receipt-checked declarations, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`), we construct a **sparse (`U = 0`), linear-size, symmetry-normalized `#P`-parsimonious compiler** and make binary input/verifier/clock bit-length accounting explicit:

- **Zero-unused-flag wire carrier (`SparseWire V cs`, `allSparseWires_nodup`, `mem_allSparseWires`, `allSparseWires_length`):** Allocates exactly `k - 3` deterministic-split auxiliaries `(idx, j)` for each clause `idx` of width `k ≥ 4` (`U = 0` unused flags), plus base variables `baseVars` and three reference wires `ref0, ref1, ref2` (`|W| = |V| + 3 + Σ_c (|c| - 3)`).
- **Deterministic clause-to-signed-NAE bijection (`cnfClauseToSparseSigned`, `cnfToSparseSigned_iff_pinned`):** Using `ag23Lines` on empty clauses and `antipodalSplitClauses` (`relOr3` from `DER-44982`) on width `≥ 4`, every satisfying base assignment `σ` extends to a **unique** `SparseWire` assignment with `ref0 = false` (`sparseTargetAssign σ`), and `0` extensions when `σ` falsifies `F`.
- **Linear-size occurrence-indexed monotone compiler (`compileLinearSparse`, `compileLinearSparse_length`, `compileLinearSparse_strictlyLinear`):** Instead of allocating a rectangular `|W| × |cs|` chain grid (`Θ((|V| + Σ|c|)²)`), `compileLinearSparse` builds an `ag23TenPatch` chain for wire `v` of length equal only to **`occCount v cs`**, emitting **`31 * cs.length`** strictly 3-uniform, strictly linear monotone reports—**linear** `O(|V| + Σ|c|)` in formula length (`CNF.totalLiterals`).
- **Exact symmetry-normalized `#P` parsimony (`sparse_counting_compiler_main`, `or2Formula_sparse_counts`, `local_machine_sparse_counting`):**
  $$\#_{\mathrm{pinned}}(\mathrm{compileSparse}\ F) = \#F \qquad\text{and}\qquad \#_{\mathrm{unpinned}}(\mathrm{compileSparse}\ F) = 2 \cdot \#F.$$
  On $x \lor y$, `or2Formula_sparse_counts` verifies `#F = 3`, `pinned = 3`, and `unpinned = 6`. Chained with `BoundedTableauVar w t` (`boundedFormula_count_eq_machine_witnesses`), `local_machine_sparse_counting` establishes exact `×1` pinned (`×2` unpinned) witness-count preservation for every clocked nondeterministic `LocalTableau.Machine`.
- **Linear ETH exponent preservation vs. quadratic dilution (`eth_linear_vs_quadratic_exponent_transfer`) and explicit binary runtime accounting (`encodeReportBin_length_le`, `verifyColoringLinear_spec`, `clock_value_vs_bitlength`):** Under linear report count $M \le c \cdot n$, a $2^{\delta n}$ lower bound transfers with constant-factor density $\delta / c$ (`c · δ' ≥ δ`), whereas a quadratic blowup $M = c \cdot n^2$ dilutes any $2^{\varepsilon M}$ exponent to $\sqrt{M}$ (`eth_linear_vs_quadratic_exponent_transfer`). Encoding each port in binary (`BinaryCoding.toBits`) bounds encoded instance bit-length by `3 * m * (log2Ceil N + 3)` (`O(m log N)`, `encodeReportBin_length_le`), `verifyColoringLinear` checks `AllMixed` in **`3 * m` coordinate reads** (`verifyColoringLinear_spec`), and `clock_value_vs_bitlength` separates unary step budget $t = 2^b$ (`b + 1` binary bits) from input word length $|x|$, making explicit why tableau size `poly(|x|, t)` is polynomial in `|x|` only when `t` is bounded by `poly(|x|)` rather than supplied in binary.

#### WDE-40: Sparse Symmetry-Normalized `#P` Compilation (`sparse_counting_compiler_main`)

**Statement** For every duplicate-free variable list `baseVars` and CNF `f` over `baseVars`, `compileCNFLinearSparse baseVars f` is strictly 3-uniform and strictly linear of report count `31 * (cnfToSparseSigned f).length` (`O(|V| + Σ|c|)`), with `pinnedSparseModelCount baseVars f = cnfModelCount baseVars f` and `unpinnedSparseModelCount baseVars f = 2 * cnfModelCount baseVars f`.

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Resolves the counting-upgrade question of `v0.4` on the exact symmetry-normalized target (`pinned = #F`, `unpinned = 2 · #F`) while improving report complexity from quadratic rectangular padding (`DER-44986`) to linear `O(|V| + Σ|c|)`.

**Counterexamples / Excluded Scope** *Countermodel:* `or2Formula_models_eq_three` / `x_or_y_three_models_unpinned_impossible` (`#F = 3`, ruled out as an unpinned monotone NAE count) and `finLinWire_unused_flag_doubles_witness` (`U = 1` unused rectangular flag doubling `2` models to `4`). *Obstructs:* Claiming raw unpinned `×1` `#P` parsimony on odd-count formulas, or claiming parsimony on `FinLinWire` without eliminating unused rectangular flags (`U = 0`).

**Lean / Rust / Receipt Pointers** [`lean4/Computation/SparseCountingCompiler.lean`](../../../lean4/Computation/SparseCountingCompiler.lean), [`review_bridges_check.py`](code/review_bridges_check.py), [`computation_sparse_counting_compiler_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_sparse_counting_compiler_verification.json).

---

## 15. Unified Finite Boundary Projection Across Computation Stages (`DER-44992`)

Stepping back across both this package and the companion `from_u0_to_computation` monograph, witness erasure, machine tableau acceptance, multiway trace quotients, reversible Landauer sink bounds, and quantum amplitude interference are all instances of a single operation—**finite boundary pushforward** along a projection $q : E \to B$ over a commutative additive monoid $(M, +, 0)$:
$$(q_* w)(b) := \sum_{e \in E,\; q(e) = b} w(e).$$

In `lean4/Computation/BoundaryProjectionBridge.lean` (`11` public theorems, `1` zero-axiom `[]`, `15` receipt-checked declarations, mirrored in `FromU0ToComputation.BoundaryProjectionBridge`), we formalize `pushforward ops domE q w` and establish five unifying laws:

1. **Functoriality and semiring shadow (`pushforward_id`, `pushforward_comp`, `pushforward_hom`):** Pushforward composes along $E \xrightarrow{q} B \xrightarrow{r} C$ (`(r ∘ q)_* w = r_* (q_* w)`) and commutes with every additive monoid homomorphism $\phi : M_1 \to M_2$ (`\phi((q_* w)(b)) = (q_* (\phi \circ w))(b)`).
2. **Support vs. multiplicity vs. cancellation (`support_pushforward_commutes`, `signed_and_phased_cancellation_break_support`):** Mapping retained witness lists (`listOps`) by `.length` yields `Nat` multiplicity (`retained_length_eq_nat_pushforward`), and mapping `Nat` multiplicity by `0 < n` yields `Bool` support (`support_pushforward_commutes`: nonnegative counts cannot vanish on nonempty fibres). Over `Int` (`intOps`) and Gaussian integers `GI = ℤ[i]` (`giOps`), nonzero fibre weights `(+1) + (-1) = 0` and `(1, 0) + (-1, 0) = (0, 0)` sum to `0` (`signed_and_phased_cancellation_break_support`), showing where destructive interference departs from `Bool`/`Nat` erasure.
3. **Schedule count vs. causal-quotient class count (`schedule_vs_quotient_class_multiplicity`, `diamond_schedule_vs_class_counts`, `0` axioms `[]`):** Factoring $E \xrightarrow{\pi} Q \xrightarrow{\bar{q}} B$ (such as sequential rewrite schedules $E$ modulo Mazurkiewicz/causal equivalence $\pi$ onto causal DAG classes $Q$ before reading endpoint $B$, cf. **Wolfram 2026** on multiway observer-projection comparisons of $\mathsf{P}$ vs. $\mathsf{NP}$) shows that raw schedule multiplicity `((\bar{q} ∘ \pi)_* 1)(b)` weights each causal class $c \in Q$ by its foliation fibre size $(\pi_* 1)(c)$, strictly exceeding unweighted class count `(\bar{q}_* 1)(b)` on any diamond with $\ge 2$ interleavings (`2 ≠ 1` on `swap2Sys` `12012 -> 21021`).
4. **Fibre descent vs. fibre aggregation (`fibre_descent_vs_fibre_aggregation`):** Every map `w : E → M` has a well-defined pushforward sum `q_* w : B → M` even when `w` is **not** constant on fibres (`FibreConstant q w`, i.e., $w = \bar{w} \circ q$ fails)—separating authorization/descent obstructions (`DER-189`–`190`, `DER-44983` §7.2) from marginal counting and amplitude summation.

| Stage / Module | Total Space $E$ | Boundary $B$ & Projection $q : E \to B$ | Value Carrier $M$ (`q_* w`) | What $(q_* w)(b)$ Records |
|---|---|---|---|---|
| 1. Witness erasure (`DER-44977`, `DER-44985`) | Marked pairs / colourings $(x, y)$ | Exposed first end $x$ (`fst`) | Retained list / `Bool` (`∨`) | Retained certificates vs. `NP` existence `∃ y, R(x, y)` |
| 2. Tableau & sparse `#P` (`DER-16200`, `DER-44991`) | Accepting runs / pinned `SparseWire` lifts | Input word $x$ | `Bool` (`∨`) vs. `Nat` (`+`) | Decision (`LocalTableau`) vs. `#P` witness count `#F` (`2 · #F` unpinned) |
| 3. Local replacement (`DER-44984`, `DER-44988`) | Interior assignments on eliminated ports | Live boundary ports `P` | `Bool` (`SupportDeriv`) vs. `Nat` (`ContractionDeriv`) | Support (`true`) vs. exact marginal (`(1,2,2,1)`, Boolean shadow `0 < n`) |
| 4. Finite paths (`OmegaOnePaths`) | Typed trajectories `FinitePath R u v` | Endpoint pairs `(u, v)` | `Type` / `List` vs. `Prop` / `Bool` | `historyCategory` vs. propositional truncation `Nonempty` |
| 5. Multiway causal invariance (`MultiwayCausalInvariance`, Wolfram 2026) | Sequential foliations `MPath M s t` | Causal classes $Q = \mathrm{MPath}/{\sim}$ vs. endpoints $B$ | `Nat` schedule count vs. `Nat` class count | `2` schedules vs. `1` causal DAG on `12012` (`6` vs. `1` on `12012012`) |
| 6. Reversible / Landauer erasure (`CombinatorAndReversibleBasis`) | Full state `Fin (2^n)` | Retained $(n-k)$-bit output (`dropBits`) | `Nat` (`+` of unit weights) | Uniform Landauer fibre size $(q_* 1)(b) = 2^k \le s$ |
| 7. Matchgates & sign cancellation (`DER-12901`, `DER-44980`, `DER-44983`) | Internal matchgate / pole-flip states | External boundary pins | `Int` (`+`) | Pole-flip signed sum `0` and fermionic `4 -> 1` crossing cancellation |
| 8. Quantum circuits (`BookedPhase`, `QuantumCircuitBridge`, `CyclotomicQFT`) | Computational paths / basis histories | Output basis state $\|b\rangle$ | `GI = ℤ[i]` / `ℤ[ζ_8]` (`+`) | Constructive peak vs. destructive zero (`Deutsch–Jozsa`, `Grover`, `QFT`) |

#### WDE-42: Functorial Finite Boundary Pushforward (`BoundaryProjectionBridge`)

**Statement** `pushforward ops domE q w` satisfies `pushforward_comp`, `pushforward_hom`, `support_pushforward_commutes` (`Bool` shadow of `Nat`), `signed_and_phased_cancellation_break_support` (`Int` and `GI = ℤ[i]`), `schedule_vs_quotient_class_multiplicity` (`diamond_schedule_vs_class_counts`), and `fibre_descent_vs_fibre_aggregation`.

**Holds On (Terms)** `S0_lean_core_host` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

**Discharges / Extends** Unifies the projection semantics shared by `DER-44977`–`DER-44991` and `FromU0ToComputation` (`MultiwayCausalInvariance`, `CombinatorAndReversibleBasis`, `QuantumCircuitBridge`, `CyclotomicQFT`).

**Counterexamples / Excluded Scope** *Countermodel:* `diamond_schedule_vs_class_counts` (`2 ≠ 1` between schedule count and causal-class count) and `fibre_descent_vs_fibre_aggregation` (`w = [1, 2]` on a single 2-point fibre has pushforward `3` while `¬ FibreConstant q w`). *Obstructs:* Identifying multiway schedule counts with causal-class counts, or confusing fibrewise descent (`w = wBar ∘ q`) with fibrewise summation (`q_* w`).

**Lean / Rust / Receipt Pointers** [`lean4/Computation/BoundaryProjectionBridge.lean`](../../../lean4/Computation/BoundaryProjectionBridge.lean), [`FromU0ToComputation/BoundaryProjectionBridge.lean`](../from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean), [`multiway_causal_check.py`](../from_u0_to_computation/code/multiway_causal_check.py), [`computation_boundary_projection_bridge_verification.json`](../../../dag/derivations/29_computation/evidence/lean_receipts/computation_boundary_projection_bridge_verification.json).

---

## 16. Reconciliation of `dag/derivations/29_computation/` and `authorization_an_incompleteness_theory`

An LF-SHA-256 audit of all 42 files in `C:\.ana\authorization_an_incompleteness_theory` against the pinned Omega Codex revision (`evidence/auth_incompleteness_audit.json`) found:

- **All 11 `.lean` files (79 theorems) are already present in Omega Codex:** 10/11 are LF-SHA-256 identical verbatim under `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and `dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/`; the 11th (`formal/primitive_difference_p0_bridge.lean`) differs only by the namespace rename `GrokPdNight20260814` $\to$ `ProjectionFiber`. All 79 theorems are already core-reconstructed in `DER-188` (`DiagonalHalting.lean`), `DER-189` (`AuthorizationBoundary.lean`), and `DER-190` (`AuthorizationMachines.lean`). No theorem was missing or needed re-import.
- **25/42 files** are LF-SHA-256 identical; **13/42** differ only by recovery banners, namespace rename, or directory prefix rename (`projection_obstruction/` $\to$ `002_projection_obstruction/`); **4/42** are non-theorem support logs containing no claims beyond the archived v0.14 ledger.
- **Concrete Rust defect repaired & explicit Lean 4.35.0 formal replay recorded (`code/rust/src/auth_incompleteness/`):** Updating the four Rust files to `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and restoring the exact LF `evidence/reconstructed/lean-toolchain` (`leanprover/lean4:v4.32.2\n`, SHA-256 `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`) restored **32/32 offline tests passing** (`carrier_candidates`: 8/8; `replay_packet`: 24/24). Because `replay_packet.rs:382` returns early if `elan` is absent, we additionally executed `auth_incompleteness_replay --formal-replay` directly with `elan 4.1.2 (58e8d545e 2025-05-26)` and `leanprover/lean4:v4.35.0` and archived the CLI report with `elan_version` and `formal_replay_toolchain` added as run metadata at `evidence/auth_incompleteness_formal_replay.json` (`"verification_status": "verified"`, `"formal_replay": "pass"`, `"terminal": "open"`). Under `validate_derivation_dag` (`validate.rs:860`), `OWE-4264` stays open in the DAG with its Rust repair and explicit formal-replay receipt documented in `dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`.

---

## 17. Claim Hygiene Summary, Next Tests Needed, and References

1. **What this work supports:**
   - Core-only Lean 4.33.0 verification (**459 public theorems** [`76` with zero axioms `[]`]; **727 total receipt-checked theorems** including private helpers [`149` zero-axiom `[]`]; `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) across 16 modules (`DER-44977`–`DER-44992`): the 1-bit witness-erasure threshold (`DER-44977`), pole-flip-invariant boundary relation classification (`DER-44978`), Fano-free linear `AG(2,3)` obstructions + `×1` double-punctured `AG(2,3)` patch + Boolean-support hyperforest 3-boundary transparency (`DER-44979`), global pole-flip doubling, odd-count parity obstruction (`x ∨ y`), and sealed-interior vs breached-interior modular counts (`DER-44980`), abstract `PolyTimeClasses` cost-model independence (`DER-44981`), arbitrary-arity strictly linear `×1` realization on explicit finite carriers `Fin (k + m)` (`DER-44982`), Fano dual-interface retraction + planar `k`-fan chord geometry (`2^k -> 2`) + both disjoint-crossing normalizations (`1,562,500` vs `2,500`) + easy-chain affine-cover lower bound (`DER-44983`), `SupportDeriv` vs. `CountDeriv` separation + single-port reversal barriers (`DER-44984`), `0`-axiom second-end erasure equivalence + grammar/charge separation + three-target symmetry with both actions named (`DER-44985`), rectangular linear `LocalTableau` compilation (`DER-44986`), full two-sided Baker–Gill–Solovay relativization (`bgsOracle` + `bgsCollapseOracle`, `DER-44987`), live-port-indexed `ContractionDeriv` exact marginals + the Boolean Shadow Theorem + treewidth and `Int` factor-rank lower bounds (`DER-44988`), infinite constant-degree Reingold–Vadhan–Wigderson zig-zag expanders `expanderG t` (`DER-44989`), `#Models(graphAssembly G) = 2^{c(G)}` expander shortcut + quantitative `T(n, m, r) ≤ 2^r (2n + 6m + 2)` partial-erasure regimes (`DER-44990`), sparse (`U = 0`) linear-size `O(|V| + Σ|c|)` symmetry-normalized `#P` compilation (`pinned = #F`, `unpinned = 2 · #F`), linear ETH exponent transfer, and binary runtime accounting (`DER-44991`), and functorial finite boundary pushforward `(q_* w)(b)` across `List`, `Bool`, `Nat`, `Int`, and `GI = ℤ[i]` (`DER-44992`).
   - Standalone zero-float Python verification (`erasure_census.py`, `review_bridges_check.py`, `check_526.py`, `check_gambit.py`), verified 42-file LF-SHA-256 provenance audit of `C:\.ana\authorization_an_incompleteness_theory`, `32/32` offline `tfqm_auth_incompleteness` tests, and explicit Lean 4.35.0 `auth_incompleteness_replay --formal-replay` `PASS` receipt.
2. **What this work does not support:**
   - It does **not** resolve `OWE-51` ($\mathsf{P}$ vs. $\mathsf{NP}$ for deterministic Turing machines), does **not** establish a super-polynomial lower bound on general polynomial-time algorithms or on signed/modular/quantum cancellation proof systems (where `signed_addition_breaks_shadow` shows the Boolean shadow does not apply) or on non-read-once scalar `SupportDeriv` / `CountDeriv` refutations of UNSAT expanders, does **not** mechanize Erdős–Hajnal high-girth 3-chromatic hypergraphs or general planar FKT Pfaffian determinant evaluation in Lean (cited as `IMPORTED` / open targets), and does **not** assert minimum patch size or optimal expander degree.
3. **Narrowest defensible claim:**
   - For a declared calculus, `PEqualsNP` is equivalent (`0` axioms `[]`) to polynomial-cost preservation under bounded second-end erasure (`DER-44985`), and on `StandardTapeClasses` unbounded-loop oracle Turing machines admit both a computable separating oracle `B` and a computable collapsing oracle `A` (`DER-44987`); erasing `r` witness bits out of `m` difference reports interpolates at $O(2^r(n+m))$ from linear-time bipartite parity (`r = 0`, `DER-44977`) to full Monotone NAE-3-SAT (`r = m`, `DER-44990`), into which arbitrary CNF and clocked `LocalTableau.Machine` instances compile sparsely in linear size `O(|V| + Σ|c|)` with exact symmetry-normalized witness counts `pinned = #F` and `unpinned = 2 · #F` (`DER-44991`); live-port-indexed read-once `ContractionDeriv` computes exact marginals and requires `≥ 2^{N_t/43}` entries on `expanderG t` (`DER-44988`–`44989`) even though connected-component collapse computes `#Models = 2` on the same instances (`DER-44990`), while every zero-count scalar `CountDeriv` refutation projects onto an identical-cost `SupportDeriv` refutation (`DER-44988`); and finite boundary pushforward `(q_* w)(b) = Σ_{q(e)=b} w(e)` unifies retained witnesses, Boolean support, multiplicity, signed cancellation, and $\mathbb{Z}[i]$ phase interference while separating schedule counts from causal-class counts and fibre descent from fibre aggregation (`DER-44992`).
4. **Next tests needed:**
   - Test whether **non-read-once** scalar (`ports = []`) `SupportDeriv` (and hence, by `countDeriv_zero_refutation_iff_support_refutation`, nonnegative scalar `CountDeriv`) refutations on UNSAT high-treewidth / expander assemblies admit a Ben-Sasson–Wigderson-style width-to-size super-polynomial lower bound in core Lean, and contrast them against signed (`ℤ`) or `𝔽_2`-linear cancellation refutations.
   - Explore explicit low-degree Ramanujan / Cayley expanders (degree `≤ 6`) and full planar FKT Pfaffian contraction inside core Lean to tighten concrete degree constants and extend matchgate evaluation from 4-terminal fans to arbitrary planar graphs.

### References

- **Baker, T., Gill, J., & Solovay, R. (1975).** Relativizations of the $\mathcal{P} =? \mathcal{NP}$ question. *SIAM Journal on Computing*, 4(4), 431–442.
- **Ben-Sasson, E., & Wigderson, A. (1999 / 2001).** Short proofs are narrow—resolution made simple. *Electronic Colloquium on Computational Complexity (ECCC)*, TR99-022; *Journal of the ACM*, 48(2), 149–169.
- **Erdős, P., & Hajnal, A. (1966).** On chromatic number of graphs and set-systems. *Acta Mathematica Academiae Scientiarum Hungaricae*, 17(1–2), 61–99.
- **Reingold, O., Vadhan, S., & Wigderson, A. (2002).** Entropy waves, the zig-zag graph product, and new constant-degree expanders. *Annals of Mathematics*, 155(1), 157–187.
- **Wolfram, S. (2026).** Ruliological and multiway observer-projection framing of $\mathsf{P}$ versus $\mathsf{NP}$ (compared in §15 against typed finite boundary pushforwards `q_* w` and schedule-vs-causal-class multiplicities).

