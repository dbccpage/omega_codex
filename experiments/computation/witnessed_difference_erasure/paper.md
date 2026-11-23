# Witnessed-Difference Erasure: Boundary Relations, Local Replacement Obstructions, and Cost-Model Independence Around `OWE-51`

**Authoring workspace:** `experiments/computation/witnessed_difference_erasure/`  
**Pinned base revision:** `88071094e379586a2707d34142caa96729ffabad`  
**Target obligation:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN` — remains `OPEN`)  
**Formal verification:** 5 core-only Lean 4.33.0 modules (`98` public theorems, zero `sorryAx`, zero `Classical.choice`, zero Mathlib, all axioms within `[propext, Quot.sound]`), exact integer Python census, and offline Rust verification (`tfqm_auth_incompleteness`, `32/32` tests).

---

## Abstract

In a setting built from self-witnessed differences, a distinction between occurrences can obtain locally while a report forwarded to a coarser presentation records only that a difference occurred among three occurrences, erasing which pair carried the witness. Holding a two-pole readout fixed (`Bool`), retaining that single witness bit per 3-occurrence report reduces global compatibility to graph bipartiteness ($\mathbb{Z}/2$ gauge balance), whereas erasing that single bit yields Monotone Not-All-Equal 3-SAT (`AllMixed`). Starting from an author-supplied seed formalizing the punctured Fano plane's forced-agreement compression (`×5` interior multiplicity), we develop five core-only Lean 4.33.0 slices and an exact integer census around `OWE-51`:

1. **Single-Bit Erasure Threshold and Machine Reduction (`DER-44977`):** Formalizes the witness-erasure identity, arbitrary-context `×5` counting compression for punctured Fano patches, direct equivalence between 1-bit witness retention and `TagColouring` (`DER-192`) / `SignedGraphBalance` (`DER-155`), and an end-to-end reduction from clocked nondeterministic `LocalTableau.Machine` (`DER-16200`) through `SATGraphGadgets` (`DER-16210`) to pure monotone `AllMixed` using a 7-report linear punctured-Fano negation gadget.
2. **Exact Classification of Boundary Relations (`DER-44978`):** Establishes that a finite $k$-ary Boolean relation is boundary-realizable by a finite monotone 3-uniform difference patch if and only if it is invariant under global pole flip $b \mapsto \neg b$, alongside concrete multiplicity contrasts (5-vertex non-linear `EQ_2` with multiplicity `4`, and a 2-edge tree on 4 boundary ports with multiplicity histogram `0:2, 1:10, 2:4`).
3. **Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`):** Exhibits Fano-free unsatisfiable linear 3-hypergraphs (`AG(2,3)` / $\mathrm{STS}(9)$, 9 vertices, 12 lines, in which every 7-vertex subset spans at most 5 lines); discovers that deleting any two intersecting lines from `AG(2,3)` yields a strictly linear, Fano-free, **parsimonious (`×1`)** forced-equality patch with a unique interior realization `(a, !a, !a, a, !a, !a)` and exact arbitrary-context count preservation; and establishes the **Hyperforest 3-Boundary Transparency Theorem**, showing that no finite 3-uniform hyperforest of any size can force any binary or non-edge ternary boundary relation (`|B| = 4` is the exact threshold).
4. **Pole-Flip Involution, Sign Cancellation, and Modular Blindness (`DER-44980`):** Connects global pole flip to `SignCancellation.involution_cancel` (`DER-12901`), establishes `totalCountHead = 2 * halfCount`, and exhibits finite countermodels showing blindness of mod-2 and mod-5 model counts to satisfiability.
5. **Cost-Model Independence (`DER-44981`):** Constructs a finite-AST adaptive bounded-query oracle algebra `OProg` with an explicit total coding and computable stage-diagonalizing oracle `diagOracle`, showing that `searchLang diagOracle` lies in `NP` but not `P` of `oModel diagOracle`. Paired with `PolyTimeClasses.fnModel_PEqualsNP` (`DER-191`), this shows that `PEqualsNP` is independent of the four abstract cost-model and pairing laws (`CostModel`, `PairLen`, `Projection`, `PairTransport`).

Finally, a complete 42-file LF-SHA-256 reconciliation of `C:\.ana\authorization_an_incompleteness_theory` against `dag/derivations/29_computation/` confirms that all 11 external Lean files (79 theorems) are already accounted for in `DER-188`–`DER-190`, and repairs the stale archive paths and missing `lean-toolchain` in `code/rust/src/auth_incompleteness/` (`32/32` offline tests passing). **`OWE-51` remains open.**

---

## 1. Witnessed-Difference Presentations and the Single-Bit Erasure Threshold (`DER-44977`)

### 1.1 Refinement Order Without a Clock

Let a richer presentation $r$ and a coarser presentation $q$ satisfy $q = f \circ r$. This defines an order of refinement without assuming an external clock: $r$ carries enough structure to recover $q$, whereas a receiver holding only $q$ must ask whether the reports in $q$ admit a compatible refinement in $r$. Computational cost enters when one asks for a single uniform rule that outputs a yes/no verdict from any finite report diagram and counts operations as the diagram grows.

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
- **Arbitrary-context compression (`replace_in_context`, `replace_fano_in_reports`, `countModels_fano_compression`):** In any larger difference hypergraph `ctx` meeting a punctured Fano patch only at boundary ports `(a, b, c)`, replacing the 6 patch reports by identifying `a = b = c` (`mergePort`) preserves satisfiability exactly and multiplies the exact model count on any finite ambient vertex set by **5**:
  $$\mathrm{countModels}(n + 4, \text{fanoPatch} \cup \text{ctx}) = 5 \cdot \mathrm{countModels}(n, \text{mergePort}(\text{ctx})).$$

### 1.4 End-to-End Core Reduction from Clocked Nondeterministic Machines

Previously, `Computation.LocalTableau` (`DER-16200`) and `Computation.SATGraphGadgets` (`DER-16210`) reduced clocked local Boolean machines (`LocalTableau.Machine`) to CNF and then to **signed** NAE-3-SAT (`cnf_to_nae`). To eliminate all negative literals while staying strictly linear (distinct triples share at most one occurrence), we introduce a 7-report negation gadget `negGadget(x, y)`:

- Six reports form a punctured Fano patch forcing three boundary ports `(x, x_1, x_2)` to agree (`x = x_1 = x_2`), where `x_1, x_2` are fresh interior ports.
- A seventh report `(x_1, x_2, y)` forces `y ≠ x_1 = x`.

Because `(x_1, x_2)` is the omitted seventh Fano line `(0,1,2)` replaced by `(x_1, x_2, y)` with `y` outside the patch, every pair of triples in `negGadget` intersects in at most one occurrence (`negGadget_uniform_and_linear`). Chaining this gadget with `SATGraphGadgets.cnf_to_nae` yields:

- `signed_nae_iff_monotone_mixed`: Any signed NAE-3-SAT instance is equisatisfiable with a pure monotone `AllMixed` instance of size `7 * nVars + nClauses`.
- `local_machine_iff_monotone_mixed`: A clocked local machine `M` accepts input `inp` in `T` steps iff the explicitly constructed pure monotone `AllMixed` report list is satisfiable (strictly within `[propext, Quot.sound]`, zero `Classical.choice`).

---

## 2. Exact Classification of Boundary Relations (`DER-44978`)

The punctured Fano patch forces ternary equality `a = b = c` solely from difference reports. A natural question arises: **what is the exact clone of $k$-ary boundary relations that finite monotone witnessed-difference patches can force?**

In `lean4/Computation/DifferencePatchAlgebra.lean`, we define `BoundaryRealized R` to mean there exists a finite number of interior vertices `m` and a finite monotone 3-uniform report list `rs` on `k + m` ports whose projection onto the `k` boundary ports equals `R : (Fin k → Bool) → Prop`.

### 2.1 Necessity and Sufficiency (`boundary_relation_classification`)

- **Necessity (`boundaryRealized_poleFlip_invariant`):** Because `Mixed (!a) (!b) (!c) ↔ Mixed a b c` (`mixed_flip`), flipping every vertex preserves `AllMixed` (`allMixed_flip`). Hence every boundary-realizable relation is invariant under global pole flip $b \mapsto \neg b$.
- **Sufficiency (`poleFlip_invariant_boundaryRealized`):** Conversely, every decidable pole-flip-invariant $k$-ary relation `R` is realizable. For each antipodal forbidden pair $\{b, \neg b\}$ with `R b = false`, construct a signed NAE clause forbidding exactly $b$ and $\neg b$ (by taking the literal vector agreeing with $b$), split any width $> 3$ clause into width-3 signed NAE clauses via Tseitin auxiliary variables (`splitNae_spec`, `chainSplits_spec`), and compile all signed literals to pure monotone `AllMixed` using `negGadget` from Slice 1.

Combining both directions gives the exact characterization:
$$\text{For every } k \in \mathbb{N} \text{ and decidable } R : (\mathrm{Fin}\ k \to \mathrm{Bool}) \to \mathrm{Bool},\quad \mathrm{BoundaryRealized}(R) \iff \forall b,\; R(\neg b) = R(b).$$

### 2.2 Multiplicity Contrasts and Ternary Census

Realizability of a relation does not fix its interior multiplicity or linearity:

- **Non-linear 5-vertex `EQ_2` (`eq2NonLinear_boundary_iff`, `eq2NonLinear_count`, 0 axioms):** Six non-linear triples on 5 vertices (`K_5`-style overlap around 3 interior vertices) force binary equality `a = b` with interior multiplicity **4** on `(0,0)` and `(1,1)` (and `0` on `(0,1),(1,0)`).
- **2-edge tree on 4 boundary ports (`twoEdgeTree_boundary_iff`, `twoEdgeTree_count_histogram`, 0 axioms):** Two triples `(a, b, x)` and `(c, d, x)` sharing one interior vertex `x` forbid exactly `(0,0,1,1)` and `(1,1,0,0)`—producing a **non-uniform** multiplicity profile across the 16 boundary tuples: `2` tuples with count `0`, `10` tuples with count `1`, and `4` tuples with count `2`.
- **Complete ternary census (`erasure_census.py`):** All 16 ternary pole-flip-invariant relations are explicitly realized and checked in `evidence/erasure_census.json` (with 8 realized linearly at multiplicities `1`, `5`, `25`, and 8 non-linearly at `5`, `25`, `125` before linearizing duplicated boundary pairs).

---

## 3. Obstructions to Local Replacement and the Parsimonious `AG(2,3)` Patch (`DER-44979`)

The motivating algorithmic question asks whether a uniform polynomial-time procedure can discover and compose local replacements (such as punctured-Fano contractions) to decide arbitrary witnessed-difference diagrams. In `lean4/Computation/LocalReplacementObstructions.lean`, we formalize three structural obstructions and one unexpected exact gadget.

### 3.1 Fano-Free Unsatisfiable Linear Hypergraphs: `AG(2,3)` ($\mathrm{STS}(9)$)

A rewrite engine driven by punctured-Fano contractions (`6` triples on `7` vertices) fails to fire on unsatisfiable diagrams that contain no 7-vertex, 6-triple subpatch:

- **Non-linear $K_5^{(3)}$ (`k5_unsat`):** All $\binom{5}{3} = 10$ triples on 5 vertices are unsatisfiable with only 5 vertices (hence trivially Fano-free).
- **Linear affine plane `AG(2,3)` (`ag23_uniform_and_linear`, `ag23_no_7v_6e_subpatch`, `ag23_unsat`):** The 12 lines of the finite affine plane of order 3 on 9 points form a strictly linear 3-uniform Steiner triple system ($\mathrm{STS}(9)$). It has **zero** satisfying 2-colourings (`ag23_unsat`), yet an exhaustive check over all $\binom{9}{7} = 36$ seven-vertex subsets confirms that **every 7-vertex subset of `AG(2,3)` spans at most 5 lines** (`ag23_no_7v_6e_subpatch`). In fact, deleting any single line still leaves an unsatisfiable 11-line linear hypergraph (`ag23_eleven_impossible`, 0 axioms; all 12 single-deletions checked UNSAT in `erasure_census.json`).

### 3.2 Discovery: Exact Parsimonious (`×1`) Linear Forced-Equality Patch from Double-Punctured `AG(2,3)`

Deleting **two intersecting lines** from `AG(2,3)`—for instance `(0,1,2)` and `(0,3,6)`, sharing point `0`—leaves **10 strictly linear, Fano-free triples** (`ag23TenPatch`) on 9 points with boundary `(0, 1, 2)` and interior `{3, 4, 5, 6, 7, 8}`:

- `ten_forces_agreement` & `ten_realizes_agreement` & `ten_boundary_iff` (all 0 axioms): `ag23TenPatch` holds iff `a = b = c` on boundary `(0, 1, 2)`.
- `ten_interior_unique` & `ten_extension_count` (all 0 axioms): For each `a ∈ Bool`, there is a **unique** interior assignment—namely `(a, !a, !a, a, !a, !a)` on `(3, 4, 5, 6, 7, 8)`—giving interior multiplicity **1** on `000` and `111` and **0** on the other six boundary tuples.
- `countModels_ten_parsimonious` (`[propext, Quot.sound]`): Replacing `ag23TenPatch` in any ambient hypergraph `ctx` by merging `(a, b, c)` is **parsimonious**—it preserves exact model counts with multiplier **1**:
  $$\mathrm{countModels}(n + 6, \text{ag23TenPatch} \cup \text{ctx}) = \mathrm{countModels}(n, \text{mergePort}(\text{ctx})).$$

By symmetry of `AG(2,3)`, all **54** intersecting line pairs produce parsimonious `×1` forced-equality patches, whereas the **12** parallel line pairs each yield `6` extensions on `(0,0,0)` and `(1,1,1)` (`erasure_census.json`).

### 3.3 The Hyperforest 3-Boundary Transparency Theorem

Any finite library of bounded-size cyclic patches (such as punctured Fano or double-punctured `AG(2,3)`) cannot match inside a diagram whose girth exceeds the library's maximum cycle length, leaving only **acyclic** (hyperforest) local neighbourhoods. We formalize finite 3-uniform hyperforests inductively (`Hyperforest`): starting from an empty edge set, each new 3-edge shares **at most one** vertex with the existing forest and introduces at least two fresh vertices.

- **`hyperforest_three_boundary_transparent` (`[propext, Quot.sound]`):** For *every* finite 3-uniform hyperforest `H` and *every* three distinct ports `a, b, c` (with `¬ isEdge H a b c`), **every** boundary assignment `f : Nat → Bool` on `{a, b, c}` extends to a full satisfying `AllMixed` assignment of `H`.
- **Corollaries:**
  - `hyperforest_sat`: Every finite 3-uniform hyperforest is satisfiable.
  - `hyperforest_forces_no_binary_relation`: No finite 3-uniform hyperforest of arbitrary size can forbid any assignment on 2 distinct boundary ports.
  - `hyperforest_forces_no_nonedge_ternary_relation`: No finite 3-uniform hyperforest of arbitrary size can forbid any assignment on 3 distinct boundary ports that do not already form a single hyperedge.

Paired with `twoEdgeTree_boundary_iff` (`DER-44978`), where a 2-edge tree already forbids `(0,0,1,1)` and `(1,1,0,0)` on 4 boundary ports, this identifies **`|B| = 4` as the exact arity threshold** for acyclic local constraint forcing. Any complete local-replacement decision procedure on high-girth 3-chromatic hypergraphs (whose existence for every girth is standard in combinatorics, Erdős–Hajnal 1966, cited as `IMPORTED`) must therefore either track boundary relations of arity $\ge 4$ (and grow boundary arity across merges) or traverse global cycles.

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

**Explicit scope boundary:** Because `OProg` programs have a static per-program query budget `queryBudget p` (independent of input length), this is an independence theorem for the abstract `PolyTimeClasses` interface (`CostModel` + pairing laws) via a bounded-query oracle algebra—**not** a full Turing-machine Baker–Gill–Solovay theorem for unbounded-loop oracle Turing machines over `StandardTapeClasses` (`DER-16233`), which remains an explicit follow-up target.

---

## 6. Reconciliation of `dag/derivations/29_computation/` and `authorization_an_incompleteness_theory`

An LF-SHA-256 audit of all 42 files in `C:\.ana\authorization_an_incompleteness_theory` against the pinned Omega Codex revision `88071094e` (`evidence/auth_incompleteness_audit.json`) found:

- **All 11 `.lean` files (79 theorems) are already present in Omega Codex:** 10/11 are LF-SHA-256 identical verbatim under `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and `dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/`; the 11th (`formal/primitive_difference_p0_bridge.lean`) differs only by the namespace rename `GrokPdNight20260814` $\to$ `ProjectionFiber`. All 79 theorems are already core-reconstructed in `DER-188` (`DiagonalHalting.lean`), `DER-189` (`AuthorizationBoundary.lean`), and `DER-190` (`AuthorizationMachines.lean`). No theorem was missing or needed re-import.
- **25/42 files** are LF-SHA-256 identical; **13/42** differ only by recovery banners, namespace rename, or directory prefix rename (`projection_obstruction/` $\to$ `002_projection_obstruction/`); **4/42** are non-theorem support logs (`authorization_incompleteness_theory_change_log.md` and three `_support/*` dialogue/update files) containing no claims beyond the archived v0.14 ledger.
- **Concrete Rust defect repaired (`code/rust/src/auth_incompleteness/`):** The workspace crate `tfqm_auth_incompleteness` (implementing `AIT-G3`, tracked by `OWE-4264`) failed because it still pointed to the pre-consolidation path `atlas/archive/papers/foundations/authorization_incompleteness/` and because `evidence/reconstructed/lean-toolchain` (`leanprover/lean4:v4.32.2\n`, SHA-256 `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`) had been dropped in commit `f12fe4721`. Updating the four Rust files to `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and restoring the exact LF `lean-toolchain` restored **32/32 offline tests passing** (`carrier_candidates`: 8/8; `replay_packet`: 24/24, including all 23 replay cases, 21 tamper rejections, and formal Lean 4.35.0 replay of the bound original Lean files). Under `validate_derivation_dag` (`validate.rs:860`), `DISCHARGED_PROOF_OBLIGATION` requires an incoming `extends_to` edge from a `DERIVED` node with verified Lean theorems, so `OWE-4264` stays open in the DAG with its Rust repair documented in `dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md`.

---

## 7. Claim Hygiene Summary and Next Tests Needed

1. **What this work supports:**
   - Core-only Lean 4.33.0 verification (98 public theorems, `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) of the 1-bit witness-erasure threshold (`DER-44977`), exact pole-flip-invariant boundary classification (`DER-44978`), Fano-free linear obstructions plus the parsimonious `×1` double-punctured `AG(2,3)` patch and hyperforest 3-boundary transparency (`DER-44979`), global pole-flip involution doubling and mod-2/mod-5 blindness (`DER-44980`), and independence of `PolyTimeClasses.PEqualsNP` from the four abstract cost-model and pairing laws via a bounded-query oracle algebra (`DER-44981`).
   - Verified 42-file LF-SHA-256 provenance audit of `C:\.ana\authorization_an_incompleteness_theory` and restored 32/32 offline test suite for `tfqm_auth_incompleteness`.
2. **What this work does not support:**
   - It does **not** resolve `OWE-51` ($\mathsf{P}$ vs $\mathsf{NP}$ for deterministic Turing machines), does **not** give a super-polynomial lower bound on general polynomial-time algorithms for Monotone NAE-3-SAT, does **not** mechanize Erdős–Hajnal high-girth 3-chromatic hypergraphs in Lean (cited as `IMPORTED`), and does **not** formalize a full unbounded-loop oracle Turing machine Baker–Gill–Solovay separation on `StandardTapeClasses`.
3. **Narrowest defensible claim:**
   - Erasing 1 witness bit per 3-occurrence difference report separates bipartite parity checking (`DER-155`/`DER-192`) from clocked nondeterministic computation (`DER-16200`/`DER-16210`); finite difference patches realize exactly the pole-flip-invariant boundary relations; bounded-arity ($\le 3$) local replacements cannot extract constraints from acyclic regions (`|B|=4` is the exact threshold) and Fano-only rewrites miss linear unsatisfiable cores like `AG(2,3)` (whose double puncture supplies a parsimonious `×1` equality patch); and `PolyTimeClasses.PEqualsNP` is independent of the four abstract `CostModel` + pairing structures.
4. **Next tests needed:**
   - Extend `Computation.StandardTapeClasses` (`DER-16233`) with an explicit oracle tape so that polynomial-time unbounded-query diagonalization (`BGS` relative to `StandardP`/`StandardNP`) is formalized inside the same core-only Lean 4.33.0 host.
   - Construct an explicit finite girth-$\ge 4$ 3-chromatic 3-uniform hypergraph witness (e.g., an explicit small linear/high-girth non-2-colourable 3-hypergraph or constructive Lovász/Erdős–Hajnal bound) in Lean or Rust to pair with `hyperforest_three_boundary_transparent` as a fully internal high-girth countermodel.
   - Investigate bounded-width treewidth / hypergraph-decomposition decision procedures on `AllMixed` with boundary arity $k \ge 4$ (exact parameterized complexity and treewidth/branchwidth lower-bound witnesses for local replacement rules).
