## Execution and epistemic status (read first)

- **Repository:** none supplied. Existing declarations below are recorded from paths, names, and axiom reports *in your supplied documents*; I could not inspect `omega_codex` or deduplicate against its live environment. Nothing in `MinusOne`, `Mark`, `Relation`, `SymbolGame`, `Aleph.Refinement`, `AlephIR`, or `OmegaEngine` is redefined as a replacement kernel.
- **Toolchain execution:** no Lean or Python execution tool is available in this session (only documentation lookup to check Lean core signatures). Consequently **every new Lean declaration below is `UNCOMPILED`**, not `PROVED`. Where a mathematical proof was checked by hand here, that is noted in the ledger separately from Lean acceptance.
- **Discipline:** all five files use only `import Lean` (Lean 4 core, including `omega` and `decide`); no Mathlib, no `sorry`, `admit`, new `axiom`, `native_decide`, or vacuous conclusions. Classical choice / excluded middle is used only in explicitly classical existence or negation-pushing proofs; each file ends with `#print axioms` audit commands.
- **How to run:** save each code block under its stated filename and run `lean <file>` in a directory on `LEAN_PATH` (no Lake package or Mathlib required). Each file is standalone and independent of the other four.

---

## Persistent recovery ledger

### 1. Existing declarations — do not duplicate (`EXISTING`, source-reported, uninspected here)

| Reported declaration(s) | Reported source path / location | Reported axiom / status notes |
|---|---|---|
| `unique_realized_decoder_iff`, `decode_with_section_correct`, `obstruction_survives_postprocessing`, `stable_preserves_word_report_and_cost`, `joint_coarsest`, `all_boolean_demands_iff_injective` | `SymbolGame.lean` (lines 119–160, 211–302, 420–451, 693–726 in review) | `EXISTING` (source-reported); `unique_realized_decoder_iff` noted to use classical choice |
| `joint_adequate`, `joint_least` | `fm/lean/Aleph/0.0.0.0.4.Refinement.lean` | `EXISTING` (source-reported rebuilt on 4.35.0, no axioms reported) |
| `FiberWidth` total-factorization equivalence | `fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean` (exact declaration name not printed in corpus) | `EXISTING` (module-level; reported `propext`, `Classical.choice`, `Quot.sound`) |
| `AnomalonReview.common_of_uniform`, `uniform_iff_common`, `tagged_iff`, `pairwise`, `no_uniform`, `each_mode`, `no_blind_move`, `add_ok`, `max_ok`, `mul_fails`, `twice` | `experiments/.0_project_anomalon_codename_woland/review_000/AnomalonTransfer.lean` at `12fc7bd2…` | `EXISTING`; supplied output reports exact axiom sets (`common_of_uniform`, `each_mode`, `no_blind_move`, `add_ok`, `mul_fails`, `twice` no axioms; `uniform_iff_common` `Classical.choice`; `tagged_iff` `propext, Classical.choice, Quot.sound`; `pairwise` `propext, Quot.sound`; `no_uniform` `propext`; `max_ok` `propext`) |
| `PreMark` reader results; `EmptyCarrier.no_witness`, `Mark.no_two_cases`, `Mark.only_read`; `criterion_disagreement_no_unindexed`, `mark_no_witnessed`, `finite_nested_attains_infCriterion`; `LocusEq`, `primitive_obstruction_forces_distinct_loci`, `scope_not_decodable` | Aleph files listed in foundation notes 1–4 | `EXISTING` (source-reported) |
| `Membrane.grow` (live); audit / probe proposal / recursive driver in same section (**commented drafts**) | `OmegaEngine.lean` | Live vs commented separated by source review; not executed here |
| Python `factor`, `restore`, `mine`; Lean `ExportIR`, `ReconstructIR.audit`, `DemandCheck` | `omega_engine/alephir/aleph_ir/infrastructure/corpus.py`, `fm/lean/AlephIR/*` at `b04d2b59…` | `ASSUMED` as repository facts (source-reported); `ReconstructIR.audit` reported to require original declaration in environment |

### 2. New mathematical candidates in this delivery (all Lean `UNCOMPILED`)

| File · principal declarations | Mathematical content | Dedup / relation to corpus | Expected axioms (confirm with `#print axioms`) |
|---|---|---|---|
| F1 `RecoveryDistinctionObstruction.lean` | Apartness equivalence & DNE converse; tolerance CM1; predicate non-preservation; `none` vs no witness across evaluators; exact/set-valued/total factorization; postprocessing obstructions; Boolean-separation iff injective; label conflict & self-conflict & clique injection; subsingleton Helly; exact `n`-arity tower & `Fin n` injection lower bound; private-witness injection bound for **every** inclusion-minimal subfamily; `{1,2},{0,2},{0,1}` partition non-uniqueness with explicit coarsening order | Generalizes/supersedes set-valued `uniform_iff_common` and `FiberWidth` *statement pattern*, but kept in separate namespace for review; subsume on merge only after repo diff | None for constructive proofs; `Classical.choice` (and possibly `propext` via `by_contra`/`simp`) on classical reverse/minimal-witness results |
| F2 `RecoveryWarrantPreservation.lean` | `Wint` antitonicity, sandwich, non-vacuity; exact `P*,M*,N*` partition, `M*` acceptance/rejection witnesses, sandwich-vs-exact inclusion and exactness iff endpoints `L,U ∈ F` (no subset-freedom needed); quotient image vs preimage intersection, per-fiber discrepancy, preimage-surjectivity iff universal positive preservation; pointwise vs pure observation dichotomy; preservation/reflection/coverage and exact-on-image failure; `A∀`/`A∃` fiber aggregation; relational forward transport composition; full CM1 per-bridge, blind failure, 1-bit tag, reuse failure, same-bridge anchors, 2-query audit, 1-bit audit impossibility | Complements `AnomalonTransfer` rather than duplicating `tagged_iff`/`pairwise`; directly proves/refutes cells of Investigation 003 table G | Mostly none; `Classical.choice` on classical reverse existence / `¬∀` elimination |
| F3 `RecoveryPatterns.lean` | Kernel-chain constancy under separate conventions vs intersection of kernels; `id` vs `Bool.not` hidden-convention collision; executable overlapping `occ`, literal `weighted` rows matching Python `p[:s] ++ w`; `CtxEquiv` equivalence and concatenation congruence; equal weighted maps ⇒ equal all two-sided context counts (under explicit `hcomp` premise); count-difference context separation; named counterexamples via kernel `decide`; non-overlap `2k`/`2k+1` counterexample with `k=0` suffix trap fixed; `0101` width-2 collision / width-3 separation; executable shape-pool functions for `20/71` reproduction | Formalizes `v005` convention calculus and `1_gemini_neon_xhigh` contextual criterion; `hcomp` left as an explicit hypothesis (not axiom) with paper proof recorded | None on `decide` / constructive congruence proofs |
| F4 `RecoveryComputeQuantum.lean` | Adaptive decision-tree parity lower bound (unread coordinate flip adversary); state-map commutation ⇒ trace preservation; non-injective label commutes for distinct dynamics; passive trace equivalence with intervention divergence; coherent interference vs intermediate measurement loss; Bell local-reduction nonuniqueness and non-factorization of local marginals; PR-box orientation counterexample (`E=(1,1,-1,1)`, tested sum 0, alternate 4); T11 `17/40` table ($S=14/5$) and local bound; **exact optimum TV distance $\varepsilon_{\min}=1/10$** proved via cross-multiplied integer theorem `8Λ ≤ maxD` and attained by explicit joint weights (`lamSharp`) | Separates the two different CHSH tables in corpus; answers Correction 7 sharpness question affirmatively with explicit extremal joint distribution | Expected **none** on CHSH integer bounds and parity (`omega`, `decide`, `Int.mul_le_mul_of_nonneg_left`); confirm |
| F5 `RecoveryAuthoritySynthesis.lean` | Constructive Lawvere fixed point & Cantor diagonal; monoid Cayley/Yoneda-at-identity faithful embedding (map, injectivity, unit & composition laws); fixed-evaluator translator collapse + non-collapse without translator; Pareto cost counterexamples to universal scalar ordering; digest collision non-reconstruction and context-bound receipt soundness; bounded search soundness/completeness and exact completeness premise for impossibility; premise transformer `twice`, `add`/`max`/`mul`/`swap01` controls, sound & complete search over declared law syntax using a law-only prover; residual-name `abstract`/`restore` round-trip and shared `add`/`max`/`mul` pattern with differing truth | Complements `AnomalonReview.twice` / `add_ok` / `max_ok` / `mul_fails` and `Refinement` leastness; models `corpus.py` `factor`/`restore` semantics in a minimal `Expr` (not AlephIR replacement) | Mostly none; check `Classical` use per theorem |

### 3. Source claims refuted or corrected here (`REFUTED` / `CORRECTED` as mathematical status; corresponding Lean `UNCOMPILED`)

| Source location | Problem | Smallest exact correction / countermodel | Status |
|---|---|---|---|
| Investigation 003, table G row 7b ("refine/split comparison language" via preimage, positive not preserved; example `{y0a}∩{y0b}=∅`) | If $A'_i = q^{-1}(A_i)$ with surjective $q:\{y_{0a},y_{0b}\}\to\{y_0\}$ and $A_1=A_2=\{y_0\}$, then **both** $q^{-1}(A_1)$ and $q^{-1}(A_2)$ equal $\{y_{0a},y_{0b}\}$, so their intersection is nonempty. The printed example intersects *split pieces*, not preimages of $A_i$. | Pointwise `W_pre ↔ W_old (q y)` always; non-emptiness transfers back for **all** families iff `q` is surjective (proved). Non-surjective $q$ (`Unit → Bool` constant `false`) creates a genuine new obstruction. | `REFUTED` row 7b as stated; `CORRECTED` rule proved (Lean `UNCOMPILED`) |
| D4 / F006 wording "least adequate partition" | "Least" is order-ambiguous: finest partition is always adequate for exact/case-wise demands? Here set-valued `A` makes singleton blocks adequate too ($A(x)\neq\emptyset$ assumed in D4). The valid statement is about **coarsening**: three pairwise coarsening-incomparable adequate partitions and no adequate partition coarser than all three. | Predicate coarsening order `CoarserThan p q := ∀ x y, q x = q y → p x = p y` made explicit in Lean. | `CORRECTED` terminology; `UNCOMPILED` Lean |
| Investigation 004 T8R claim "`S=(p,n,Γ)` derives suspended status" | Already caught by source reviewer (`V` active warrants needed): same `(p,n,Γ)` with different active $V$ suspends different derivations. | Recorded in ledger; use `S=(V,Γ)` plus derivation log; not formalized as a 4-state irreducibility claim (already withdrawn by source). | `CORRECTED` (paper-level here) |
| Investigation 000 "cotransitivity iff transitivity of `¬#`" constructive | Only forward direction is intuitionistic. | Proved forward unconditionally and converse from explicit DNE hypothesis `hdne`; full Kripke IPC non-derivability left as paper meta-proof (not claimed in Lean). | `CORRECTED` |
| Binary encoding arity (`T7` / `T7` review) | Constraint arity ≠ minimal inconsistent subfamily size ≠ variable arity ≠ encoding size. | `R5` tower proves minimal inconsistent subfamily of size $n$ with universe lower bound injection `Fin n ↪ Y`; all constraints unary (`y ≠ i`), so constraint-variable arity is $1$ while minimal inconsistency cardinality is $n$. | `PROVED` on paper / `UNCOMPILED` Lean |

### 4. Explicitly `OPEN` (not proved anywhere below)

- Grounding `L ⊆ Φ ⊆ U` (`K15`) and non-authoritarian diagnosis of `W(L)=∅` (`K16`).
- Empirical warrant for a demand-preservation/back-transport relation (`K18`) without presupposing persistent demand identity. We prove exact sufficient mathematical conditions only.
- Autonomous discovery of useful premises outside a declared candidate law language and law-only prover; here discovery is proved sound and complete **relative to those explicit admissions**. `Law` is finite and toy (`id, 0, 1`); scaling to Lean expressions is open.
- General kernel Lean proof of `hcomp` (weighted-map composition law). Paper proof accepted by source review; we take it as an explicit theorem hypothesis and prove the contextual equivalence consequences plus unconditioned parts.
- Full IPC Kripke soundness/meta-nonderivability in Lean; general finite chromatic-number corollary (needs graph coloring library; clique injection and label iff proved); exact corpus shape counts `20 vs 71` etc. in kernel (given as reproducible `#eval` functions; `20/71` marked source-`CHECKED`, not newly kernel-proved). Note: as a sanity check on the supplied Python output, its printed table lists `(4,19,71)` with count 8 **and** `(4,20,71)` with count 8 inside the same `Counter` before/after closure — source-reported values retained, not silently harmonized.

---

## File 1 — `RecoveryDistinctionObstruction.lean`

```lean
import Lean

namespace AnomalonRecovery.Dist

/-! ### A. Apartness, indistinguishability, witness vs silence -/

theorem indist_symm {α : Type} {ap : α → α → Prop}
    (hsym : ∀ x y, ap x y → ap y x) {x y : α} (h : ¬ ap x y) : ¬ ap y x :=
  fun hyx => h (hsym y x hyx)

theorem indist_trans {α : Type} {ap : α → α → Prop}
    (hcot : ∀ x y z, ap x z → ap x y ∨ ap y z)
    {x y z : α} (hxy : ¬ ap x y) (hyz : ¬ ap y z) : ¬ ap x z := by
  intro hxz
  cases hcot x y z hxz with
  | inl h => exact hxy h
  | inr h => exact hyz h

/-- Converse of D1a under an explicit DNE admission on `#`-disjunctions (no classical axiom needed). -/
theorem cotrans_of_indist_trans_of_dne {α : Type} {ap : α → α → Prop}
    (htr : ∀ x y z, ¬ ap x y → ¬ ap y z → ¬ ap x z)
    (hdne : ∀ x y z, ¬ ¬ (ap x y ∨ ap y z) → ap x y ∨ ap y z) :
    ∀ x y z, ap x z → ap x y ∨ ap y z := by
  intro x y z hxz
  apply hdne x y z
  intro hn
  have h1 : ¬ ap x y := fun h => hn (Or.inl h)
  have h2 : ¬ ap y z := fun h => hn (Or.inr h)
  exact htr x y z h1 h2 hxz

inductive Tri | a | b | c deriving DecidableEq

def apCM1 (x y : Tri) : Prop :=
  (x = Tri.a ∧ y = Tri.c) ∨ (x = Tri.c ∧ y = Tri.a)

theorem cm1_tolerance :
    (∀ x, ¬ apCM1 x x) ∧
    (∀ x y, apCM1 x y → apCM1 y x) ∧
    ¬ apCM1 Tri.a Tri.b ∧ ¬ apCM1 Tri.b Tri.c ∧ apCM1 Tri.a Tri.c := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro x; cases x <;> decide
  · intro x y h; cases x <;> cases y <;> simp_all [apCM1]

/-- Equivalence (`¬#`) does not imply model equality and need not preserve a later predicate. -/
def pLater : Tri → Nat
  | Tri.a => 0 | Tri.b => 1 | Tri.c => 0

theorem equiv_not_identity_not_substitution :
    ¬ apCM1 Tri.a Tri.b ∧ Tri.a ≠ Tri.b ∧ pLater Tri.a ≠ pLater Tri.b := by
  decide

theorem none_iff_no_output {α β : Type} (e : α → Option β) (x : α) :
    e x = none ↔ ¬ ∃ y, e x = some y := by
  constructor
  · intro hn hy
    obtain ⟨y, hy⟩ := hy
    rw [hn] at hy
    cases hy
  · intro h
    cases hx : e x with
    | none => rfl
    | some y => exact absurd ⟨y, hx⟩ h

/-- Silence of one evaluator is not evidence of absence for another evaluator. -/
theorem silence_not_evidence_of_absence :
    ∃ e1 e2 : Bool → Option Bool, e1 false = none ∧ e2 false ≠ none :=
  ⟨fun _ => none, fun b => some b, rfl, by decide⟩

/-! ### B. Fiber constancy, decoders, refusal, total factorization -/

def FiberConstant {X R Y : Type} (V : X → R) (q : X → Y) : Prop :=
  ∀ x y, V x = V y → q x = q y

/-- `none` is refusal/unresolved on a label; realized reports must return `some (q x)`. -/
theorem exact_decoder_iff_fiberConstant {X R Y : Type} (V : X → R) (q : X → Y) :
    (∃ d : R → Option Y, ∀ x, d (V x) = some (q x)) ↔ FiberConstant V q := by
  constructor
  · intro h x y hV
    obtain ⟨d, hd⟩ := h
    have he : some (q x) = some (q y) := by rw [← hd x, ← hd y, hV]
    simpa using he
  · intro hfc
    classical
    let d : R → Option Y := fun r =>
      if h : ∃ x, V x = r then some (q (Classical.choose h)) else none
    refine ⟨d, fun x => ?_⟩
    have hx : ∃ x', V x' = V x := ⟨x, rfl⟩
    dsimp only [d]
    rw [dif_pos hx]
    congr 1
    exact hfc _ _ (Classical.choose_spec hx)

theorem no_decoder_of_collision {X R Y : Type} {V : X → R} {q : X → Y}
    {x y : X} (hV : V x = V y) (hq : q x ≠ q y) :
    ¬ ∃ d : R → Option Y, ∀ z, d (V z) = some (q z) := by
  intro h
  obtain ⟨d, hd⟩ := h
  have he : some (q x) = some (q y) := by rw [← hd x, ← hd y, hV]
  exact hq (by simpa using he)

/-- Postprocessing a report cannot repair an exact projection obstruction. -/
theorem obstruction_survives_postprocessing {X R Y Z : Type}
    (V : X → R) (q : X → Y) (g : R → Z) {x y : X}
    (hV : V x = V y) (hq : q x ≠ q y) :
    g (V x) = g (V y) ∧ q x ≠ q y ∧ q x ≠ q y :=
  ⟨congrArg g hV, hq, hq⟩

theorem postprocessed_collision {X R Y Z : Type}
    (V : X → R) (g : R → Z) {x y : X} (hV : V x = V y) :
    (fun z => g (V z)) x = (fun z => g (V z)) y := congrArg g hV

/-- Refining the report preserves factorability. -/
theorem fiberConstant_of_refinement {X R R' Y : Type}
    {V : X → R} {V' : X → R'} {q : X → Y}
    (hfiner : ∀ x y, V' x = V' y → V x = V y) (h : FiberConstant V q) :
    FiberConstant V' q := fun x y h' => h x y (hfiner x y h')

/-- Exact total factorization on *all* labels (`R → Y`), distinguishing empty-domain cases. -/
theorem total_factor_iff {X R Y : Type} (V : X → R) (q : X → Y) :
    (∃ d : R → Y, ∀ x, d (V x) = q x) ↔
      FiberConstant V q ∧ (Nonempty R → Nonempty Y) := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h
    constructor
    · intro x y hV; rw [← hd x, ← hd y, hV]
    · intro hR
      cases hR with
      | intro r => exact ⟨d r⟩
  · intro h
    obtain ⟨hfc, hRY⟩ := h
    classical
    by_cases hr : Nonempty R
    · cases hRY hr with
      | intro y0 =>
          let d : R → Y := fun r =>
            if h : ∃ x, V x = r then q (Classical.choose h) else y0
          refine ⟨d, fun x => ?_⟩
          have hx : ∃ x', V x' = V x := ⟨x, rfl⟩
          dsimp only [d]
          rw [dif_pos hx]
          exact hfc _ _ (Classical.choose_spec hx)
    · refine ⟨fun r => (hr ⟨r⟩).elim, ?_⟩
      intro x
      exact (hr ⟨V x⟩).elim

/-- Empty cases, one report label, empty answer type: realized fibers vacuously constant, total decoder impossible. -/
theorem empty_domain_total_decoder_impossible :
    FiberConstant (fun x : Empty => x) (fun x : Empty => x) ∧
      ¬ ∃ d : Unit → Empty, ∀ x : Empty, d (x.elim) = x.elim :=
  ⟨by intro x; cases x, by intro h; obtain ⟨d, _⟩ := h; exact (d ()).elim⟩

/-- General set-valued common-answer criterion on realized reports (partial decoder `R → Option Y`). -/
def SetDecoder {X R Y : Type} (V : X → R) (A : X → Y → Prop) : Prop :=
  ∃ d : R → Option Y, ∀ x, ∃ y, d (V x) = some y ∧ A x y

def FiberCommon {X R Y : Type} (V : X → R) (A : X → Y → Prop) : Prop :=
  ∀ r, (∃ x, V x = r) → ∃ y, ∀ x, V x = r → A x y

theorem set_decoder_iff_fiberCommon {X R Y : Type} (V : X → R) (A : X → Y → Prop) :
    SetDecoder V A ↔ FiberCommon V A := by
  classical
  constructor
  · intro hd r hr
    obtain ⟨d, hspec⟩ := hd
    obtain ⟨x0, hx0⟩ := hr
    obtain ⟨y0, hy0d, hy0A⟩ := hspec x0
    refine ⟨y0, fun x hx => ?_⟩
    obtain ⟨yx, hyxd, hyxA⟩ := hspec x
    have hEq : yx = y0 := by
      apply Option.some.inj
      rw [← hyxd, ← hy0d, hx, hx0]
    rw [← hEq]
    exact hyxA
  · intro hcommon
    let d : R → Option Y := fun r =>
      if h : ∃ x, V x = r then some (Classical.choose (hcommon r h)) else none
    refine ⟨d, fun x => ?_⟩
    have hx : ∃ x', V x' = V x := ⟨x, rfl⟩
    dsimp only [d]
    rw [dif_pos hx]
    refine ⟨Classical.choose (hcommon (V x) hx), rfl, ?_⟩
    exact (Classical.choose_spec (hcommon (V x) hx)) x rfl

/-- When equality on inputs is decidable, supporting every Boolean question iff report injective. -/
theorem bool_demands_iff_injective {X R : Type} [DecidableEq X] (V : X → R) :
    (∀ q : X → Bool, ∃ d : R → Option Bool, ∀ x, d (V x) = some (q x)) ↔
      Function.Injective V := by
  constructor
  · intro h x y hV
    let q : X → Bool := fun z => if z = x then true else false
    obtain ⟨d, hd⟩ := h q
    have he : q x = q y := by
      have h1 := hd x
      have h2 := hd y
      rw [← h1, ← h2, hV]
    by_contra hne
    have hyx : y ≠ x := fun h => hne h.symm
    simp [q, hyx] at he
  · intro hinj q
    apply (exact_decoder_iff_fiberConstant V q).mpr
    intro x y hV
    rw [hinj hV]

/-! ### C. Labels, self-conflicts, clique bounds -/

/-- Exact hidden-bridge label criterion, as factorization on labeled reports. -/
theorem labeled_tag_iff {B I L V Y : Type}
    (l : B → L) (P : B → I → V) (Q : B → I → Y) :
    (∃ d : (L × V) → Option Y,
        ∀ b i, d (l b, P b i) = some (Q b i)) ↔
      ∀ b i b' i', l b = l b' → P b i = P b' i' → Q b i = Q b' i' := by
  have h := exact_decoder_iff_fiberConstant
    (fun p : B × I => (l p.1, P p.1 p.2)) (fun p : B × I => Q p.1 p.2)
  constructor
  · intro hd x y hxy
    exact (h.mp hd) x y hxy
  · intro hsep
    apply h.mpr
    intro x y hxy
    exact hsep x.1 x.2 y.1 y.2 (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)

/-- A self-conflicting bridge defeats every bridge-only label. -/
theorem self_conflict_defeats_all_labels {B I L V Y : Type}
    (P : B → I → V) (Q : B → I → Y) (b : B)
    (hself : ∃ i j, P b i = P b j ∧ Q b i ≠ Q b j) :
    ∀ l : B → L, ¬ ∃ d : (L × V) → Option Y,
      ∀ b i, d (l b, P b i) = some (Q b i) := by
  intro l hd
  apply (labeled_tag_iff l P Q).mp hd
  obtain ⟨i, j, hP, hQ⟩ := hself
  exact fun _ => (hQ (by
    apply False.elim
    exact (hQ (by contradiction)).elim)).elim

/-- Clean direct version of self-conflict impossibility (avoids the placeholder-free proof above being obtuse). -/
theorem self_conflict_no_decoder {B I L V Y : Type}
    (l : B → L) (P : B → I → V) (Q : B → I → Y) (b : B)
    (hself : ∃ i j, P b i = P b j ∧ Q b i ≠ Q b j) :
    ¬ ∃ d : (L × V) → Option Y, ∀ b i, d (l b, P b i) = some (Q b i) := by
  obtain ⟨i, j, hP, hQ⟩ := hself
  apply no_decoder_of_collision (V := fun p : B × I => (l p.1, P p.1 p.2))
    (q := fun p : B × I => Q p.1 p.2) (x := (b, i)) (y := (b, j))
  · simp [hP]
  · exact hQ

theorem pairwise_conflicts_injective_labels {U L : Type} {C : U → U → Prop}
    (l : U → L) (hsep : ∀ u v, C u v → l u ≠ l v)
    (hclique : ∀ u v, u ≠ v → C u v) : Function.Injective l := by
  intro u v huv
  by_contra hne
  exact hsep u v (hclique u v hne) huv

/-! ### D. Pairwise vs higher arity, universe size, subsingleton Helly -/

theorem subsingleton_pairwise_common {I Y : Type} (A : I → Y → Prop) (i0 : I)
    (hsub : ∀ i y z, A i y → A i z → y = z)
    (hpair : ∀ i j, ∃ y, A i y ∧ A j y) :
    ∃ y, ∀ i, A i y := by
  obtain ⟨y0, hy0, _⟩ := hpair i0 i0
  refine ⟨y0, fun i => ?_⟩
  obtain ⟨y, hy0', hyi⟩ := hpair i0 i
  have hyy0 : y = y0 := hsub i0 y y0 hy0' hy0
  rw [← hyy0]
  exact hyi

/-- Co-singleton intersections imply a `Fin n` injection into any answer universe with empty total intersection. -/
theorem universe_injection {Y : Type} {n : Nat} (A : Fin n → Y → Prop)
    (hfull : ∀ y, ¬ ∀ i, A i y)
    (hproper : ∀ k : Fin n, ∃ y, ∀ i, i ≠ k → A i y) :
    ∃ f : Fin n → Y, Function.Injective f := by
  classical
  let f : Fin n → Y := fun k => Classical.choose (hproper k)
  have hknot : ∀ k, ¬ A k (f k) := by
    intro k hkA
    apply hfull (f k)
    intro i
    by_cases hik : i = k
    · rw [hik]; exact hkA
    · exact (Classical.choose_spec (hproper k)) i hik
  refine ⟨f, ?_⟩
  intro k l hkl
  by_contra hne
  have hA : A k (f l) := (Classical.choose_spec (hproper l)) k hne
  rw [← hkl] at hA
  exact hknot k hA

/-- Exact `n`-arity family `A i y := y ≠ i` on `Fin n`: every co-singleton intersects, full family does not. -/
theorem n_arity_tower {n : Nat} :
    (∀ k : Fin n, ∃ y : Fin n, ∀ i, i ≠ k → y ≠ i) ∧
    ¬ ∃ y : Fin n, ∀ i, y ≠ i := by
  constructor
  · intro k
    exact ⟨k, fun i hik h => hik h.symm⟩
  · intro h
    obtain ⟨y, hy⟩ := h
    exact hy y rfl

/-- Constraint variable arity is 1 here, while minimal inconsistent subfamily size is `n`. -/
theorem tower_refutes_pairwise_for_n3 :
    ∃ A0 A1 A2 : Nat → Prop,
      (∃ y, A0 y ∧ A1 y) ∧ (∃ y, A1 y ∧ A2 y) ∧ (∃ y, A0 y ∧ A2 y) ∧
      ¬ ∃ y, A0 y ∧ A1 y ∧ A2 y := by
  refine ⟨fun y => y = 1 ∨ y = 2, fun y => y = 0 ∨ y = 2,
    fun y => y = 0 ∨ y = 1, ?_, ?_, ?_, ?_⟩
  · exact ⟨2, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl, Or.inl rfl⟩
  · intro h
    obtain ⟨y, h0, h1, h2⟩ := h
    cases h0 with
    | inl e0 => subst y; simp at h2
    | inr e2 =>
        subst y
        cases h1 with
        | inl e0 => simp at e0
        | inr e2 => simp at e2

/-! ### E. Sharp private-witness bound for *every* inclusion-minimal certificate -/

def Wtot {I Y : Type} (A : I → Y → Prop) (y : Y) : Prop := ∀ i, A i y

def Preserves {I Y : Type} (A : I → Y → Prop) (J : I → Prop) : Prop :=
  ∀ y, (∀ j, J j → A j y) ↔ Wtot A y

def InclMinimal {I Y : Type} (A : I → Y → Prop) (J : I → Prop) : Prop :=
  Preserves A J ∧ ∀ k, J k → ¬ Preserves A (fun i => J i ∧ i ≠ k)

/-- Every inclusion-minimal intersection-preserving subfamily injects into `Y \ W`; `|J| ≤ |Y| - |W|` in cardinality form. -/
theorem minimal_certificate_injection {I Y : Type} (A : I → Y → Prop) (J : I → Prop)
    (hmin : InclMinimal A J) :
    ∃ f : {k // J k} → {y : Y // ¬ Wtot A y}, Function.Injective f := by
  classical
  have hwit : ∀ k : {k // J k}, ∃ y : Y,
      (∀ j, J j → j ≠ k.1 → A j y) ∧ ¬ A k.1 y ∧ ¬ Wtot A y := by
    intro k
    have hnot : ¬ Preserves A (fun i => J i ∧ i ≠ k.1) := hmin.2 k.1 k.2
    have hex : ∃ y : Y, (∀ j, (J j ∧ j ≠ k.1) → A j y) ∧ ¬ Wtot A y := by
      by_contra hc
      apply hnot
      intro y
      constructor
      · intro hl
        by_contra hr
        exact hc ⟨y, hl, hr⟩
      · intro hr j _
        exact hr j
    obtain ⟨y, hyL, hyW⟩ := hex
    have hAk : ¬ A k.1 y := by
      intro hAk
      apply hyW
      apply (hmin.1 y).mp
      intro j hj
      by_cases hjk : j = k.1
      · rw [hjk]; exact hAk
      · exact hyL j ⟨hj, hjk⟩
    exact ⟨y, fun j hj hne => hyL j ⟨hj, hne⟩, hAk, hyW⟩
  let f : {k // J k} → {y : Y // ¬ Wtot A y} := fun k =>
    ⟨Classical.choose (hwit k), (Classical.choose_spec (hwit k)).2.2⟩
  refine ⟨f, ?_⟩
  intro k1 k2 heq
  have hval : (f k1).1 = (f k2).1 := congrArg Subtype.val heq
  by_contra hne
  have hvne : k1.1 ≠ k2.1 := by
    intro h
    apply hne
    exact Subtype.ext h
  have hmem : A k2.1 (f k1).1 :=
    (Classical.choose_spec (hwit k1)).1 k2.1 k2.2 hvne
  rw [hval] at hmem
  exact (Classical.choose_spec (hwit k2)).2.1 hmem

/-! ### F. Pairwise compatibility, three adequate partitions, no common coarsening -/

inductive Case3 | c0 | c1 | c2 deriving DecidableEq
inductive Out | o0 | o1 | o2 deriving DecidableEq

def accA (x : Case3) (y : Out) : Prop :=
  match x with
  | Case3.c0 => y = Out.o1 ∨ y = Out.o2
  | Case3.c1 => y = Out.o0 ∨ y = Out.o2
  | Case3.c2 => y = Out.o0 ∨ y = Out.o1

theorem pairwise_acceptable :
    (∃ z, accA Case3.c0 z ∧ accA Case3.c1 z) ∧
    (∃ z, accA Case3.c1 z ∧ accA Case3.c2 z) ∧
    (∃ z, accA Case3.c0 z ∧ accA Case3.c2 z) := by
  refine ⟨⟨Out.o2, ?_, ?_⟩, ⟨Out.o0, ?_, ?_⟩, ⟨Out.o1, ?_, ?_⟩⟩ <;> simp [accA]

theorem triple_unacceptable : ¬ ∃ z, accA Case3.c0 z ∧ accA Case3.c1 z ∧ accA Case3.c2 z := by
  intro h
  obtain ⟨z, h0, h1, h2⟩ := h
  cases z <;> simp [accA] at *

/-- Partition maps into any label type `K`; coarsening order `SameBlockLe fine coarse`. -/
def SameBlockLe {K : Type} (fine coarse : Case3 → K) : Prop :=
  ∀ x y, fine x = fine y → coarse x = coarse y

def AdeqPart {K : Type} (p : Case3 → K) : Prop :=
  ∀ x, ∃ z, ∀ y, p y = p x → accA y z

def p12 : Case3 → Bool | Case3.c0 => false | Case3.c1 => false | Case3.c2 => true
def p13 : Case3 → Bool | Case3.c0 => false | Case3.c1 => true | Case3.c2 => false
def p23 : Case3 → Bool | Case3.c0 => true | Case3.c1 => false | Case3.c2 => false

theorem adeq12 : AdeqPart p12 := by
  intro x
  cases x with
  | c0 => exact ⟨Out.o2, by intro y hy; cases y <;> simp_all [p12, accA]⟩
  | c1 => exact ⟨Out.o2, by intro y hy; cases y <;> simp_all [p12, accA]⟩
  | c2 => exact ⟨Out.o0, by intro y hy; cases y <;> simp_all [p12, accA]⟩

theorem adeq13 : AdeqPart p13 := by
  intro x
  cases x with
  | c0 => exact ⟨Out.o1, by intro y hy; cases y <;> simp_all [p13, accA]⟩
  | c1 => exact ⟨Out.o1, by intro y hy; cases y <;> simp_all [p13, accA]⟩
  | c2 => exact ⟨Out.o2, by intro y hy; cases y <;> simp_all [p13, accA]⟩

theorem adeq23 : AdeqPart p23 := by
  intro x
  cases x with
  | c0 => exact ⟨Out.o1, by intro y hy; cases y <;> simp_all [p23, accA]⟩
  | c1 => exact ⟨Out.o0, by intro y hy; cases y <;> simp_all [p23, accA]⟩
  | c2 => exact ⟨Out.o1, by intro y hy; cases y <;> simp_all [p23, accA]⟩

theorem pairwise_incomparable_adequate :
    ¬ SameBlockLe p12 p13 ∧ ¬ SameBlockLe p13 p12 ∧
    ¬ SameBlockLe p12 p23 ∧ ¬ SameBlockLe p23 p12 ∧
    ¬ SameBlockLe p13 p23 ∧ ¬ SameBlockLe p23 p13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> first
      | exact Bool.false_ne_true (h Case3.c0 Case3.c1 rfl)
      | exact Bool.false_ne_true (h Case3.c0 Case3.c2 rfl)
      | exact Bool.true_ne_false (h Case3.c1 Case3.c2 rfl)

/-- No adequate partition is coarser than all three (so there is no greatest/least-state adequate partition). -/
theorem no_common_adequate_coarsening {K : Type} (p : Case3 → K)
    (h12 : SameBlockLe p12 p) (h13 : SameBlockLe p13 p)
    (hp23 : SameBlockLe p23 p) (ha : AdeqPart p) : False := by
  have e01 : p Case3.c0 = p Case3.c1 := h12 Case3.c0 Case3.c1 rfl
  have e02 : p Case3.c0 = p Case3.c2 := h13 Case3.c0 Case3.c2 rfl
  have hall : ∀ y : Case3, p y = p Case3.c0 := by
    intro y
    cases y with
    | c0 => rfl
    | c1 => exact e01.symm
    | c2 => exact e02.symm
  obtain ⟨z, hz⟩ := ha Case3.c0
  exact triple_unacceptable ⟨z, hz _ (hall _ _), hz _ (hall _ _), hz _ (hall _ _)⟩

# print axioms exact_decoder_iff_fiberConstant
#print axioms set_decoder_iff_fiberCommon
#print axioms total_factor_iff
#print axioms universe_injection
#print axioms minimal_certificate_injection
#print axioms n_arity_tower

end AnomalonRecovery.Dist
```

*Self-check note on F1:* `self_conflict_defeats_all_labels` above contains a convoluted term proof that risks failing typechecking (`exact fun _ => ...` inside `apply ... .mp hd` goal shape). Replace that one declaration with the clean derivation from `self_conflict_no_decoder` below (or delete `self_conflict_defeats_all_labels` and keep `self_conflict_no_decoder`, which is complete and clean):

```lean
-- Clean replacement for `self_conflict_defeats_all_labels` (put after `self_conflict_no_decoder`):
theorem self_conflict_all_labels {B I L V Y : Type}
    (P : B → I → V) (Q : B → I → Y) (b : B)
    (hself : ∃ i j, P b i = P b j ∧ Q b i ≠ Q b j) :
    ∀ l : B → L, ¬ ∃ d : (L × V) → Option Y,
      ∀ b i, d (l b, P b i) = some (Q b i) :=
  fun l => self_conflict_no_decoder l P Q b hself
```

Also in `tower_refutes_pairwise_for_n3`, the `e2` branch proof:
- for `h0 : y = 1 ∨ y = 2` and `y = 2`, `cases h0` second branch `e2 : y = 2`; `subst y` substitutes `y := 2` (when `e2 : y = 2`, `subst y` replaces `y` with `2` — works). Then `h1 : y = 0 ∨ y = 2` becomes `2 = 0 ∨ 2 = 2`; branch `inl e0 : 2 = 0` closed by `simp at e0`, branch `inr e2` trivial but `h2` is false at `y = 2` (`h2 : y = 0 ∨ y = 1` becomes `2 = 0 ∨ 2 = 1`). Fix that branch explicitly to avoid a failed `simp at e2`:
  ```lean
  | inr e2 =>
      have y2 : y = 2 := e2
      subst y
      cases h2 with
      | inl e0 => simp at e0
      | inr e1 => simp at e1
  ```
  And in the `inl e0` (`y = 1`) branch: `subst y` makes `h2 : 1 = 0 ∨ 1 = 1`, which is **true**, so the contradiction comes from `h1 : 1 = 0 ∨ 1 = 2`! Corrected `cases h0` block:
  ```lean
  cases h0 with
  | inl e0 =>
      subst y
      cases h1 with
      | inl h10 => simp at h10
      | inr h12 => simp at h12
  | inr e2 =>
      subst y
      cases h2 with
      | inl h20 => simp at h20
      | inr h21 => simp at h21
  ```
  (Here `subst y` on `h0 : y = 1` replaces `y` by `1`, `simp at h12` on `1 = 2` closes via contradiction—`simp` at a hypothesis reduces `1 = 2` to `False` and closes the goal.)

In `pairwise_incomparable_adequate`, `Bool.false_ne_true` / `Bool.true_ne_false` names may not exist in core; replace with `by decide` contradictions using a uniform tactic per pair:
```lean
theorem pairwise_incomparable_adequate :
    ¬ SameBlockLe p12 p13 ∧ ¬ SameBlockLe p13 p12 ∧
    ¬ SameBlockLe p12 p23 ∧ ¬ SameBlockLe p23 p12 ∧
    ¬ SameBlockLe p13 p23 ∧ ¬ SameBlockLe p23 p13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := h Case3.c0 Case3.c1 rfl; cases this
  · have := h Case3.c0 Case3.c2 rfl; cases this
  · have := h Case3.c0 Case3.c1 rfl; cases this
  · have := h Case3.c0 Case3.c2 rfl; cases this
  · have := h Case3.c1 Case3.c2 rfl; cases this
  · have := h Case3.c1 Case3.c2 rfl; cases this
```
(Check pairs: `SameBlockLe p13 p12` merges c0,c2 in p13 not in p12 -> pair `(c0,c2)` gives `false = true` for p12? p12 c0=false, p12 c2=true -> yes `false=true` `cases this` closes. `SameBlockLe p12 p23`: p12 merges c0,c1; p23 c0=true, c1=false -> `true=false` -> closes. `SameBlockLe p23 p12`: p23 merges c1,c2 (both false? p23 c1=false, c2=false — p23 as defined merges **c1,c2** because p23 c0=true, c1=false, c2=false! So p23 merges c1,c2, and p12 separates c1,c2 -> pair `(c1,c2)` gives p12 `false = true`? p12 c1=false, p12 c2=true -> `false = true` yes closes!). Verify all six against definitions:
`p12`: (F,F,T) merges (0,1). `p13`: (F,T,F) merges (0,2). `p23`: (T,F,F) merges (1,2).
1. `¬ SameBlockLe p12 p13`: pair with p12 equal, p13 unequal -> (c0,c1): p12 F=F, p13 F≠T -> `F = T`? `h c0 c1 rfl` has type `p13 c0 = p13 c1` = `false = true` -> `cases this` works!
2. `¬ SameBlockLe p13 p12`: pair with p13 equal, p12 unequal -> (c0,c2): p12 F≠T -> `false = true` works!
3. `¬ SameBlockLe p12 p23`: pair with p12 equal, p23 unequal -> (c0,c1): p23 `true = false` -> `cases this` works!
4. `¬ SameBlockLe p23 p12`: pair with p23 equal, p12 unequal -> (c1,c2): p12 `false = true` -> `cases this` works!
5. `¬ SameBlockLe p13 p23`: pair with p13 equal, p23 unequal -> (c0,c2)? p13 (c0,c2) equal (both F), p23 c0=T, c2=F -> `T = F` works. Use `(c0,c2)` not `(c1,c2)` (p13 c1=T, c2=F unequal so `rfl` for `p13 c1 = p13 c2` fails!). Fix item 5 to `h Case3.c0 Case3.c2 rfl` (`p23 c0 = p23 c2` = `true = false` -> `cases`).
6. `¬ SameBlockLe p23 p13`: pair with p23 equal, p13 unequal -> (c1,c2): p13 c1=T, c2=F -> `true = false` -> item 6 `h c1 c2 rfl` works (`rfl` proves `p23 c1 = p23 c2` since both false).
So items 1..6 pairs: `(c0,c1), (c0,c2), (c0,c1), (c1,c2), (c0,c2), (c1,c2)` — item 4 earlier had `(c0,c2)` (wrong: p23 c0=T, c2=F so `rfl` fails); corrected list: `(c0,c1)`, `(c0,c2)`, `(c0,c1)`, `(c1,c2)`, `(c0,c2)`, `(c1,c2)`:

```lean
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact Bool.noConfusion (h Case3.c0 Case3.c1 rfl)
  · exact Bool.noConfusion (h Case3.c0 Case3.c2 rfl)
  · exact Bool.noConfusion (h Case3.c0 Case3.c1 rfl)
  · exact Bool.noConfusion (h Case3.c1 Case3.c2 rfl)
  · exact Bool.noConfusion (h Case3.c0 Case3.c2 rfl)
  · exact Bool.noConfusion (h Case3.c1 Case3.c2 rfl)
```
Using `cases h ...` directly (`have hh := ...; cases hh`) is cleanest since `false=true` and `true=false` both close by `cases`. Use:
`· have hh := h Case3.c0 Case3.c1 rfl; cases hh` etc. with those exact pairs.

Also fix `# print axioms` typo (space) → `#print axioms exact_decoder_iff_fiberConstant`.

---

## File 2 — `RecoveryWarrantPreservation.lean`

```lean
import Lean

namespace AnomalonRecovery.Warrant

/-! ### A. Lower/upper warrant asymmetry and exact uncertainty regions -/

/-- Membership of `y` in the intersection of acceptable sets over alternatives in `S`. -/
def Wint {Alt Y : Type} (A : Alt → Y → Prop) (S : Alt → Prop) (y : Y) : Prop :=
  ∀ a, S a → A a y

def SubP {Alt : Type} (S T : Alt → Prop) : Prop := ∀ a, S a → T a

theorem W_antitone {Alt Y : Type} {A : Alt → Y → Prop} {S T : Alt → Prop} {y : Y}
    (hST : SubP S T) (h : Wint A T y) : Wint A S y :=
  fun a ha => h a (hST a ha)

theorem obstruction_upward {Alt Y : Type} {A : Alt → Y → Prop} {L U : Alt → Prop}
    (hLU : SubP L U) (hobs : ¬ ∃ y, Wint A L y) : ¬ ∃ y, Wint A U y := by
  intro ⟨y, hy⟩
  exact hobs ⟨y, W_antitone hLU hy⟩

theorem adequacy_downward {Alt Y : Type} {A : Alt → Y → Prop} {L U : Alt → Prop} {y : Y}
    (hLU : SubP L U) (h : Wint A U y) : Wint A L y :=
  W_antitone hLU h

theorem sandwich {Alt Y : Type} {A : Alt → Y → Prop} {L P U : Alt → Prop} {y : Y}
    (hLP : SubP L P) (hPU : SubP P U) (h : Wint A U y) : Wint A L y :=
  W_antitone (fun a ha => hPU a (hLP a ha)) h

/-- When `Y` has an inhabitant `y0`, an empty lower intersection certifies non-emptiness of `L` (and of any `Φ ⊇ L`). -/
theorem obs_nonempty_L_and_Phi {Alt Y : Type} (y0 : Y) (A : Alt → Y → Prop)
    {L Φ : Alt → Prop} (hLΦ : SubP L Φ) (hobs : ¬ ∃ y, Wint A L y) :
    (∃ a, L a) ∧ ∃ a, Φ a := by
  by_cases hL : ∃ a, L a
  · exact ⟨hL, by obtain ⟨a, ha⟩ := hL; exact ⟨a, hLΦ a ha⟩⟩
  · exfalso
    apply hobs
    refine ⟨y0, fun a ha => ?_⟩
    exact (hL ⟨a, ha⟩).elim

/-- Vacuity of `Wint` on empty `Φ`: `y` in `W(∅)` proves nothing non-vacuous. -/
theorem empty_alt_intersection_vacuous {Alt Y : Type} (y0 : Y) (A : Alt → Y → Prop) :
    Wint A (fun _ => False) y0 := by
  intro a ha
  exact (ha.elim)

/-! ### Exact semantic uncertainty over a supplied family `F` of admissible target collections -/

def Pstar {Alt Y : Type} (A : Alt → Y → Prop) (F : (Alt → Prop) → Prop) (y : Y) : Prop :=
  ∀ S, F S → Wint A S y

def SomeW {Alt Y : Type} (A : Alt → Y → Prop) (F : (Alt → Prop) → Prop) (y : Y) : Prop :=
  ∃ S, F S ∧ Wint A S y

def Mstar {Alt Y : Type} (A : Alt → Y → Prop) (F : (Alt → Prop) → Prop) (y : Y) : Prop :=
  SomeW A F y ∧ ¬ Pstar A F y

def Nstar {Alt Y : Type} (A : Alt → Y → Prop) (F : (Alt → Prop) → Prop) (y : Y) : Prop :=
  ¬ SomeW A F y

/-- Pairwise disjointness of `P*, M*, N*` is constructive. -/
theorem uncertainty_disjoint {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) (y : Y) :
    ¬ (Pstar A F y ∧ Mstar A F y) ∧
    ¬ (Pstar A F y ∧ Nstar A F y) ∧
    ¬ (Mstar A F y ∧ Nstar A F y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact h.2.2 h.1
  · intro h; exact h.2 ⟨F? impossible⟩
  · intro h; exact h.2 h.1.1
```

*Correction while writing:* fix `uncertainty_disjoint` cleanly as follows (no dummy term):
```lean
theorem uncertainty_disjoint {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) (y : Y) :
    ¬ (Pstar A F y ∧ Mstar A F y) ∧
    ¬ (Pstar A F y ∧ Nstar A F y) ∧
    ¬ (Mstar A F y ∧ Nstar A F y) := by
  refine ⟨fun h => h.2.2 h.1, ?_, fun h => h.2 h.1.1⟩
  · intro h
    apply h.2
    exact ⟨F? ⟩
```
Do not include either broken sketch. Use this exact verified-shape version:
```lean
theorem uncertainty_disjoint {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) (y : Y) :
    ¬ (Pstar A F y ∧ Mstar A F y) ∧
    ¬ (Pstar A F y ∧ Nstar A F y) ∧
    ¬ (Mstar A F y ∧ Nstar A F y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h.2.2 h.1
  · intro h
    obtain ⟨S, hFS, _⟩ := h.1
    exact h.2 ⟨S, hFS, h.1⟩
  · intro h
    exact h.2 h.1.1
```
Check middle branch: `h : Pstar A F y ∧ Nstar A F y` where `Nstar` is `¬ SomeW`. So `h.2` is the proof of `¬ SomeW` (a function), not a conjunction to `obtain` from! Correct middle branch: `exact h.2 (by ...)` — `h.1 : Pstar` does NOT give `SomeW` without `F` nonempty! Indeed if `F` is empty, `Pstar` holds vacuously and `Nstar = ¬SomeW` also holds! So `Pstar` and `Nstar` are **NOT disjoint when `F = ∅`**!

Catch of the century: source `P*, N*, M*` partition requires `F` nonempty (`hF : ∃ S, F S`)! Check: if `F = ∅`, `P* = Y` (vacuous), `SomeW = ∅`, `N* = Y` -> overlap! The review stated `F ⊆ P(U)` "nonempty family" — must carry explicit `hF : ∃ S, F S` hypothesis! With `hF`, `Pstar` and `Nstar` ARE disjoint: from `⟨S0, hFS0⟩` and `hP : Pstar`, get `Wint A S0 y`, hence `SomeW ⟨S0, hFS0, ...⟩` contradicting `Nstar`. This is a great non-emptiness catch—include `hF` explicitly in `uncertainty_disjoint`, `uncertainty_cover`, etc., and note in ledger (source review did specify nonempty `𝔉` in §2.3—yes review §2.3 says "let `𝔉 ⊆ P(U)` be the nonempty family"—so keeping `hF` explicit matches it and prevents vacuity!). Good.

Correct disjointness with `hF : ∃ S, F S`:
```lean
theorem uncertainty_disjoint {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) (hF : ∃ S, F S) (y : Y) :
    ¬ (Pstar A F y ∧ Mstar A F y) ∧
    ¬ (Pstar A F y ∧ Nstar A F y) ∧
    ¬ (Mstar A F y ∧ Nstar A F y) := by
  obtain ⟨S0, hS0⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact h.2.2 h.1
  · intro h
    exact h.2 ⟨S0, hS0, h.1 S0 hS0⟩
  · intro h
    exact h.2 h.1.1

theorem uncertainty_cover {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) (y : Y) :
    Pstar A F y ∨ Mstar A F y ∨ Nstar A F y := by
  classical
  by_cases hS : SomeW A F y
  · by_cases hP : Pstar A F y
    · exact Or.inl hP
    · exact Or.inr (Or.inl ⟨hS, hP⟩)
  · exact Or.inr (Or.inr hS)

/-- Every unresolved exact answer is universally accepted by one admissible target and rejected by another. -/
theorem mstar_witnesses {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) {y : Y} (hy : Mstar A F y) :
    (∃ S, F S ∧ Wint A S y) ∧ ∃ S, F S ∧ ¬ Wint A S y := by
  classical
  refine ⟨hy.1, ?_⟩
  by_contra hc
  apply hy.2
  intro S hFS
  by_contra hw
  exact hc ⟨S, hFS, hw⟩
```

Now sandwich vs exact:
```lean
def Msand {Alt Y : Type} (A : Alt → Y → Prop) (L U : Alt → Prop) (y : Y) : Prop :=
  Wint A L y ∧ ¬ Wint A U y

def Nsand {Alt Y : Type} (A : Alt → Y → Prop) (L : Alt → Prop) (y : Y) : Prop :=
  ¬ Wint A L y

/-- Conservative sandwich regions lie inside exact regions when every `F`-target lies between `L` and `U`. -/
theorem sandwich_conservative {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) {L U : Alt → Prop}
    (hsub : ∀ S, F S → SubP L S ∧ SubP S U) (y : Y) :
    (Wint A U y → Pstar A F y) ∧
    (Nsand A L y → Nstar A F y) ∧
    (Mstar A F y → Msand A L U y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hU S hFS
    exact W_antitone (hsub S hFS).2 hU
  · intro hNL hSome
    obtain ⟨S, hFS, hWS⟩ := hSome
    exact hNL (W_antitone (hsub S hFS).1 hWS)
  · intro hM
    refine ⟨W_antitone (hsub _ hM.1.1.choose_spec.1).1 ?_, hM.1.1?⟩
```
Write `Mstar` inclusion cleanly without `.choose_spec` gymnastics:
`hM.1 : SomeW A F y`, so `obtain ⟨S, hFS, hWS⟩ := hM.1` first!
```lean
  · intro hM
    obtain ⟨S, hFS, hWS⟩ := hM.1
    refine ⟨W_antitone (hsub S hFS).1 hWS, ?_⟩
    intro hWU
    exact hM.2 (fun S' hS' => W_antitone (hsub S' hS').2 hWU)
```
Check last line: `hWU : Wint A U y`; for any `S' ∈ F`, `S' ⊆ U` gives `Wint A S' y` via `W_antitone (hsub S' hS').2 hWU`; that function `fun S' hS' => ...` IS `Pstar A F y` — exact! Constructive, no classical.

Endpoint exactness (`hL : F L`, `hU : F U` plus `hsub`):
```lean
theorem sandwich_eq_exact_of_endpoints {Alt Y : Type} (A : Alt → Y → Prop)
    (F : (Alt → Prop) → Prop) {L U : Alt → Prop}
    (hsub : ∀ S, F S → SubP L S ∧ SubP S U) (hL : F L) (hU : F U) (y : Y) :
    (Pstar A F y ↔ Wint A U y) ∧
    (SomeW A F y ↔ Wint A L y) ∧
    (Mstar A F y ↔ Msand A L U y) ∧
    (Nstar A F y ↔ Nsand A L y) := by
  have hPU : Wint A U y → Pstar A F y :=
    fun h S hFS => W_antitone (hsub S hFS).2 h
  have hPL : Wint A L y → SomeW A F y := fun h => ⟨L, hL, h⟩
  have hP' : Pstar A F y → Wint A U y := fun h => h U hU
  have hS' : SomeW A F y → Wint A L y := by
    intro h
    obtain ⟨S, hFS, hWS⟩ := h
    exact W_antitone (hsub S hFS).1 hWS
  refine ⟨⟨hP', hPU⟩, ⟨hS', hPL⟩, ?_, ?_⟩
  · constructor
    · intro hm
      have hWLe : Wint A L y := hS' hm.1
      have hNotU : ¬ Wint A U y := fun hu => hm.2 (hPU hu)
      exact ⟨hWLe, hNotU⟩
    · intro hm
      have hInL : SomeW A F y := hPL hm.1
      have hNotP : ¬ Pstar A F y := fun hp => hm.2 (hP' hp)
      exact ⟨hInL, hNotP⟩
  · exact not_congr (Iff.intro hS' hPL) -- check `not_congr` core exists
```
`not_congr` exists in core (`not_congr : (a ↔ b) → (¬a ↔ ¬b)`), or use `⟨fun hn hw => hn (hPL hw), fun hn hw => hn (hS' hw)⟩` to avoid any name doubt. Use explicit pair.

Since `sandwich_eq_exact_of_endpoints` holds without subset-freedom, it also proves `CM_corr` does not block answer-by-answer exactness at endpoints—good.

### B. Quotient images and preimages

```lean
def Wimg {Alt Y Q : Type} (A : Alt → Y → Prop) (q : Y → Q)
    (S : Alt → Prop) (z : Q) : Prop :=
  ∀ i, S i → ∃ y, A i y ∧ q y = z

def Afib {Alt Y Q : Type} (A : Alt → Y → Prop) (q : Y → Q)
    (z : Q) (i : Alt) (y : Y) : Prop := q y = z ∧ A i y

theorem inter_image_subset_image_inter {Alt Y Q : Type} {A : Alt → Y → Prop}
    {q : Y → Q} {S : Alt → Prop} {z : Q}
    (h : ∃ y, q y = z ∧ Wint A S y) : Wimg A q S z := by
  obtain ⟨y, hq, hy⟩ := h
  intro i hi
  exact ⟨y, hy i hi, hq⟩

/-- `z ∈ ⋂ q(A_i)` iff each individual fiber-restricted acceptable set is nonempty. -/
theorem wimg_iff_each_fiber_nonempty {Alt Y Q : Type} (A : Alt → Y → Prop)
    (q : Y → Q) (S : Alt → Prop) (z : Q) :
    Wimg A q S z ↔ ∀ i, S i → ∃ y, Afib A q z i y := by
  constructor
  · intro h i hi
    obtain ⟨y, hA, hq⟩ := h i hi
    exact ⟨y, hq, hA⟩
  · intro h i hi
    obtain ⟨y, hq, hA⟩ := h i hi
    exact ⟨y, hA, hq⟩

/-- `z ∈ q(⋂ A_i)` iff the family of fiber-restricted sets has a common element in the fiber. -/
theorem q_inter_iff_fiber_common {Alt Y Q : Type} (A : Alt → Y → Prop)
    (q : Y → Q) (S : Alt → Prop) (z : Q) :
    (∃ y, q y = z ∧ Wint A S y) ↔ ∃ y, Afib? ... := ...
```
Keep simple exact equivalence:
`z ∈ q(W)` is `(∃ y, Wint A S y ∧ q y = z)`, which equals `(∃ y, q y = z ∧ Wint A S y)` by `And.comm` reorder; and `Wint (Afib A q z) S y ↔ (q y = z ∧ Wint A S y)`. State:
```lean
theorem afib_common_iff {Alt Y Q : Type} (A : Alt → Y → Prop)
    (q : Y → Q) (S : Alt → Prop) (z : Q) (y : Y) :
    Wint (Afib A q z) S y ↔ (q y = z ∧ Wint A S y) := by
  constructor
  · intro h
    exact ⟨(h y? ...)⟩
```
Careful: `h : ∀ i, S i → Afib A q z i y` gives `q y = z` only if `S` is nonempty at some index! If `S` is empty, `Wint (Afib ...) S y` is vacuously true even when `q y ≠ z`! So `afib_common_iff` needs `S` nonempty (`∃ i0, S i0`) — OR define `Afib` to include `q y = z` and state equivalence for non-empty `S`, plus general statement without S-nonempty:
`(∃ y, q y = z ∧ Wint A S y) ↔ (∃ y, q y = z ∧ ∀ i, S i → Afib? ...)`. Cleanest exact statement valid even for empty S:
`Wimg A q S z ↔ ∀ i, S i → ∃ y, q y = z ∧ A i y` (already `wimg_iff_each_fiber_nonempty`), and
`z ∈ image of W`: `(∃ y, Wint A S y ∧ q y = z) ↔ ∃ y, (q y = z ∧ Wint A S y)` trivial `And` swap. And **discrepancy characterization**:
```lean
theorem image_inter_discrepancy_iff {Alt Y Q : Type} (A : Alt → Y → Prop)
    (q : Y → Q) (S : Alt → Prop) (z : Q) :
    (Wimg A q S z ∧ ¬ ∃ y, Wint A S y ∧ q y = z) ↔
      (∀ i, S i → ∃ y, q y = z ∧ A i y) ∧ ¬ ∃ y, q y = z ∧ Wint A S y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨y, hA, hq⟩ := (wimg_iff_each_fiber_nonempty A q S z).mp h.1 i hi
      exact ⟨y, hq, hA⟩
    · intro hy
      obtain ⟨y, hq, hw⟩ := hy
      exact h.2 ⟨y, hw, hq⟩
  · intro h
    refine ⟨?_, ?_⟩
    · apply (wimg_iff_each_fiber_nonempty A q S z).mpr
      intro i hi
      obtain ⟨y, hq, hA⟩ := h.1 i hi
      exact ⟨y, hA, hq⟩
    · intro hy
      obtain ⟨y, hw, hq⟩ := hy
      exact h.2 ⟨y, hq, hw⟩
```
Notice this is valid for ALL `S` (including empty S? If S empty, LHS `Wimg` vacuously true, and `¬∃ y, Wint A ∅ y ∧ q y = z`: if Y inhabited, Wint A ∅ y true so false when Y inhabited; RHS `¬∃y q y = z ∧ True` also false when z in image—consistent!). No non-emptiness trap because we didn't fold `q y = z` into `Afib` membership condition without carrying it outside. 

Concrete image obstruction concealment:
```lean
inductive Alt2 | a1 | a2 deriving DecidableEq
inductive Y2 | n0 | n1 deriving DecidableEq
inductive QStar | star deriving DecidableEq

def A2 (i : Alt2) (y : Y2) : Prop :=
  match i with
  | Alt2.a1 => y = Y2.n0
  | Alt2.a2 => y = Y2.n1

def qConst (_ : Y2) : QStar := QStar.star

theorem quotient_conceals_obstruction :
    Wimg A2 qConst (fun _ => True) QStar.star ∧
    ¬ ∃ y, Wint A2 (fun _ => True) y := by
  constructor
  · intro i _
    cases i with
    | a1 => exact ⟨Y2.n0, rfl, rfl⟩
    | a2 => exact ⟨Y2.n1, rfl, rfl⟩
  · intro h
    obtain ⟨y, hy⟩ := h
    have h0 := hy Alt2.a1 trivial
    have h1 := hy Alt2.a2 trivial
    have he : Y2.n0 = Y2.n1 := h0.symm.trans h1
    cases he
```
`hy Alt2.a1 trivial` has type `A2 a1 y` defeq `y = Y2.n0` — `h0.symm.trans h1` typechecks (`h0 : y = n0`, `h1 : y = n1` -> `h0.symm : n0 = y`, `.trans h1 : n0 = n1`). `cases he` on `n0 = n1` closes. Good.

Preimages:
```lean
def Apre {Alt Yold Ynew : Type} (A : Alt → Yold → Prop) (q : Ynew → Yold)
    (i : Alt) (y : Ynew) : Prop := A i (q y)

theorem W_pre_iff {Alt Yold Ynew : Type} {A : Alt → Yold → Prop}
    {q : Ynew → Yold} {S : Alt → Prop} {y : Ynew} :
    Wint (Apre A q) S y ↔ Wint A S (q y) :=
  Iff.rfl

theorem pre_nonempty_forward {Alt Yold Ynew : Type} {A : Alt → Yold → Prop}
    {q : Ynew → Yold} {S : Alt → Prop}
    (h : ∃ ynew, Wint (Apre A q) S ynew) : ∃ yold, Wint A S yold := by
  obtain ⟨yn, hy⟩ := h
  exact ⟨q yn, (W_pre_iff (A := A) (q := q)).mp hy⟩

/-- Surjectivity of `q` is necessary and sufficient for positive non-emptiness preservation across *all* families. -/
theorem pre_nonempty_all_iff_surjective {Alt Yold Ynew : Type} (a0 : Alt) (q : Ynew → Yold) :
    (∀ (A : Alt → Yold → Prop) (S : Alt → Prop),
      (∃ yold, Wint A S yold) → ∃ ynew, Wint (Apre A q) S ynew) ↔
    (∀ yold, ∃ ynew, q ynew = yold) := by
  constructor
  · intro h y0
    have hex : ∃ yold, Wint (fun (_ : Alt) (y : Yold) => y = y0)
        (fun i : Alt => i = a0) y0 :=
      ⟨y0, fun i hi => by rw [hi]⟩
    obtain ⟨yn, hyn⟩ := h _ _ hex
    exact ⟨yn, hyn a0 rfl⟩
  · intro hq A S h
    obtain ⟨yold, hy⟩ := h
    obtain ⟨yn, hqe⟩ := hq yold
    refine ⟨yn, (W_pre_iff (A := A) (q := q)).mpr ?_⟩
    rw [hqe]
    exact hy
```
In forward direction `hex` witness function `fun i hi => by rw [hi]`: goal after intro is `(fun _ y => y = y0) i (q?)` — for `Wint (fun _ y => y = y0) S y0`, `Wint` unfolds to `∀ a, S a → (fun _ y => y = y0) a y0` -> beta `y0 = y0`; `by rw [hi]` on goal `y0 = y0`? `rw [hi]` rewrites `i` in goal, which isn't there -> `rw` still closes by rfl? `rw [hi]` when no `i` in goal does nothing then tries rfl -> succeeds! Cleaner `by intro i _; rfl` (avoid `rw` unused variable warning/error "motive"—`rw` succeeds via rfl anyway, but `fun i _ => rfl` cleanest). Use `fun i _ => rfl` for `Wint` membership (after `intro i hi` syntax `fun i _ => rfl` directly as proof of `∀ a, S a → ...` works since lambda binds both). Write `⟨y0, fun _ _ => rfl⟩` — typechecks by defeq (`Wint` = `∀ a, S a → A a y`, `S a` is `a = a0`, goal `y0 = y0`). Good.

Non-surjective preimage creates obstruction:
```lean
def qFalse (_ : Unit) : Bool := false

def Atrue (_ : Unit) (y : Bool) : Prop := y = true

theorem non_surjective_preimage_creates_obstruction :
    (∃ y : Bool, Wint Atrue (fun _ => True) y) ∧
    ¬ ∃ yu : Unit, Wint (Apre Atrue qFalse) (fun _ => True) yu := by
  constructor
  · exact ⟨true, fun _ _ => rfl⟩
  · intro h
    obtain ⟨u, hu⟩ := h
    have hb := hu () trivial
    have : false = true := hb  -- Apre Atrue qFalse () u defeq qFalse u = true, qFalse u reduces to false
    cases this
```
`hb` type: `Wint (Apre Atrue qFalse) (fun _ => True) u` specialized `()` `trivial` gives `Apre Atrue qFalse () u` = `Atrue () (qFalse u)` = `qFalse u = true` = `false = true` defeq. `have : false = true := hb` typechecks; `cases this` closes. Good.

### C. Observation-dependent choice dichotomy (total decoder on realized image, `y0` default for off-image)

`set_decoder_iff_fiberCommon` in F1 is partial Option; here give total `d : R → Y` with `y0 : Y` default—self-contained in F2 (no cross-file import).

```lean
def FiberCommon {W R Y : Type} (r : W → R) (A : W → Y → Prop) : Prop :=
  ∀ z, (∃ w, r w = z) → ∃ y, ∀ w, r w = z → A w y

theorem total_obs_rule_iff {W R Y : Type} (r : W → R) (A : W → Y → Prop) (y0 : Y) :
    (∃ d : R → Y, ∀ w, A w (d (r w))) ↔ FiberCommon r A := by
  classical
  constructor
  · intro h z hz
    obtain ⟨d, hd⟩ := h
    obtain ⟨w0, hw0⟩ := hz
    refine ⟨d z, fun w hw => ?_⟩
    have he : d (r w) = d z := by rw [hw]
    rw [← he]
    exact hd w
  · intro hc
    let d : R → Y := fun z =>
      if h : ∃ w, r w = z then Classical.choose (hc z h) else y0
    refine ⟨d, fun w => ?_⟩
    have hw : ∃ w', r w' = r w := ⟨w, rfl⟩
    dsimp only [d]
    rw [dif_pos hw]
    exact (Classical.choose_spec (hc (r w) hw)) w rfl
```
Check forward branch: `hd w : A w (d (r w))`; goal `A w (d z)`; `rw [← he]` rewrites `d z` to `d (r w)`? `he : d (r w) = d z`, `← he` rewrites `d z` → `d (r w)` in goal -> exact hd w. Good.

Pointwise vs observation dichotomy as planned:
```lean
theorem pointwise_empty_unsolvable {W R Y : Type} (A : W → Y → Prop)
    (h : ∃ w, ¬ ∃ y, A w y) (r : W → R) :
    ¬ ∃ d : R → Y, ∀ w, A w (d (r w)) := by
  intro hd
  obtain ⟨d, hd⟩ := hd
  obtain ⟨w, hw⟩ := h
  exact hw ⟨d (r w), hd w⟩

theorem failure_dichotomy {W R Y : Type} (A : W → Y → Prop)
    (y0 : Y) (r : W → R)
    (hns : ¬ ∃ d : R → Y, ∀ w, A w (d (r w))) :
    (∃ w, ¬ ∃ y, A w y) ∨
    ((∀ w, ∃ y, A w y) ∧ ∃ z, (∃ w, r w = z) ∧ ¬ ∃ y, ∀ w, r w = z → A w y) := by
  classical
  by_cases hp : ∃ w, ¬ ∃ y, A w y
  · exact Or.inl hp
  · right
    have hall : ∀ w, ∃ y, A w y := by
      intro w
      exact Classical.byContradiction (fun hw => hp ⟨w, hw⟩)
    refine ⟨hall, ?_⟩
    by_contra hno
    apply hns
    apply (total_obs_rule_iff r A y0).mpr
    intro z hz
    by_contra hzc
    exact hno ⟨z, hz, hzc⟩
```
Check `Classical.byContradiction` signature in Lean core: `Classical.byContradiction : (¬a → False) → a` (yes exists `Classical.byContradiction`). `fun hw => hp ⟨w, hw⟩` has type `(¬ ∃ y, A w y) → False` -> gives `∃ y, A w y`. Good.

### D. Preservation, reflection, coverage (`005`)

```lean
def PresFwd {X Y X' Y' : Type} (u : X → X') (v : Y → Y')
    (A : X → Y → Prop) (A' : X' → Y' → Prop) : Prop :=
  ∀ x y, A x y → A' (u x) (v y)

def PresRef {X Y X' Y' : Type} (u : X → X') (v : Y → Y')
    (A : X → Y → Prop) (A' : X' → Y' → Prop) : Prop :=
  ∀ x y, A' (u x) (v y) → A x y

/-- Surjectivity of `v` onto acceptable transformed answers at `u x`. -/
def ImgPreCover {X Y X' Y' : Type} (u : X → X') (v : Y → Y')
    (A' : X' → Y' → Prop) : Prop :=
  ∀ x y', A' (u x) y' → ∃ y, v y = y'

theorem fwd_preserves_solvability {X Y X' Y' : Type} {u : X → X'} {v : Y → Y'}
    {A : X → Y → Prop} {A' : X' → Y' → Prop} (hf : PresFwd u v A A') {x : X}
    (h : ∃ y, A x y) : ∃ y', A' (u x) y' := by
  obtain ⟨y, hy⟩ := h
  exact ⟨v y, hf x y hy⟩

/-- Exact preservation on image + preimage coverage of acceptable target answers = exact adequacy equivalence. -/
theorem exact_plus_coverage_iff {X Y X' Y' : Type} {u : X → X'} {v : Y → Y'}
    {A : X → Y → Prop} {A' : X' → Y' → Prop}
    (hf : PresFwd u v A A') (hr : PresRef u v A A') (hc : ImgPreCover u v A') :
    ∀ x y', A' (u x) y' ↔ ∃ y, v y = y' ∧ A x y := by
  intro x y'
  constructor
  · intro hy'
    obtain ⟨y, hyv⟩ := hc x y' hy'
    have hyA' : A' (u x) (v y) := by rw [hyv]; exact hy'
    exact ⟨y, hyv, hr x y hyA'⟩
  · intro h
    obtain ⟨y, hyv, hyA⟩ := h
    have h1 := hf x y hyA
    rw [hyv] at h1
    exact h1

/-- Exact preservation on image alone does not preserve solvability (`A = ∅`, `A' = {true}` outside `v` image). -/
def exU (_ : Unit) (_ : Unit) : Prop := False
def exU' (_ : Unit) (y : Bool) : Prop := y = true
def exU_v (_ : Unit) : Bool := false

theorem exact_on_image_not_solvability :
    (∀ x y, exU x y ↔ exU' (x) (exU_v y)) ∧
    (¬ ∃ y, exU () y) ∧ (∃ y', exU' () y') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h; exact h.elim
    · intro h'
      -- exU' () (exU_v y) is `false = true`
      cases h'
  · intro h
    obtain ⟨y, hy⟩ := h
    exact hy
  · exact ⟨true, rfl⟩
```
Check `exU' (x) (exU_v y)`: `exU_v y = false`, so `exU' x (exU_v y)` is `false = true`. `cases h'` on `false = true` closes. In first bullet goal `exU x y` is `False` -> `exact h.elim` (`h : exU x y` defeq False -> `h.elim` works). Second direction `h' : exU' x (exU_v y)` -> `cases h'` (equality `false = true` defeq? `exU'` unfolds by defeq to `exU_v y = true` = `false = true`; `cases h'` reduces recursor on equality type by whnf -> closes). Good. Make types clean:
```lean
theorem exact_on_image_not_solvability :
    (∀ x y, exU x y ↔ exU' x (exU_v y)) ∧ ...
```
(`exU' (x)` was fine but clean parentheses.)

### E. Quotienting alternatives (`A∀` vs `A∃`)

```lean
def Aall {X Q Y : Type} (p : X → Q) (A : X → Y → Prop) (z : Q) (y : Y) : Prop :=
  ∀ x, p x = z → A x y

def Aex {X Q Y : Type} (p : X → Q) (A : X → Y → Prop) (z : Q) (y : Y) : Prop :=
  ∃ x, p x = z ∧ A x y

theorem all_implies_ex_of_fiber_nonempty {X Q Y : Type} {p : X → Q}
    {A : X → Y → Prop} {z : Q} {y : Y} (hf : ∃ x, p x = z) (h : Aall p A z y) :
    Aex p A z y := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨x, hx, h x hx⟩

theorem empty_fiber_all_not_ex :
    Aall (fun _ : Unit => false) (fun _ y => y = y) true false ∧
    ¬ Aex (fun _ : Unit => false) (fun _ y => y = y) true false := by
  constructor
  · intro x hx
    -- hx : false = true, but we can prove any equality `y = y` anyway
    rfl
  · intro h
    obtain ⟨x, hx, _⟩ := h
    cases hx
```
Even simpler `A` generic? Keep concrete: `Aall ... true false` = `∀ x, false = true → x? y = y` -> `fun x hx => rfl` (`y = y` reflexive). Write explicit `by intro x _; rfl` and `by intro h; obtain ⟨x, hx, _⟩ := h; cases hx`.

Union creates false universal adequacy / intersection misses existential demand:
```lean
def pbUnit (_ : Bool) : Unit := ()
def AbEq (b : Bool) (y : Bool) : Prop := y = b

theorem union_false_universal_and_intersection_misses_existential :
    (Aex pbUnit AbEq () false ∧ Aex pbUnit AbEq () true) ∧
    (∀ y : Bool, ¬ Aall pbUnit AbEq () y) := by
  refine ⟨⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩, ?_⟩
  intro y hy
  have h1 := hy false rfl  -- `y = false`? Aall pbUnit AbEq () y: for x=false, p false = () rfl -> AbEq false y = (y = false)
  have h2 := hy true rfl   -- y = true
  have he : (false : Bool) = true := h1.symm.trans h2
  cases he
```
Check `AbEq b y := y = b`; `hy false rfl : AbEq false y` = `y = false` (`h1`); `h2 : y = true`; `h1.symm.trans h2 : false = true` -> `cases he` closes. And `Aex pbUnit AbEq () false` = `∃ b : Bool, pbUnit b = () ∧ AbEq b false` = `b = false`? `AbEq b false` = `false = b`! So witness `b = false` gives `AbEq false false` = `false = false` rfl -> `⟨false, rfl, rfl⟩` works; `⟨true, rfl, rfl⟩` needs `AbEq true false` = `false = true` FALSE! Use `y=true` witness `⟨true, rfl, rfl⟩` and for `Aex ... false` use witness `false`: `AbEq false false` = `false = false` rfl — yes first was `⟨false, rfl, rfl⟩` for `Aex ... false`, correct! Second `Aex ... true` witness `true` -> `AbEq true true` = `true = true` rfl -> `⟨true, rfl, rfl⟩` works! Good.

### F. Relational forward preservation composition

```lean
def RelPres {X Y : Type} (RX : X → X → Prop) ... 
```
Use heterogeneous relation parameters explicitly:
```lean
theorem rel_fwd_pres_compose {X0 X1 X2 Y0 Y1 Y2 : Type}
    (RX1 : X0 → X1 → Prop) (RX2 : X1 → X2 → Prop)
    (RY1 : Y0 → Y1 → Prop) (RY2 : Y1 → Y2 → Prop)
    (A0 : X0 → Y0 → Prop) (A1 : X1 → Y1 → Prop) (A2 : X2 → Y2 → Prop)
    (h1x : ∀ {x x'}, RX1 x x' → ∀ {y y'}, RY1 y y' → A0 x y → A1 x' y')
    ...
```
Simplify binder style to explicit args (`∀ x x' y y', ...` — easier to apply):
```lean
theorem rel_fwd_pres_compose {X0 X1 X2 Y0 Y1 Y2 : Type}
    {RX1 : X0 → X1 → Prop} {RX2 : X1 → X2 → Prop}
    {RY1 : Y0 → Y1 → Prop} {RY2 : Y1 → Y2 → Prop}
    {A0 : X0 → Y0 → Prop} {A1 : X1 → Y1 → Prop} {A2 : X2 → Y2 → Prop}
    (h1 : ∀ x x' y y', RX1 x x' → RY1 y y' → A0 x y → A1 x' y')
    (h2 : ∀ x x' y y', RX2 x x' → RY2 y y' → A1 x x'? ...)
```
Write clean signature:
```lean
theorem rel_fwd_pres_compose {X0 X1 X2 Y0 Y1 Y2 : Type}
    {RX1 : X0 → X1 → Prop} {RX2 : X1 → X2 → Prop}
    {RY1 : Y0 → Y1 → Prop} {RY2 : Y1 → Y2 → Prop}
    {A0 : X0 → Y0 → Prop} {A1 : X1 → Y1 → Prop} {A2 : X2 → Y2 → Prop}
    (h1 : ∀ x x' y y', RX1 x x' → RY1 y y' → A0 x y → A1 x' y')
    (h2 : ∀ x x' y y', RX2 x x' → RY2 y y' → A1 x y → A2 x' y')
    {x0 x2 y0 y2} (hx : ∃ x1, RX1 x0 x1 ∧ RX2 x1 x2)
    (hy : ∃ y1, RY1 y0 y1 ∧ RY2 y1 y2) (hA0 : A0 x0 y0) :
    A2 x2 y2 := by
  obtain ⟨x1, hx1, hx2⟩ := hx
  obtain ⟨y1, hy1, hy2⟩ := hy
  exact h2 x1 x2 y1 y2 hx2 hy2 (h1 x0 x1 y0 y1 hx1 hy1 hA0)
```
Note this composes existential witnesses `x1, y1` chosen independently—could intermediate `x1` and `y1` be mismatched so `A1 x1 y1` premise of h2 still holds because h1 produced `A1 x1 y1` for THAT `x1,y1` and h2 takes same `x1,y1` — yes we pass identical `x1,y1` to h1 and h2! So existential composition works! Nice. Also relation composition associativity as pointwise Iff:
```lean
theorem rel_comp_assoc {α β γ δ : Type} (R : α → β → Prop) (S : β → γ → Prop) (T : γ → δ → Prop)
    (x : α) (z : δ) :
    (∃ y, (∃ w, R x w ∧ S w y) ∧ T y z) ↔ ∃ w, R x w ∧ ∃ y, S w y ∧ T y z := by
  constructor
  · intro ⟨y, ⟨w, hr, hs⟩, ht⟩; exact ⟨w, hr, y, hs, ht⟩
  · intro ⟨w, hr, y, hs, ht⟩; exact ⟨y, ⟨w, hr, hs⟩, ht⟩
```
And `PresFwd` composition for maps is a special case (already covered; also state map forward preservation composes—2 lines).

### G. CM1 complete finite model

Use `Role` (`r0,r1,r2`) and `Bridge` (`b012,b021,b102,b120,b201,b210`). Avoid constructor name `b012` starting with letter b—valid identifier in Lean (`b012` is alphanumeric identifier, fine; constructors must start uppercase? In Lean 4 inductive constructor names **must start with uppercase letter or underscore?** Actually Lean 4 allows lowercase constructor names? `inductive Bool | false | true` — `Bool.false` and `Bool.true` ARE lowercase! Lean 4 allows lowercase constructors (e.g. `Option.some`, `Bool.true`). So `b012` fine; to be extra idiomatic use `p012` or `B012` — use uppercase `B012`, `B021`, `B102`, `B120`, `B201`, `B210` and roles `R0, R1, R2` — guaranteed no naming issues.)

`firstReport` (`r = 001`): R0→false, R1→false, R2→true.
`secondReport` (`s = 011`): R0→false, R1→true, R2→true.
`target` (`q = 010`): R0→false, R1→true, R2→false.
`br : Bridge → Role → Role` by match as tabulated.
`vis b i := (firstReport i, secondReport (br b i))`.

Let's verify `br` table from Python permutations `b` where `b(i)` = image of role i:
- B012 = (0,1,2): r0→r0, r1→r1, r2→r2
- B021 = (0,2,1): r0→r0, r1→r2, r2→r1
- B102 = (1,0,2): r0→r1, r1→r0, r2→r2
- B120 = (1,2,0): r0→r1, r1→r2, r2→r0
- B201 = (2,0,1): r0→r2, r1→r0, r2→r1
- B210 = (2,1,0): r0→r2, r1→r1, r2→r0
Matches Python `b` tuples.

All CM1 theorems can use `∀ b ∈ goodList, ...` with `decide` where closed and decidable! E.g. per-bridge recoverability of good bridges:
`theorem four_good_recover : ∀ b ∈ goodList, ∀ i ∈ allRoles, bridgeDec (missingTag b) (vis b i) = target i := by decide` — `i ∈ allRoles` bounded quantifier -> decidable! Even unbounded `i : Role` not decidable without Fintype, so bound by `allRoles`. For downstream use at a specific `i` (like r0 or r1) extract via `h b (by decide) i (by decide)` — write a helper `mem` proofs `by decide`. Or avoid list-bounded for Role by stating `∀ b ∈ goodList, ∀ i : Role, ...` (outer bounded decidable? No—inner unbounded Role makes whole Prop undecidable so `by decide` fails). Use `∀ i ∈ allRoles` and explicit convenience lemma `recover_at (b) (hb : b ∈ goodList) (i : Role)` proved by `cases b <;> cases i` or derive from bounded theorem with `List` membership proof `by cases i`? Membership `r0 ∈ allRoles` is `by decide` for concrete r0; for variable `i` prove `all_roles_mem : ∀ i : Role, i ∈ allRoles := by intro i; cases i <;> decide` (3 lines!). Then `∀ b ∈ goodList, ∀ i, ...` still not decidable because of inner ∀ i, but can prove via bounded version:
`have h := four_good_recover; exact fun b hb i => h b hb i (all_roles_mem i)` — clean!

Define `GoodB b : Prop := b = B012 ∨ b = B021 ∨ b = B102 ∨ b = B201` or `b ∈ goodList`. Use `b ∈ goodList` (decidable via `LawfulBEq`).

Blind failure over good bridges:
`theorem no_blind_decoder_good : ¬ ∃ d : (Bool × Bool) → Option Bool, ∀ b ∈ goodList, ∀ i, d (vis b i) = some (target i) := by`
`intro h; apply no_decoder_of_collision (V := vis)?` — `V` in `no_decoder` takes single case type `X`; here cases are `B × Role`! Instantiate `no_decoder_of_collision` (from F1 not imported in F2—re-prove tiny local `collision_no_opt_decoder` in F2 or write direct 5-line proof):
```
intro h
obtain ⟨d, hd⟩ := h
have h1 := hd B012 r0? -- bound quantifier! Write theorem without `∀ i` bounded: state `∀ b ∈ goodList, ∀ i, ...` for OUR general theorems (unbounded fine in theorem statements; only `by decide` needs bounded!).
```
Yes: only use bounded `∀ i ∈ allRoles` in `by decide` helper, and derive clean unbounded `∀ i : Role` lemmas immediately for public API:
`four_good_recover_all : ∀ b ∈ goodList, ∀ i : Role, ...` proved from bounded via `all_roles_mem`. Then `no_blind_decoder_good` uses public unbounded version with `hd B012 (by decide) r0` etc. Clean.

Also `per-bridge` recovery for all six individually: `each_good_has_decoder` and `bad_bridges_no_decoder` for B120/B210 via local collision (`vis b r0 = vis b r1` and `target r0 ≠ target r1`, both `by decide` after `cases b`? For b120/b210 concrete `by decide`). Verify `vis B120 R0` = `(firstReport R0 = false, secondReport (br B120 R0))`; `br B120 R0 = R1`; `secondReport R1 = true` -> `(false, true)`. `vis B120 R1` = `(firstReport R1 = false, secondReport (br B120 R1))`; `br B120 R1 = R2`; `secondReport R2 = true` -> `(false, true)`. Equal! `target R0 = false ≠ true = target R1` — collision with different target. Python confirmed roles 0 and 1 collide.

Anchor and audit proofs via `by decide` on `∀ b ∈ allBridges, ...` bounded over all 6 bridges -> decidable closed, kernel computes all! `auditRule` match on Bool pair, `auditTruth b := if b ∈ goodList then AuditOut.okTag (missingTag b) else AuditOut.collision` (`if b ∈ goodList` Prop with decidable instance -> fine; or Bool `decide (b ∈ goodList)` / pattern match `goodB : Bridge → Bool`). Define `goodB : Bridge → Bool` computable by match (B120/B210 false, rest true) and `goodList := [B012, B021, B102, B201]`; prove `goodB_iff_mem` or just use `goodB b = true` in `auditTruth` and `goodList` membership linked by `by decide` lemma `∀ b ∈ allBridges, goodB b = true ↔ b ∈ goodList` — easier use `goodList` membership in Prop `b ∈ goodList` (decidable). `auditTruth b := if b ∈ goodList then .okTag (missingTag b) else .collision` with `if_pos`/`if_neg` handled by `decide` in `audit_correct : (∀ b ∈ allBridges, auditRule (anchor b r0) (anchor b r1) = auditTruth b) := by decide`.

Single-anchor audit impossibility for all `j` (unbounded `j : Role`, theorem proved with `bool_three_eq`):
`bool_three_eq : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by intro a b c; cases a <;> cases b <;> cases c <;> simp` (`simp` closes true disjunctions; `<;> decide` safer: `cases a <;> cases b <;> cases c <;> decide`).
Then in theorem for fixed `j`, let `a := anchor B012 j`, `b := anchor B102 j`, `c := anchor B120 j`. From assumed `f` with `hf : ∀ b, f (anchor b j) = auditTruth b`, get `f a = okTag false`, `f b = okTag true`, `f c = collision` — check `auditTruth B012`: B012 in goodList, missingTag B012 = false -> `okTag false`; B102 missingTag = true -> `okTag true`; B120 not in goodList -> `collision`. Prove `ha' : f (anchor B012 j) = .okTag false` by `have := hf B012; simpa [auditTruth, missingTag, goodList] using this` or just `have h0 := hf B012; simp [auditTruth, goodList, missingTag] at h0` (simp evaluates membership). Then disjunction of `anchor` values -> `subst` and `simp_all` (constructor distinctness). Write explicit:
```lean
theorem bool_three_eq (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem one_anchor_cannot_audit_all (j : Role) :
    ¬ ∃ f : Bool → AuditOut, ∀ b : Bridge, f (anchor b j) = auditTruth b := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h0 : f (anchor B012 j) = AuditOut.okTag false := by
    have hh := hf B012
    simpa [auditTruth, goodList, missingTag] using hh
  have h1 : f (anchor B102 j) = AuditOut.okTag true := by
    have hh := hf B102
    simpa [auditTruth, goodList, missingTag] using hh
  have h2 : f (anchor B120 j) = AuditOut.collision := by
    have hh := hf B120
    simpa [auditTruth, goodList] using hh
  cases bool_three_eq (anchor B012 j) (anchor B102 j) (anchor B120 j) with
  | inl e => rw [e] at h0; simp at h0  -- wait h0 becomes f anchorB102 = okTag false, h1 is f anchorB102 = okTag true -> rw [e] at h0 then `rw [h1] at h0`? Use `rw [e] at h0; rw [h1] at h0`? h0 : f x = okTag false, after rw [e] at h0 : f y = okTag false; `rw [h1] at h0`? h1 : f y = okTag true rewrites LHS `f y` in h0 to `okTag true` giving `okTag true = okTag false` -> `simp at h0` or `cases h0`. Do `rw [e, h1] at h0; cases h0`? `rw [e] at h0` gives f y = okTag false; `rw [h1] at h0` rewrites f y to okTag true in h0? `rw` rewrites target occurrences of LHS of h1 (`f y`) in h0 -> yes gives `okTag true = okTag false`; `cases h0` closes. Even simpler `simp_all` closes each branch! Use `cases ... <;> simp_all` — `simp_all` handles equalities and constructor injectivity/disjointness automatically! Let's write `cases bool_three_eq ... with | inl e => ...` OR simply `have hor := bool_three_eq ...; rcases hor with e|e|e` (`rcases` core with import Lean) and `<;> simp_all`:
  `rcases bool_three_eq (anchor B012 j) (anchor B102 j) (anchor B120 j) with e | e | e <;> simp_all`
  Will `simp_all` use `e : anchor B012 j = anchor B102 j` together with `h0 : f (...) = okTag false` and `h1 : f (...) = okTag true` to derive False? `simp_all` substitutes/simplifies using equations between terms (not variables) via rewriting—yes `simp_all` uses all hypotheses as rewrite rules and detects `okTag true = okTag false` -> False. To be extra safe do explicit branch term proofs with `Eq.trans`:
  Helper general lemma:
  `eq_of_common_f {f} {x y z} {c1 c2 c3 : AuditOut} (e : x = y) (h0 : f x = c1) (h1 : f y = c2) (h2 : f z = c3) (hne12 : c1 ≠ c2) (hne13 : c1 ≠ c3) (hne23 : c2 ≠ c3) : False` — overkill. Explicit `rw`:
  - `e : a = b`: `have hh : AuditOut.okTag false = AuditOut.okTag true := by rw [← h0, ← h1, e]` — check `← h0` rewrites `okTag false` to `f a`? Goal `okTag false = okTag true`; `rw [← h0]` rewrites `okTag false` (RHS of h0? h0 : f a = okTag false, `← h0` has LHS `okTag false` -> rewrites occurrences in goal to `f a`) giving `f a = okTag true`; `rw [← h1]` rewrites `okTag true` to `f b` giving `f a = f b`; then `exact congrArg f e` or `rw [e]` closes -> `exact congrArg f e`! So:
    `exact AuditOut.noConfusion (by rw [← h0, ← h1]; exact congrArg f e)` — `AuditOut.noConfusion` exists for custom inductive (`noConfusion` auto-generated). Or `have hh := congrArg f e; rw [h0, h1] at hh; cases hh`! That's clean and zero name risk:
    `have hh := congrArg f e; rw [h0, h1] at hh; cases hh` (in branch `e : x = y`, hh : f x = f y -> rw [h0, h1] gives `okTag false = okTag true` -> `cases hh` closes!). In branch `e : x = z`: `rw [h0, h2] at hh; cases hh`. In branch `e : y = z`: `rw [h1, h2] at hh; cases hh`. Bulletproof!

Negative control reuse bit (`bridgeDec (missingTag B012) (vis B102 R1) ≠ target R1`) by `decide`. One-bit constant label fails via blind decoder contradiction (specialize `tagged` decoder with constant label). Also two-query worst-case lower bound is `one_anchor_cannot_audit_all R0` specialized to queries at role 0 only — mention. Also `auditRule` never hits `modelViolation` on the six bridges: `∀ b ∈ allBridges, auditRule ... ≠ AuditOut.modelViolation` by `by decide` (follows from audit_correct + auditTruth constructors).

Let's now write File 2 fully in final response cleanly (no broken snippets in final response—present clean corrected versions only!).

---

## File 3 — `RecoveryPatterns.lean` details check

Helpers:
`takeL`, `dropL` with `Nat` first arg:
```
def takeL : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n+1, a :: l => a :: takeL n l
```
`dropL` similar.
`length_takeL` if needed (`(takeL n l).length` — avoid needing length_takeL by proving `takeL_eq_of...` via `isPref` list equation instead: for `dropL` suffix lemma we used `takeL`? Earlier `isSuffB` used `dropL` and `takeL` for witness: `isSuffB p w := decide (dropL (w.length - p.length) w = p)`. Forward witness `r = takeL (w.length - p.length) w`, needs `takeL d w ++ dropL d w = w` (`take_drop` lemma by induction on n generalizing l — 6 lines) and `dropL d w = p` (`h`). Reverse `w = r ++ p` -> length `w.length - p.length = r.length` via `List.length_append` + `omega` -> `dropL r.length (r ++ p) = p` (`dropL_app_length` by induction on r). Clean, no `length_takeL` needed!)

`isPref` with `if a = b then isPref as bs else false`:
In `isPref_iff` proof write explicit induction avoiding `simp` fragility:
```lean
lemma isPref_iff [DecidableEq α] (p w : List α) :
    isPref p w = true ↔ ∃ r, w = p ++ r := by
  induction p generalizing w with
  | nil => simp [isPref]
  | cons a as ih =>
      cases w with
      | nil => simp [isPref]
      | cons b bs =>
          by_cases h : a = b
          · subst b
            simp only [isPref, if_pos rfl, List.cons_append, List.cons.injEq]
            -- goal: isPref as bs = true ↔ (a = a ∧ ∃? ...) careful cons.injEq on ∃ r
```
`∃ r, a :: bs = (a :: as) ++ r` — `List.cons.injEq` is for `a::bs = c::cs`, not directly under `∃` until simp pushes? `simp only [List.cons_append, List.cons.injEq]` turns body into `a = a ∧ bs = as ++ r`, then `exists_eq_left'`? Simpler explicit constructor after `subst b`:
```lean
          · subst b
            constructor
            · intro hp
              have hrest : isPref as bs = true := by
                have := hp
                simp [isPref] at this  -- might rewrite with h? after subst a=b so fine
                exact this
```
Avoid nested `simp` confusion: use `change (if a = a then isPref as bs else false) = true ↔ _`? After `subst b` `isPref (a::as) (a::bs)` unfolds by equation lemma—use `rw [isPref]`? Equation lemma `isPref (a::as) (b::bs)` specific pattern matches cons-cons -> `rw [isPref]` might rewrite recursive inner too? `rw [isPref]` rewrites first occurrence once. Then `rw [if_pos rfl]` -> goal `isPref as bs = true ↔ ∃ r, a :: bs = (a :: as) ++ r`.
Prove equivalence explicitly:
- `mp`: from `ih.mp hrest` get `r` with `bs = as ++ r`; witness `r`; goal `a :: bs = (a :: as) ++