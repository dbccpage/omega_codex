# Aleph owner map (statement level) — Discovery expansion, papers 010/110/130 residue

> **PR #1274 review correction (2026-12-13, staged).** The 39-file
> baseline below is a subset; three "gap/absent" conclusions are
> superseded and must not be cited as estate facts:
> (1) A refinement-order owner **exists**: `Aleph.Refinement`
> (`Joint`/`joint_eq_iff`/`joint_adequate`, review-supplied; outside the baseline).
> §4.1/§4.5 "no named joint / no packaged refinement order" describe
> the baseline only; remediation reuses `Joint`/`joint_eq_iff`/`joint_adequate`.
> Discovery is bridges between owners, not a parallel foundation.
> (2) `fin_pigeonhole` (§1.8/§4.3) is the counting owner and is
> **reused**, not re-proved. (3) 110/130 manuscripts are now fetched
> statement-level (full notes re-fetched this remediation);
> `TransformationDescent` owners for 110 are `adequate_iff_quotient`,
> `projected_commutes`, `projected_comp`,
> `representative_counterexample` (declarations fetched), and the
> split-surjective descent owner is
> `Math/WitnessedDifference/Descent.lean`
> (`function_descends_iff_fiber_constant` under a supplied section,
> `factor_unique_of_surjective`; manuscript-supplied receipt, not
> re-fetched). Exact decoder boundary (§4.2 corrected):
> `Factors ↔ Recoverable ∧ (Nonempty R → Nonempty Q)`; `Nonempty Q`
> sufficient, not necessary (`X=R=Q=∅`). Width iff (§4.3) is
> constant-report specialization only; general sufficiency +
> `FiniteReportWidth` `Proper`/`Faithful`/`MinimumReportWidth` bridge
> are next-slice obligations. Toolchain: repo pins
> `leanprover/lean4:v4.33.0` (both `lean-toolchain` files,
> review-supplied); checked 4.35.0 per Jeremy; pin compatibility
> unverified; separate upgrade PR recommended, pins unchanged here.

Base: `main cf80c893`, `dbccpage/omega_codex`. AuthorityEffect: None.
No GitHub calls made (429 hard stop respected).

## 0. Scope fence and method

- Sources read locally, byte-exact as supplied:
  `src/fm/lean/Aleph/Discovery/` (3 files) and the 39-file baseline
  `src/fm/lean/Aleph/*.lean` (29 files incl. Discovery counted separately below:
  29 top-level + 3 Discovery) + `src/fm/lean/Math/InformationTheory/*.lean` (7 files)
  = 39 files total, 13,642 lines.
- **This baseline is a SUBSET of Aleph, not the whole estate.** Every
  "not owned" claim below means *not owned in these 39 files*. An owner may
  exist elsewhere in Aleph (the estate is ~185k Lean files per MUSE-IR-001
  scoping); re-check before building. Name match = lead, not equivalence:
  several same-named notions below are *different* statements (flagged ⚠).
- Papers 010/110/130 manuscripts were **not** in the local tree (only
  `010_projection_obstruction/PO_MUSE004/` + `code/`); the residue analysis
  (§4) is therefore against the five finite fiber/report core topics named in
  the commission, not against manuscript claim text. Re-anchor once the
  ledger slice lands.
- Statements are quoted from source; `:=` bodies given for key definitions.
  Line numbers are local-file lines at cf80c893.

---

## 1. Focus owners

### 1.1 `Aleph/0.0.0.0.3.Obstruction.lean` (280 lines)
Imports: `Aleph.«0.0.0.0.2.Reports»`. Namespace: `Aleph.Obstruction`.
Universes `u v w x y`; `open Aleph.Report`.

Definitions (exact):
- `abbrev O {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) (a b : X) : Prop := pi a = pi b ∧ need a ≠ need b` (L47)
- `def CriterionO (compare : X → X → R) (judge : A → R → Prop) (criterion : A) (need : Demand X Q) (a b : X) : Prop := Relation.SameAt compare judge criterion a b ∧ need a ≠ need b` (L50)
- `def RelWitness (rr : Relation.On R) (rq : Relation.On Q) (pi : Report X R) (need : Demand X Q) : Relation.On X := fun a b => rr (pi a) (pi b) ∧ ¬ rq (need a) (need b)` (L62)
- `abbrev Factors (pi : Report X R) (need : Demand X Q) : Prop := ∃ d : R → Q, ∀ a, d (pi a) = need a` (L92) — **total decoder on all of R**, equation only on realized values.
- `def ReportKernel (pi : Report X R) : Setoid X where r := fun a b => pi a = pi b; iseqv := …` (L105)
- `abbrev RealizedReportFiber (pi : Report X R) := Quotient (ReportKernel pi)` (L114)
- `structure Cert (X R Q) where pi : Report X R; need : Demand X Q; a b : X; sameReport : pi a = pi b; diffNeed : need a ≠ need b` (L175)
- `abbrev ExistsPair (pi) (need) : Prop := ∃ a b, O pi need a b` (L196)
- `emptyReport : Report EmptyCarrier.Presentation Unit`, `emptyAnswer : Demand EmptyCarrier.Presentation EmptyCarrier.Presentation := id` (L236, L240)

Theorems (one line each):
- `O_iff_equality_criterion : O pi need a b ↔ CriterionO (fun x y => (pi x, pi y)) (fun _ pair => pair.1 = pair.2) () need a b`
- `relWitness_irrefl (refl : ∀ q, rq q q) : Relation.Irrefl (RelWitness rr rq pi need)`
- `relWitness_symm (rs : Relation.Symm rr) (qs : Relation.Symm rq) : Relation.Symm (RelWitness rr rq pi need)`
- `relWitness_blocks_decoder (h : RelWitness rr rq pi need a b) (decode : R → Q) (respects : ∀ r s, rr r s → rq (decode r) (decode s)) : ¬ ∀ x, decode (pi x) = need x`
- `relWitness_eq_iff : RelWitness Eq Eq pi need a b ↔ O pi need a b` (Iff.rfl)
- `criterionO_blocks_factors … (sound : ∀ a b, SameAt compare judge criterion a b → report a = report b) (h : CriterionO … a b) : ¬ Factors report need`
- `demand_descends_to_realized_fibers (pi) (need) (constantOnFibers : ∀ a b, pi a = pi b → need a = need b) : ∃ decode : RealizedReportFiber pi → Q, ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a`
- `realized_fiber_decode_iff : (∃ decode : RealizedReportFiber pi → Q, ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a) ↔ (∀ a b, pi a = pi b → need a = need b)` — **fiber constancy ⇔ decoder on realized quotient; no inhabitedness hypothesis.**
- `O_blocks_factors (h : O pi need a b) : ¬ Factors pi need`
- `O_irrefl : ¬ O pi need a a`; `O_symm : O pi need a b → O pi need b a`
- `subsingleton_source_no_obstruction [Subsingleton X] : ¬ O pi need a b`; `mark_source_no_obstruction` (same at Mark)
- `cert_is_O (c : Cert X R Q) : O c.pi c.need c.a c.b`; `cert_blocks : ¬ Factors c.pi c.need`; `subsingleton_source_no_cert [Subsingleton X] (c) : False`
- `cert_gives_exists : ExistsPair c.pi c.need` — **no converse** (`ExistsPair → Cert` would need choice; header says so explicitly).
- `cert_to_witnessed (c) : Relation.Witnessed X`; `occasionCert`, `occasion_obstruction : O pi keepCase .alpha .omega`
- `directed_not_obstruction_relation : ¬ ∃ R Q (report : Bool → R) (need : Bool → Q), ∀ a b, Relation.directed a b ↔ O report need a b`
- `empty_source_no_pair : ¬ ∃ a b, O emptyReport emptyAnswer a b`
- `empty_source_no_factors : ¬ Factors emptyReport emptyAnswer` — fiber constancy holds vacuously here, total decoder `Unit → Empty` does not exist. **The empty-source boundary case for Factors.**

Not here: `Factors ↔ fiber constancy` (only `O → ¬Factors` and the realized-quotient iff); any composition/monotonicity law for `Factors`; joint reports; refinement order on reports.

### 1.2 `Aleph/0.0.0.0.1.Relation.lean` (293) + `Aleph/0.0.0.0.2.Reports.lean` (89)
Imports: Relation ← `Aleph.«0.0.0.0.0.Mark»`; Reports ← Relation.
Namespaces: `Aleph.Relation`, `Aleph.Report`.

Relation definitions (exact):
- `abbrev On (X : Type u) : Type u := X → X → Prop`
- `def ofComparison (c : X → X → R) (s : R → Prop) : On X := fun a b => s (c a b)`
- `def SameAt (c : X → X → R) (judge : A → R → Prop) (criterion : A) (a b : X) : Prop := judge criterion (c a b)`
- `def Preserves (P : On X) (Q : On Y) (f : X → Y) : Prop := ∀ a b, P a b → Q (f a) (f b)`
- `def Reflects (P) (Q) (f) : Prop := ∀ a b, Q (f a) (f b) → P a b`
- `def CriterionRefines (judge : A → R → Prop) (strong weak : A) : Prop := ∀ result, judge strong result → judge weak result` (L60) — **strong = smaller acceptance set**.
- `def CriterionEquivalent judge left right : Prop := CriterionRefines judge left right ∧ CriterionRefines judge right left`
- `def infCriterion (P : I → R → Prop) : R → Prop := fun result => ∀ i, P i result` (L104) — intersection.
- `def supCriterion (P : I → R → Prop) : R → Prop := fun result => ∃ i, P i result` (L108) — union.
- `def Attainable (terms P : R → Prop) : Prop := ∃ result, terms result ∧ P result` (L153)
- `def Irrefl (r : On α) : Prop := ∀ x, ¬ r x x`; `def Symm (r : On α) : Prop := ∀ x y, r x y → r y x`
- `structure Witnessed (α) where r : On α; irrefl : Irrefl r; left right : α; holds : r left right`
- `def directed (x y : Bool) : Prop := x = false ∧ y = true`

Relation theorems:
- `sameAt_ofComparison : SameAt c judge criterion a b ↔ ofComparison c (judge criterion) a b` (Iff.rfl)
- `criterionRefines_refl`, `criterionRefines_trans` — preorder; **no antisymmetry** (only `criterionEquivalent_iff : CriterionEquivalent judge left right ↔ ∀ result, judge left result ↔ judge right result`).
- `criterion_disagreement_no_unindexed (accepted : judge left result) (refused : ¬ judge right result) : ¬ ∃ unindexed, (unindexed result ↔ judge left result) ∧ (unindexed result ↔ judge right result)`
- `sameAt_need_not_be_reflexive : ¬ ∀ a : Unit, SameAt (fun _ _ => false) (fun _ _ => False) () a a`
- `infCriterion_refines (P) (i) : CriterionRefines id (infCriterion P) (P i)`
- `refines_infCriterion (h : ∀ i, CriterionRefines id Q (P i)) : CriterionRefines id Q (infCriterion P)`
- `refines_supCriterion (P) (i) : CriterionRefines id (P i) (supCriterion P)`
- `supCriterion_refines (h : ∀ i, CriterionRefines id (P i) Q) : CriterionRefines id (supCriterion P) Q`
  → With order `≤ := CriterionRefines id` (inclusion of acceptance sets), inf = **greatest lower bound**, sup = **least upper bound**. Doc-comments ("greatest common lower bound" / "least common upper bound") are correct *for this order*. Empty family: `infCriterion` over `I = Empty` is `⊤` (accepts everything), `supCriterion` is `⊥`; the four universal-property theorems still hold vacuously.
- `criterion_bounds_need_not_be_represented : let P := fun (i b : Bool) => b = i; (¬ ∃ i, CriterionEquivalent id (P i) (infCriterion P)) ∧ (¬ ∃ i, CriterionEquivalent id (P i) (supCriterion P))` — bounds exist as predicates, need not be represented in the family.
- `criterionRefines_of_succ (step : ∀ n, CriterionRefines P (n+1) n) (hmn : m ≤ n) : CriterionRefines P n m`
- `no_attainable_common_lower_bound (h : ¬ Attainable terms (infCriterion P)) : ¬ ∃ Q, Attainable terms Q ∧ ∀ i, CriterionRefines id Q (P i)`
- `finite_nested_attains_infCriterion (candidates : List R) (step : ∀ n, CriterionRefines P (n+1) n) (stage : ∀ n, Attainable (· ∈ candidates) (P n)) : Attainable (· ∈ candidates) (infCriterion P)` — classical proof, no stopping bound; `candidates = []` makes `stage` unsatisfiable, so vacuous there.
- Mark/empty instances: `trivialOnMark_holds`, `irrefl_witness_ne`, `witnessed_endpoints_ne`, `subsingleton_irrefl_no_pair`, `mark_no_witnessed`, `empty_irrefl`, `empty_symm`, `directed_irrefl`, `directed_holds`.

Reports definitions (exact):
- `abbrev Admission (X R) := X → R`; `abbrev Report (X R) := Admission X R`; `abbrev Demand (X Q) := X → Q`
- `def SameByReport (report : Report X R) (judge : A → R → R → Prop) (criterion : A) (a b : X) : Prop := Relation.SameAt (fun x y => (report x, report y)) (fun k pair => judge k pair.1 pair.2) criterion a b` (L38)
- `inductive Occasion | alpha | omega`; `def pi : Report Occasion Mark.Presentation := fun _ => token`; `def keepCase : Demand Occasion Occasion := id`

Reports theorems:
- `sameByReport_eq : SameByReport report (fun _ x y => x = y) () a b ↔ report a = report b`
- `cases_distinct`, `report_identifies`, `pi_erases_occasion`, `report_eq_through_relation`
- `constant_demand_decodes (report : Report H R) (answer : A) : ∃ decode : R → A, ∀ h, decode (report h) = answer` — needs a supplied answer value (inhabitedness is explicit here).

### 1.3 `Aleph/0.2.1.0.0.Collision.lean` (92)
Imports: Obstruction. Namespace: `Aleph` (⚠ not `Aleph.Collision`).
- `abbrev Collision (report : H → R) (need : H → A) (a b : H) : Prop := Aleph.Obstruction.O report need a b` — definitional alias, no second equation.
- `instance instDecidableCollision [DecidableEq R] [DecidableEq A] : Decidable (Collision report need a b)`
- `collision_irrefl : Irrefl (Collision report need)`; `collision_symm`; `collision_ends_distinct : Collision … a b → a ≠ b`
- `collision_blocks_decoder (h : Collision report need a b) : ¬ Obstruction.Factors report need`
- `removal_needs_structure (g : R → R') (h : Collision report need a b) : Collision (fun x => g (report x)) need a b` — post-processing a report preserves collisions.
- `def NeedApart (need) (x y) : Prop := need x ≠ need y`; `needApart_irrefl`
- `def Push (r : H → H → Prop) (f : H → R) (u v : R) : Prop := ∃ a b, r a b ∧ f a = u ∧ f b = v`
- `push_irrefl_iff_no_collision : Irrefl (Push (NeedApart need) report) ↔ ∀ a b, ¬ Collision report need a b`

### 1.4 `Aleph/0.2.4.4.0.ReportFibers.lean` (593)
Imports: **none**. Namespace: `ReportFibers`.
⚠ Name is a lead only: this is a bag of **concrete finite Bool/Nat checks**
(choice-free archive/fiber-midpoint/joint-stop/memory/word examples), not a
general fiber theory. Representative owners:
- `def compatible / conflictScan / recallScan / recallSpec (rows : List (Nat × Nat)) : Bool`; `archive_keep`, `archive_conflict`, `recall_local` (concrete row lists).
- `def labelBounds / radiusOf / twiceOf (rows : List (Nat × Int)) …`; `small_fiber_width`, `forged_witness`, `fiber_band : fiberBand = true ∧ 1+6+36+216+1296 = 1555`.
- `structure Obs`, `inductive Scan | clear | outside | refusal | repeat`, `def scan / verify / prefixOk / atTick`; `product_ceiling : productOk = true ∧ 6*6 = 36`; `forged_stops` (concrete `stopA/stopBad/stopTied : List Obs` scan/verify values).
- `def oneStep / contractOk / agreesPrefix … : Bool`; `memory_reverse_ok`, `memory_swap_mismatch`, `two_state_band : … ∧ 4^5 = 1024`.
- `def applyWord / separated`; `short_later_action`, `word_order`, `empty_word_and_cycle`.
- `def validRow`, `def imageSplit (reports row : List Nat) : Bool`; `fiber_collision : imageSplit [0,0,1] [1,2,2] = true ∧ …` (4 concrete cases).
- `def rank6`, `longest_ranks`; `def edge3`, `pair_and_cycle`; `trace_collision`.
- `inductive HoldOut`, `def evalWindows`, `hold_cases`; `structure Step`, `def runMixed / capSteps`, `mixed_band : … ∧ 6*6*6 = 216`, `admission_bound : … ∧ 8*9 = 72`, `admission_split`.
- `def groundedRow`, `grounded_order` (3×3 Bool table + transitivity check by `List.all`).
No general statement about fibers, collisions, or stops is proved here.

### 1.5 `Aleph/0.2.4.9.0.InstitutionRecovery.lean` (90)
Imports: **none**. Namespace: `InstitutionalReasoning`.
- `def Image (C : X → Y) := Quot (fun x x' : X => C x = C x')` (L11) — realized image as `Quot`, ⚠ not syntactically `RealizedReportFiber` (Quotient of ReportKernel) nor ReportFiberDescent's subtype image; no bridge theorem in baseline.
- `def compress (C) (x : X) : Image C := Quot.mk _ x`
- `def FiberConstant (C : X → Y) (q : X → Z) : Prop := ∀ x x', C x = C x' → q x = q x'` (L17)
- `def Recoverable (C) (q) : Prop := ∃ d : Image C → Z, ∀ x, d (compress C x) = q x` (L21)
- `relative_non_identification (admitted) (J) (preserves : ∀ a b, admitted a b → J a = J b) (separates : J a ≠ J b) : ¬ admitted a b`
- `recoverable_iff_fiber_constant : Recoverable C q ↔ FiberConstant C q` — realized-image iff, no nonempty-codomain premise (header says so).
- `profile_fiber_constant_iff (C) (q : I → X → Z) : FiberConstant C (fun x i => q i x) ↔ ∀ i, FiberConstant C (q i)` — indexed profile demand.
- `profile_recoverable_iff : Recoverable C (fun x i => q i x) ↔ ∀ i, FiberConstant C (q i)`
- `side_recovery_iff (C) (side : X → S) (q) : Recoverable (fun x => (C x, side x)) q ↔ ∀ x x', C x = C x' → side x = side x' → q x = q x'` — **joint report `(C, side)` kernel condition, stated as recovery iff.**
- `distinct_answers_require_distinct_side_codes (recovers : Recoverable (fun x => (C x, side x)) q) (same_summary : C x = C x') (different_answer : q x ≠ q x') : side x ≠ side x'` — separation step only; header: "not the general cardinality bound".
- `joint_constraint_obstruction (hab : a = b) (hbc : b = c) (hca : c ≠ a) : False`; `joint_action_respects_each_constraint (joint : ∀ i, acceptable i a) (i) : acceptable i a` (trivial projections; ⚠ "joint" here ≠ joint report).

### 1.6 `Aleph/1.1.0.0.198.FiniteDistinction.lean` (840)
Imports: **none**. Namespace: `Wd2`.
Horizon relations for a deterministic observer (`observe`, `update`):
- `def related (observe update : Nat → Nat) (alphabet : List Nat) : Nat → Nat → Nat → Bool` (Bool, Nat-only); `related_refl/symm/trans/mono/stable`, `word_kernel_agreement : related … n s t = true ↔ ∀ w, WordInAlphabet alphabet w → w.length ≤ n → observe (runWord update s w) = observe (runWord update t w)`.
- `def PolyRelated (observe : State → Output) (update : State → Symbol → State) : Nat → State → State → Prop | 0, s, t => observe s = observe t | n+1, s, t => observe s = observe t ∧ ∀ σ, PolyRelated … n (update s σ) (update t σ)` (L205)
- `polyRelated_observe`, `polyRelated_mono`, `poly_word_kernel_agreement` (PolyRelated n ⇔ agreement on words of length ≤ n).
- Counting: `strict_refinement_count_lower_bound (b : Nat → Nat) (N) (hstrict : ∀ k < N, b k + 1 ≤ b (k+1)) : b 0 + N ≤ b N`; `stabilization_horizon_le_card_sub_b0 … : N ≤ cardS - b 0` (abstract count sequence, not tied to a concrete classCount here).
- Sharp chain: `sharpUpdate/sharpObserve`, `sharp_chain_exact_stabilization (m) (2 ≤ m) : (∀ k < m-2, related … k 0 1 = true) ∧ (∀ n ≥ m-2, related … n 0 1 = false)`.
- `def IsUpdateCongruence observe update : Prop := ∀ s t σ, observe s = observe t → observe (update s σ) = observe (update t σ)`; `isUpdateCongruence_iff_r1_eq_r0`, `r1_eq_r0_iff_forall_rn_eq_r0`, `forall_rn_eq_r0_iff_no_separating_word`, `no_escape_equivalence` (conjunction of the three iffs).
- `shortest_separating_word … (hin : related … n s t = true) (hout : related … (n+1) s t = false) : (agreement ≤ n) ∧ (∃ w, length = n+1 ∧ separates)`.
- `def reportTrace`; `factored_report_preserves_polyRelated / _related` (report factoring through observe/update preserves horizon agreement); `unfactored_report_splits_r0` (counterexample).
- `def RInfinity (observe) (update) (s t) : Prop := ∀ n, PolyRelated observe update n s t` (L661)
- `rInfinity_iff_word_kernel : RInfinity … s t ↔ ∀ w : List A, observe (polyRunWord update s w) = observe (polyRunWord update t w)`
- `rInfinity_coarsest_congruence : (∀ s t, RInfinity … s t → observe s = observe t) ∧ (∀ a s t, RInfinity … s t → RInfinity … (update s a) (update t a)) ∧ (∀ R, (∀ s t, R s t → observe s = observe t) → (∀ a s t, R s t → R (update s a) (update t a)) → ∀ s t, R s t → RInfinity … s t)` — **RInfinity contains every observation-preserving update congruence: greatest such relation by inclusion = coarsest partition. Direction word "coarsest" is correct partition-wise; it is a maximum, not minimum, in relation-inclusion order.**
- `stabilized_polyRelated_iff_rInfinity (hstab : ∀ s t, PolyRelated … N s t → PolyRelated … (N+1) s t) : PolyRelated … N s t ↔ RInfinity … s t`
- `def rInfinitySetoid`, `abbrev MinimalQuotient observe update := Quotient (rInfinitySetoid observe update)`, `minimalObserve`, `minimalUpdate`, `congruenceObserve`, `congruenceUpdate`, `comparisonMap`.
- `minimal_runWord`; `minimal_deterministic_quotient_factorization : (comparisonMap commutes with projections) ∧ (preserves observation) ∧ (intertwines updates) ∧ (surjective) ∧ (unique such map) ∧ (RInfinity on MinimalQuotient is diagonal: … → p = q)` — full universal property of the minimal quotient. ⚠ "Minimal" = fewest classes (coarsest congruence), not finest.

### 1.7 `Aleph/0.2.2.0.0.ObserverResolution.lean` (762)
Imports: **none**. Namespace: `Reasoning.ObserverResolution`. All Nat/List-based.
- `abbrev View := List Nat`; `def sepB (c : View) (i j) : Bool := (decide (i ∈ c)) != (decide (j ∈ c))`; `abbrev Evaluator := List View`; `def verdictB (E) (i j) : Bool := E.any (fun c => sepB c i j)`.
- `def sigList (Q : List (Nat → Nat)) (x) : List Nat := Q.map (fun q => q x)`; `def SigEq (Q) (x x') : Prop := ∀ q ∈ Q, q x = q x'`; `sigEq_iff_sigList`.
- `def pick (D : List Nat) (P : Nat → Bool) : Option Nat` + `pick_mem/pick_holds/pick_some_of_mem`.
- `def pQ (D) (Q) : Nat → Nat` (first representative in D with same signature); `pQ_spec : x ∈ D → pQ D Q x ∈ D ∧ sigList Q (pQ D Q x) = sigList Q x`; `pQ_exact : ∀ x ∈ D, ∀ x' ∈ D, (pQ D Q x = pQ D Q x' ↔ SigEq Q x x')`.
- `def memB / dedupL / classCount (D) (Q) : Nat`; `memB_iff`, `mem_dedupL`, `posOf_lt`, `posOf_inj`.
- `def encode (k) : List Nat → Nat`; `encode_lt : (∀ x ∈ l, x < k) → encode k l < k ^ l.length`; `encode_inj` (equal length + bounds).
- `abbrev Presentation := Nat → Nat`; `def viewQ (c) : Nat → Nat := fun x => if x ∈ c then 1 else 0`; `def questions (E) : List (Nat → Nat) := E.map viewQ`; `viewQ_eq_iff`, `sepB_eq_false_iff`, `verdictB_eq_false_iff`, `verdictB_false_iff_sigEq : verdictB E x y = false ↔ SigEq (questions E) x y`.
- `def Sharp (D) (E) (p : Presentation) : Prop := ∀ x ∈ D, ∀ y ∈ D, (verdictB E x y = false ↔ p x = p y)` (L276)
- `def sigCode (E) (x) : Nat := encode 2 (sigList (questions E) x)`; `sigCode_lt : sigCode E x < 2 ^ E.length`; `verdict_false_of_sigCode_eq`.
- Counting: `nodup_length_le : Nodup l → (∀ x ∈ l, x < B) → l.length ≤ B`; `pigeonhole (B) (f) (hf : ∀ p < B+1, f p < B) : ∃ p < B+1, ∃ q < B+1, p ≠ q ∧ f p = f q`; `resolution_ceiling (E) (f) : ∃ s t, s < 2^E.length + 1 ∧ t < 2^E.length + 1 ∧ s ≠ t ∧ verdictB E (f s) (f t) = false`; `not_sharp_of_many_fibers … : ¬ Sharp D E p` (2^m+1 pairwise p-distinct points in D defeat m views).
- Bit observer: `def bitView / bitObserver (D) (idx) (m)`; `bitObserver_kernel (hidx : ∀ x ∈ D, idx x < 2^m) : verdictB (bitObserver D idx m) x y = false ↔ idx x = idx y` (x y ∈ D); `bitObserver_sharp … : Sharp D (bitObserver D idx m) p` given `idx x = idx y ↔ p x = p y` on D. **m bits suffice iff class indices fit in 2^m — sufficiency direction owned here.**
- `def classList / fiberIdx (D) (p) (x) : Nat := posOf (sigList [p] x) (classList D p)`; `fiberIdx_lt : x ∈ D → fiberIdx D p x < classCount D [p]`; `fiberIdx_eq_iff : x ∈ D → y ∈ D → (fiberIdx D p x = fiberIdx D p y ↔ p x = p y)` — canonical relabeling preserving kernel on D.
- `def Consistent (D) (E) (p) : Prop := ∀ x ∈ D, ∀ y ∈ D, verdictB E x y = true → p x ≠ p y`; `actor_consistent : Consistent D E (pQ D (questions E))`.
- `def markOne (p) (x) : Nat → Nat := fun z => 2 * p z + (if z = x then 1 else 0)`; `markOne_eq : markOne p x a = markOne p x b → p a = p b`; `markOne_separates : x ≠ y → p x = p y → markOne p x x ≠ markOne p x y`; `markOne_consistent`.
- `observer_cannot_read_resolution (hx : x ∈ D) (hy : y ∈ D) (x ≠ y) (hv : verdictB E x y = false) : ∃ p₀ p₁, Consistent D E p₀ ∧ Consistent D E p₁ ∧ p₀ x = p₀ y ∧ p₁ x ≠ p₁ y` — one extra bit separates *this* pair while staying consistent; **not** a global one-bit recovery theorem.
- `sharp_fixes_partition : Sharp D E p → Sharp D E p' → ∀ x ∈ D, ∀ y ∈ D, (p x = p y ↔ p' x = p' y)`.
- `def sharpObserver (D) (p) (m) := bitObserver D (fiberIdx D p) m`; `sharpObserver_sharp (h : classCount D [p] ≤ 2^m) : Sharp D (sharpObserver D p m) p`.
- `fiberIdx_congr`, `sharpObserver_congr` (kernel-equal presentations give identical fiberIdx/sharpObserver on D).

### 1.8 `Aleph/0.1.5.0.0.ReportCapacity.lean` (328)
Imports: Obstruction. Namespace: `Aleph.ReportCapacity`.
- `structure ReportTask (X P Y) where rep : X → P; need : X → Y`
- `structure Obstruction (T : ReportTask X P Y) where x y : X; sameRep : T.rep x = T.rep y; diffNeed : T.need x ≠ T.need y` — ⚠ same name as namespace `Aleph.Obstruction`, different thing (a Cert-like structure without storing rep/need).
- `def Eliminable (T) : Prop := Aleph.Obstruction.Factors T.rep T.need`; `not_eliminable_of_obstruction (obs : Obstruction T) : ¬ Eliminable T`.
- `structure Stage (X) where glyphCount : Nat; Expr : Type v; rep : X → Expr`
- `structure LawfulLift (S S' : Stage X) where addedGlyphs; countLaw; glyphEmbed (inj); embed; retract; retract_iff; zeroCost_surj; forget; forget_rep : ∀ x, forget (S'.rep x) = S.rep x`
- `def Resolves (need) (S') : Prop := ∀ x y, S'.rep x = S'.rep y → need x = need y` — fiber constancy of stage report.
- `structure ExtensionClass … where Admissible : (S' : Stage X) → LawfulLift S S' → Prop`
- `inductive EvolutionStep S need C | eliminate … | minimalLift (k) (0 < k) … (minimal : ∀ S₀ l₀, Admissible → Resolves → k ≤ l₀.addedGlyphs) | stuck …` — minimality is a constructor field, not a proved existence theorem.
- `structure WitnessTower (X) where stage : Nat → Stage X; liftAt : ∀ n, LawfulLift (stage n) (stage (n+1))`
- `def HasCapacity (cap : Nat → Nat) (S) : Prop := ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code`
- `fin_pigeonhole : ∀ {n} (f : Fin (n+1) → Fin n), ∃ i j, i ≠ j ∧ f i = f j` (private findHit/shrinkVal machinery).
- `ch03_alone_no_demand : ∃ T : WitnessTower Unit, ∀ n, (T.liftAt n).addedGlyphs = 0`
- `empty_expr_no_lawful_lift_to_unit : let S0 : Stage Empty := { glyphCount := 0, Expr := Empty, rep := id }; let S1 : Stage Empty := { glyphCount := 1, Expr := Unit, rep := Empty.elim }; ¬ Nonempty (LawfulLift S0 S1)` (total `forget : Unit → Empty` impossible; header fences this as contract limitation, not cost bound).
- `ch03_counting_obstruction_at_stage {n} (S : Stage (Fin (n+1))) (hCnt : S.glyphCount = n) (hCap : HasCapacity id S) : (∃ _ : Obstruction (ReportTask.mk S.rep id), True) ∧ ¬ Eliminable … ∧ ¬ Resolves id S`
- `ch03MinimalCountingStep / ch03_counting_forces_minimal_lift (n) (repS : Fin (n+2) → Fin (n+1)) : let S : Stage (Fin (n+2)) := …; …` (one added glyph suffices and is forced in this counting instance).
- `def HaltsAtMostOne (R : Type) : Prop := ∀ x y : R, x = y`; `haltsAtMostOne_iff_subsingleton : HaltsAtMostOne R ↔ Subsingleton R`.
- `obstruction_iff_witness (rep) (need) : Nonempty (Obstruction (ReportTask.mk rep need)) ↔ Aleph.Obstruction.ExistsPair rep need` — bridge Cert-like structure ⇔ ExistsPair (Nonempty, so no choice needed).

### 1.9 `Aleph/0.2.1.3.0.FiniteReportWidth.lean` (251)
Imports: ReportCapacity, InstitutionRecovery. Namespaces: `Anomalon.Reports`, `Anomalon.Observations`, `Anomalon.FiniteReports`.
- `def FibreConstant (rep) (need) : Prop := InstitutionalReasoning.FiberConstant rep need` (alias)
- `def Decodes (rep) (need) (decode : P → Y) : Prop := ∀ x, decode (rep x) = need x`
- `def Factors (rep) (need) : Prop := Aleph.Obstruction.Factors rep need` (alias); `abbrev Task / Obstruction` aliases into ReportCapacity.
- `decodes_fibreConstant : Decodes rep need decode → FibreConstant rep need`
- `collision_blocks_decoder (same : rep x = rep y) (different : need x ≠ need y) : ¬ Factors rep need`; `obstruction_blocks_decoder`.
- `def FibreRel (rep) (x y) : Prop := rep x = rep y`; `abbrev FibreQuot (rep) := Quot (FibreRel rep)`; `def fibreMk`.
- `quotient_decoder_iff : FibreConstant rep need ↔ Factors (fibreMk rep) need` — note RHS is Factors *through the quotient map*, i.e. realized-image decoder again.
- `decoder_iff_of_section (select : P → X) (rightInverse : ∀ p, rep (select p) = p) : FibreConstant rep need ↔ Factors rep need` — **total-decoder iff under a supplied section (rep surjective with chosen right inverse); no choice, no inhabitedness needed because section supplies values everywhere.**
- `changed_result_requires_changed_support : Factors rep need → need x ≠ need y → rep x ≠ rep y`
- `constant_receipt_fails : ¬ Factors (fun _ : Bool => ()) id`; `complete_receipt_succeeds : Decodes id id id`.
- Observations: `def Collapsed (read : X → Test → Bool) (x y) : Prop := ∀ test, read x test = read y test`; `def Obstructed read demand x y := demand x y ∧ Collapsed read x y`; `def Quiescent read demand := ∀ x y, ¬ Obstructed read demand x y`; `collapsed_of_no_tests (noTests : ∀ _test : Test, False) : Collapsed read x y` (empty test type ⇒ everything collapsed); `obstruction_iff_demand`, `no_demand_quiescent`, `empty_observations_control`, `one_observation_separates`.
- `strict_decrease_budget (remaining : Nat → Nat) : ∀ k, (∀ t < k, remaining (t+1) < remaining t) → k + remaining k ≤ remaining 0`; `rounds_le_budget … : k ≤ B` (comment: `B = N*(N-1)/2` only if separately supplied — **pair-count bound not owned**).
- FiniteReports: `def Proper (edge) (report) : Prop := ∀ a b, edge a b → report a ≠ report b`; `def Faithful (edge) (report) : Prop := ∀ a b, edge a b → ∃ decode : R → Bool, decode (report a) = true ∧ decode (report b) = false` (per-edge decoder, no global Boolean decoder); `faithful_iff_proper [DecidableEq R] : Faithful edge report ↔ Proper edge report`.
- `def MinimumReportWidth (edge) (width) : Prop := (∃ report : X → Fin width, Faithful edge report) ∧ ∀ k (report : X → Fin k), Faithful edge report → width ≤ k` — counts labels, not glyphs/word length.
- `C5Edge` on `Fin 5`; `color3_proper : Proper C5Edge color3`; `c5_width_lower_bound : Proper C5Edge report → 3 ≤ k` for `report : Fin 5 → Fin k`; `c5_minimum_three : MinimumReportWidth C5Edge 3`.
- `OneEdge a b`; `colorOne_proper`; `single_edge_width_lower_bound : Proper (OneEdge a b) report → 2 ≤ k`; `single_edge_minimum_two [DecidableEq X] (a ≠ b) : MinimumReportWidth (OneEdge a b) 2`.
- `unaryCode_injective`; `c5_faithful_unary_words : Faithful C5Edge unaryC5Report`.

### 1.10 `Aleph/0.4.4.0.17.Compression.lean` (810)
Imports: `Aleph.«0.0.2.3.1.PrimitiveCore»` (⚠ import is for filing; content is self-contained Nat/List signature theory, largely duplicated in RelativeCompression §2.7).
Namespace: `Compression`. Domain is always `D : List Nat`, presentations `Nat → Nat`.
- `def sigList / SigEq` as in ObserverResolution (same statements, separate namespace ⚠); `sigEq_iff_sigList`.
- `def Adequate (D) (Q) (p) : Prop := ∀ x ∈ D, ∀ x' ∈ D, p x = p x' → SigEq Q x x'` — ⚠ different `Adequate` from TransformationDescent's.
- `def FiberConstant (D) (p q) : Prop := ∀ x ∈ D, ∀ x' ∈ D, p x = p x' → q x = q x'` — ⚠ D-restricted, Nat-only; not InstitutionRecovery's.
- `def FactorsOn (D) (p q) : Prop := ∃ g : Nat → Nat, ∀ x ∈ D, g (p x) = q x` — total g, equation on D only.
- `factors_iff_fiberConstant : FactorsOn D p q ↔ FiberConstant D p q` — constructive via `pick` + default `0` (Nat inhabited + decidable equality on finite D is what makes the total decoder work; contrast §4.2).
- `factor_unique_on_image … : ∀ x ∈ D, g (p x) = g' (p x)`; `factor_not_unique_off_image : ∃ D p q g g', (∀ x ∈ D, g (p x) = q x) ∧ (∀ x ∈ D, g' (p x) = q x) ∧ g ≠ g'` (witness D=[0], g' differs at 5).
- `def pQ` (same as ObserverResolution ⚠ duplicate); `pQ_spec`, `pQ_exact`, `pQ_adequate : Adequate D Q (pQ D Q)`.
- `pQ_coarsest (hp : Adequate D Q p) : FactorsOn D p (pQ D Q)` — **pQ factors through every adequate p; kernel(p) ⊆ kernel(pQ) on D, so pQ is coarsest adequate. Direction correct.** Header fences: "the sense — and the only sense claimed".
- `pQ_unique_on_image`; `sigEq_decompose`; `exists_separator_of_not_sigEq : ¬ SigEq Q x x' → ∃ q ∈ Q, q x ≠ q x'`.
- `descent_witness (hx : x ∈ D) (hx' : x' ∈ D) (hp : p x = p x') (hne : ¬ SigEq Q x x') : ∃ q ∈ Q, q x ≠ q x' ∧ ¬ FiberConstant D p q`.
- `enlarge_refines (hsub : ∀ q ∈ Q, q ∈ Q') : SigEq Q' x x' → SigEq Q x x'` — bigger family, finer agreement.
- `def SplitsAt (D) (Q Q') (x) : Prop := ∃ x' ∈ D, SigEq Q x x' ∧ ¬ SigEq Q' x x'`; `splits_iff_new_separator`.
- `absolute_adequacy_iff_injective : (∀ Q, Adequate D Q p) ↔ (∀ x ∈ D, ∀ x' ∈ D, p x = p x' → x = x')`.
- `dup_no_refine : SigEq (Q ++ Q) x x' ↔ SigEq Q x x'`; `postcompose_no_refine (f : List Nat → Nat) : SigEq (Q ++ [fun z => f (sigList Q z)]) x x' ↔ SigEq Q x x'` — derived questions add no refinement.
- `refine_requires_separator : SplitsAt D Q Q' x → ∃ q' ∈ Q', ¬ ∃ f, ∀ z, q' z = f (sigList Q z)`.
- `refinement_not_unique`, `refinement_tie` (two enlargements splitting x, incomparable kernels, equal length in tie version).
- Counting: `def classCount (D) (Q) : Nat := (dedupL (D.map (sigList Q))).length`; `count_le_of_determines`, `count_lt_of_split`, `refine_bounded : classCount D Q ≤ D.length`, `classCount_pos (D ≠ []) : 1 ≤ classCount D Q` (empty D ⇒ count 0, hypothesis needed), `strict_split_increases (hsub) (hx : x ∈ D) (hs : SplitsAt D Q Q' x) : classCount D Q < classCount D Q'`.
- `def StrictRefine (D) (Q Q') : Prop := (∀ q ∈ Q, q ∈ Q') ∧ ∃ x ∈ D, SplitsAt D Q Q' x`; `def StrictChain`; `chain_count : StrictChain D (Q :: t) → classCount D Q + t.length ≤ D.length`; `chain_bounded (D ≠ []) : StrictChain D L → L.length ≤ D.length`; `strict_steps_lt`.

### 1.11 Discovery (3 files, byte-exact at cf80c893)

#### `Aleph/Discovery/TransformationDescent.lean` (250)
Imports: Obstruction, InstitutionRecovery, FiniteDistinction.
Namespace: `Aleph.Discovery.TransformationDescent`. `open InstitutionalReasoning`.
- `abbrev O := @Aleph.Obstruction.O`
- `abbrev Descends {X R : Type} (p : X → R) (t : X → X) := Aleph.Obstruction.Factors p (p ∘ t)` — total induced map `R → R`.
- `abbrev Adequate (p) (t) := FiberConstant p (p ∘ t)` — i.e. `∀ x y, p x = p y → p (t x) = p (t y)`. ⚠ Third distinct `Adequate`.
- `def FamilyAdequate (p) (Tfam : (X → X) → Prop) : Prop := ∀ t, Tfam t → Adequate p t`
- `def BehavioralEquiv (p) (Tfam) (a b) : Prop := ∀ t, Tfam t → p (t a) = p (t b)`
- `obstruction_blocks_descent (h : O p (fun x => p (t x)) a b) : ¬ Descends p t`
- `descends_implies_adequate : Descends p t → Adequate p t` — **converse NOT stated here** (needs inhabited R / section / realized quotient; see `adequate_iff_quotient` and ObservationalAdequacy `induced_transition_exists_on_image` for finite case).
- `behavioralEquiv_refines_base (hid : Tfam id) : BehavioralEquiv p Tfam a b → p a = p b`
- `behavioralEquiv_adequate (hcomp : ∀ t1 t2, Tfam t1 → Tfam t2 → Tfam (fun x => t1 (t2 x))) : ∀ t, Tfam t → ∀ a b, BehavioralEquiv p Tfam a b → BehavioralEquiv p Tfam (t a) (t b)`
- `behavioralEquiv_coarsest (href : ∀ a b, rho a = rho b → p a = p b) (hadeq : ∀ t, Tfam t → Adequate rho t) : ∀ a b, rho a = rho b → BehavioralEquiv p Tfam a b` — any adequate refinement's kernel ⊆ BehavioralEquiv; **BehavioralEquiv is the coarsest adequate relation refining p. Direction correct.**
- `def behavioralProfile (p) (family) (x) : {t // family t} → R := fun t => p (t.val x)` — profile/joint report over transformation family.
- `profile_eq_iff : behavioralProfile p family x = behavioralProfile p family y ↔ BehavioralEquiv p family x y`
- `profile_adequate (comp : ∀ f g, family f → family g → family (f ∘ g)) : FamilyAdequate (behavioralProfile p family) family`
- `profile_recoverable_from_adequate (refines : FiberConstant q p) (adequate : FamilyAdequate q family) : Recoverable q (behavioralProfile p family)` — realized-image recovery of profile from any adequate refinement.
- `profile_recovers_base (identity : family id) : Factors (behavioralProfile p family) p`
- `def quotientStep (p) (t) (h : Adequate p t) : Image p → Image p`; `quotientStep_unique`; `adequate_iff_quotient : Adequate p t ↔ ∃ f : Image p → Image p, ∀ x, f (compress p x) = compress p (t x)` — realized-image induced map iff, no inhabitedness.
- `def iter (T) : Nat → X → X | 0, x => x | n+1, x => iter T n (T x)`; `def IterFamily (T) (f) := ∃ n, f = iter T n`; `def WordContextFamily (f) := ∃ l r, f = fun w => l ++ w ++ r`; `iterFamily_has_id`, `iter_add`, `iterFamily_comp`.
- `wordContext_id/comp`.
- `word_behavior_iff : BehavioralEquiv p (fun f => ∃ w, f = fun z => Wd2.polyRunWord u z w) x y ↔ Wd2.RInfinity p u x y` — bridge Discovery ⇔ FiniteDistinction.
- `projected_commutes / projected_comp` (section `i : R → X`, `∀ r, p (i r) = r`, Adequate ⇒ projected dynamics composes correctly).
- `representative_counterexample` (Prod.swap: representative-level iteration identity holds while `O Prod.fst …` obstructs descent).
- `bounded_rank_stabilizes (rank) (bound) (stable) [DecidablePred stable] (bounded : ∀ n, rank n ≤ bound) (increases : ∀ n, ¬ stable n → rank n < rank (n+1)) : ∃ n ≤ bound - rank 0, stable n`
- `stable_iterate_least (le) (trans) (refl) (step) (inflates : ∀ x, le x (step x)) (mono) (start) (n) : le start (iter step n start) ∧ ∀ y, le start y → step y = y → le (iter step n start) y` — ⚠ **name overclaims**: for arbitrary n, `iter step n start` need not be a fixed point, so this is "below every fixed point above start", not "least fixed point", absent a stability hypothesis `step (iter …) = iter …`.
- `successor_has_no_stable_stage : iter Nat.succ (n+1) 0 ≠ iter Nat.succ n 0`; `nonmonotone_fixed_point_counterexample`.

#### `Aleph/Discovery/ObservationalAdequacy.lean` (572)
Imports: TransformationDescent. Namespace: `Aleph.Discovery.ObservationalAdequacy`.
Aliases `O`, `Factors`, `InducedTransition := Descends`, `TAdequate := Adequate`, `iter`.
- `induced_iff_factors : InducedTransition pi T ↔ Factors pi (fun x => pi (T x))` (definitional)
- `obstruction_blocks_induced`, `induced_implies_adequate`
- `adequate_no_obstruction : TAdequate pi T ↔ ∀ a b, ¬ O pi (fun x => pi (T x)) a b` (+ decidable variant, same statement)
- `induced_unique_on_image (h1 : ∀ x, Tbar1 (pi x) = pi (T x)) (h2 : …) : ∀ x, Tbar1 (pi x) = Tbar2 (pi x)` — uniqueness only on image.
- `def piN (pi) (T) : Nat → X → List R | 0, x => [pi x] | n+1, x => pi x :: piN pi T n (T x)` — horizon-(n+1) report list.
- `piN_succ_iff`, `piN_refines_base : piN pi T n a = piN pi T n b → pi a = pi b`, `piN_monotone : piN … (n+1) a = piN … (n+1) b → piN … n a = piN … n b`, `piN_eq_iff_iter : piN pi T n a = piN pi T n b ↔ ∀ k ≤ n, pi (iter T k a) = pi (iter T k b)`.
- `coarsest_adequate_refinement (href : ∀ a b, rho a = rho b → pi a = pi b) (hadeq : TAdequate rho T) : ∀ n a b, rho a = rho b → piN pi T n a = piN pi T n b` — ⚠ finite-n piN is **not** claimed adequate; name reads as if piN were the coarsest adequate refinement, statement only says every adequate refinement refines every piN. Adequacy arrives at stabilization:
- `stabilization_implies_adequate (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n+1) a = piN pi T (n+1) b) : TAdequate (piN pi T n) T`; `stabilization_all_steps`.
- Concrete Fin 3 example: `ex_depth0_obstruction`, `ex_depth0_not_induced`, `ex_depth1_stabilizes`, `ex_depth1_adequate`, `stabilization_bound_sharp`.
- Finite counting: `def dedupList / classCount {m} (f : Fin m → α) : Nat`; `classCount_le_card : classCount f ≤ m`; `strict_refinement_increases_classes (href : ∀ x y, g x = g y → f x = f y) (hstrict : ∃ a b, f a = f b ∧ g a ≠ g b) : classCount f < classCount g`; `finite_stabilization_bound (pi : Fin m → R) (T) : ∃ k ≤ m - classCount (piN pi T 0), ∀ a b, piN pi T k a = piN pi T k b → piN pi T (k+1) a = piN pi T (k+1) b`.
- `stabilized_eq_future_equivalence (hstab) : piN pi T n a = piN pi T n b ↔ ∀ k, pi (iter T k a) = pi (iter T k b)`
- `stabilized_coarsest_adequate (hstab) : (∀ a b, piN … n a = piN … n b → pi a = pi b) ∧ TAdequate (piN pi T n) T ∧ (∀ rho, (∀ a b, rho a = rho b → pi a = pi b) → TAdequate rho T → ∀ a b, rho a = rho b → piN pi T n a = piN pi T n b)` — full coarsest-adequate universal property at stabilization. Direction correct.
- `induced_transition_exists_on_image {m} [DecidableEq R] (pi : Fin m → R) (T) (had : TAdequate pi T) : InducedTransition pi T` — finite source + decidable R: Adequate ⇒ total Descends (default value available from finite enumeration; contrast empty-source failure).
- `stabilized_eq_behavioralEquiv (stable) : piN pi T n a = piN pi T n b ↔ BehavioralEquiv pi (IterFamily T) a b`.

#### `Aleph/Discovery/PartitionAppendObstruction.lean` (107)
Imports: TransformationDescent, `Aleph.«0.8.1.0.7.LastLiteralAppend»`.
Namespace: `Aleph.FiniteReport.IR` (⚠ Discovery file living in IR namespace).
- `abbrev partitionWord (w : List Nat) := (normalizeColumn w).word`
- `partition_length : (partitionWord w).length = w.length`
- `partition_eq_iff_literal (hi : i < w.length) (hj : j < w.length) : (partitionWord w)[i] = (partitionWord w)[j] ↔ w[i] = w[j]`
- `append_observations_eq_iff : (partitionWord u = partitionWord v ∧ ∀ a, partitionWord (u ++ [a]) = partitionWord (v ++ [a])) ↔ u = v`
- `word_context_equiv_iff : BehavioralEquiv partitionWord WordContextFamily u v ↔ u = v`
- `adequate_partition_refinement_injective (refines : ∀ u v, report u = report v → partitionWord u = partitionWord v) (append : ∀ a, Adequate report (· ++ [a])) (eq : report u = report v) : u = v`
- `partition_append_obstruction : O partitionWord (fun w => partitionWord (w ++ [7])) [7] [8]`; `partition_prepend_obstruction`; `no_partition_append_decoder : ¬ Descends partitionWord (· ++ [7])`; `no_partition_prepend_decoder`.

---

## 2. Remaining baseline files (compact)

### 2.1 `Aleph/0.0.0.0.0.Mark.lean` (77) — no imports
Namespaces `Aleph.EmptyCarrier` (`abbrev Presentation : Type := Empty`), `Aleph.Mark` (`abbrev Presentation : Type := Unit`, `def token`).
`nothing_required`, `no_witness : ¬ ∃ a b, r a b` (empty), `no_report_in_empty_expr : ¬ ∃ (_rep : Unit → Empty), True`, `empty_list_holds_no_report`, `token_unique : ∀ a b : Presentation, a = b`, `no_two_cases`, `presentation_not_empty_carrier : Mark.Presentation ≠ EmptyCarrier.Presentation`. Singleton/empty boundary owners.

### 2.2 Difference cluster
- `0.0.1.1.0.BooleanDifference.lean` (110; ← Relation; `Aleph.BooleanDifference`): `def S2 : Bool → Bool → Prop` (x ≠ y form), `counterpart`, `difference`; `S2_irrefl/symm`, `difference_correct : difference x y = true ↔ S2 x y`, `counterpart_ne/involution`, rung_* restatements, `empty_carrier_has_no_rung`.
- `0.0.2.1.0.PrimitiveDifference.lean` (192; ← BooleanDifference, Collision; `OmegaCodex.PrimitiveDifference`): aliases `Irrefl`, `S2`, `difference`, `Push` (⚠ Push here vs Collision.Push — same formula, separate abbrev); `irrefl_iff_soundness`, `local_pair_does_not_force_irrefl`, `counterpart_characterization : S2 x y ↔ y = counterpart x`, `counterpart_unique`, `identified_witness_violates_irrefl : r a b → c a = c b → ¬ Irrefl (Push r c)`, `reject_iff_identifies`, Register/recordRefusal concrete refusal flag.
- `0.0.2.3.0.PrimDiff.lean` (557; no imports; `PrimDiff`): standalone `Irrefl/Sym/Transpose`, `D2/D2rev/S2` on Bool, `Push`, `CollapseCollision`, `FidelityObstruction`, `Clos/Irred`; classifications `bool_irrefl_witness_classification`, `bool_irrefl_nonempty_classification : … → r = D2 ∨ r = D2rev ∨ r = S2`, `collision_not_irrefl`, `orientation_data_invisible_to_collapse`, `irred_antitone`, `merger_erases`. ⚠ Third copy of S2/Push/Irrefl notions.
- `0.0.2.3.1.PrimitiveCore.lean` (973; ← PrimDiff; `PrimitiveCore`): `structure Setting`, predicates `W A Bs Bc Bl C D E F`, `Cotrans/Located/Classifier`; implication matrix over concrete settings (`imp_*`, `nimp_*`, `matrixCells`, `classical_matrix_tally : … = 17 ∧ … = 4 ∧ … = 51`). No report/fiber content beyond difference logic.

### 2.3 `Aleph/0.0.2.1.1.ZeroEquivalence.lean` (615)
Imports: Obstruction, PrimitiveDifference. Namespace: `OmegaCodex.ZeroEquivalence`.
Key general owners (setoid descent):
- `structure Kernel (α β) where δ : α → α → β; Zero : β → Prop; zero_refl : ∀ x, Zero (δ x x); zero_symm : ∀ x y, Zero (δ x y) → Zero (δ y x); zero_trans : ∀ x y z, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)`; `def ZeroRel (K) (x y) : Prop := K.Zero (K.δ x y)`; `def zeroSetoid (K) : Setoid α`; `def ResidualQuotient (K) := Quotient (zeroSetoid K)`; `def classOf`; `def Nonzero (K) (x y) : Prop := ¬ ZeroRel K x y`.
- `zeroRel_equivalence`, `nonzero_irrefl/symm/implies_ne`, `classOf_eq_iff_zeroRel`, `nonzero_iff_classes_ne`, `exists_nonzero_iff_distinct_classes`, `quotient_subsingleton_iff : Subsingleton (ResidualQuotient K) ↔ ∀ x y, ZeroRel K x y`.
- `def UnaryCongruent (S : Setoid α) (φ : α → γ) : Prop := ∀ x y, S.r x y → φ x = φ y`; `def UnaryDescends (S) (φ) : Prop := ∃ F : Quotient S → γ, ∀ x, F (Quotient.mk S x) = φ x`; `unaryFactor`, `unary_descends_iff : UnaryDescends S φ ↔ UnaryCongruent S φ`, `unaryFactor_unique`, `unary_no_factor_of_witness`.
- Binary versions: `BinaryCongruent/BinaryDescends/binaryFactor/binary_descends_iff/binaryFactor_unique/binary_no_factor_of_witness`.
- `def ZeroStatusDescends (K) (S) : Prop := BinaryDescends S (ZeroRel K)`; `def RefinesZero (K) (S) : Prop := ∀ x y, S.r x y → ZeroRel K x y`; `zero_status_descends_iff_refines`, `zero_status_descends_own`.
- `def DeltaCongruent (K)`; `deltaFactor_exists_iff_deltaCongruent : BinaryDescends (zeroSetoid K) K.δ ↔ DeltaCongruent K`.
- `pair_descends_iff : UnaryDescends S (fun x => (φ x, ψ x)) ↔ UnaryDescends S φ ∧ UnaryDescends S ψ` — joint demand descent splits.
- `localGreenGlobalRed_pair_obstruction`; `def fromSetoid (S) : Kernel α Prop`; `forget_reconstruct_zeroRel`; fixtures `constantAllZero/nonconstantAllZero/binary/rich` with `same_zeroRel_different_descent` (same ZeroRel, different exact-δ descent — zero-status ≠ exact value).
- Empty/singleton: `emptyKernel/singletonKernel`, `empty_quotient : Subsingleton (ResidualQuotient emptyKernel) ∧ ¬ Nonempty …`, `singleton_quotient : Nonempty … ∧ Subsingleton …`, exact-descent holds in both.
- `def relabel (K) (f : γ → α) : Kernel γ β`; `relabel_zeroRel/nonzero`, quotient maps + inverse theorems, `relabel_exact_descends_iff`, `relabel_unary_descends_iff` (bijective relabeling).
- Bridges: `quotient_obstruction_iff (S) (f) (a b) : O (Quotient.mk S) f a b ↔ S.r a b ∧ f a ≠ f b`; `quotient_factors_iff : Factors (Quotient.mk S) f ↔ UnaryCongruent S f`; `relWitness_iff_quotient_obstruction`.
- `static_kernel_does_not_determine_terminal` (NoSuccessor/halted vs identityStep).

### 2.4 `Aleph/0.2.4.0.6.Observation.lean` (139)
Imports: ZeroEquivalence. Namespace: `OmegaCodexEschaton.Observation`.
- `structure Observer (X R) where delta : X → X → R; Zero : R → Prop; zero_refl; zero_symm; zero_trans` — ⚠ third `Observer` (cf. ObserverHierarchy, PricedObservation Instance).
- `def ZeroRel (O) (x y) := O.Zero (O.delta x y)`; `def obsSetoid`; `Observer.toKernel`; `obsSetoid_eq_zeroSetoid` (rfl).
- `def ObsQuotient (O) := Quotient (obsSetoid O)`; `def project`; `def ClassConstant (O) (f) : Prop := ∀ x y, ZeroRel O x y → f x = f y`; `def descend`; `descend_project`; `descends_iff : (∃ F : ObsQuotient O → Y, ∀ x, F (project O x) = f x) ↔ ClassConstant O f`; `factor_unique`.
- `def kernelObs (view : X → R) : Observer X (R × R)` (delta = pair, Zero = fst = snd); `kernel_zeroRel : ZeroRel (kernelObs view) x y ↔ view x = view y` (Iff.rfl) — report-as-observer embedding.
- Indexed joint: `def SameProfile (observe : ∀ i, X → V i) (a b) : Prop := ∀ i, observe i a = observe i b`; `def profileObs (observe) : Observer X Prop`; `task_descent_iff : (∃ F : ObsQuotient (profileObs observe) → A, ∀ x, F (project _ x) = task x) ↔ ∀ x y, SameProfile observe x y → task x = task y`; `task_descent_unique`; `collapsed_quotient_barrier`. **Joint-profile kernel = intersection, as a relation; no profile *report function* universal property stated here** (behavioralProfile in Discovery is the function version for transformation families).

### 2.5 Finite-report IR cluster
- `0.2.2.0.1.FiniteReportNormalForm.lean` (62; ← ObserverResolution; `Aleph.FiniteReport`): `def SameKernelOn (D) (p q) : Prop`; `def canonicalLabels (D) (p) : List Nat`; `canonicalLabels_kernel`, `canonicalLabels_eq_iff : canonicalLabels D p = canonicalLabels D q ↔ SameKernelOn D p q`, `canonicalLabels_idempotent`, `question_labels_kernel`, `observer_does_not_fix_labels`.
- `0.8.1.0.0.FiniteReportIR.lean` (106; ← FiniteReportNormalForm; `Aleph.FiniteReport.IR`): `abbrev Rows`, `domain/read/consistent/labels/check`; `check_exact`, `read_row`, `check_sound : check rows certificate = true → certificate.length = rows.length ∧ ∀ i j, certificate[i]? = certificate[j]? ↔ rows[i].2 = rows[j].2`; `normalizedRows` consistent/idempotent.
- `0.8.1.0.1.FiniteReportReadouts.lean` (88; ← FiniteReportIR, Obstruction, RelativeCompression; `Aleph.FiniteReport`): `canonical_obstruction_iff (hx : x ∈ D) (hy : y ∈ D) : O (fiberIdx D p) need x y ↔ O p need x y`; `canonical_factors_iff : FactorsOn D (fiberIdx D p) need ↔ FactorsOn D p need`; `canonical_readout_iff : (∃ d : Nat → A, ∀ x ∈ D, d (fiberIdx D p x) = need x) ↔ ∃ d : Nat → A, ∀ x ∈ D, d (p x) = need x` (arbitrary A, no default — via mutual translation, not choice); `canonical_adequate_iff`; `accepted_row_obstruction_iff`; `successor_zero_status_and_exact`; `same_word_has_no_shared_value_decoder`.
- `0.8.1.0.2.LastLiteralReport.lean` (262; ← FiniteReportIR; IR ns): `def FactorsOn` (⚠ duplicate of Compression's, Nat/D form), `structure LLR/BoundLLR`, `llrOfPresentation/llrOfRows/llrCheck`, `llr_classifies_pointwise`, `llrCheck_exact`, `llr_reconstructs_row`, replay/holdout concrete checks.
- `0.8.1.0.3.LastLiteralReportLaws.lean` (685; ← LastLiteralReport): `decode`, `llrCheck_iff_canonical`, `accepted_unique` (accepted certificate unique), dictionary/word laws, `reject_other_numbering/swapped_literals`.
- `0.8.1.0.4.LastLiteralReportReadout.lean` (92; ← Laws, Readouts, Compression; `Aleph.FiniteReport`): `ir_factorsOn_compression : IR.FactorsOn D p q ↔ Compression.FactorsOn D p q` (Iff.rfl), `ir_factorsOn_relative : IR.FactorsOn D p q ↔ RelativeCompression.FactorsOn D p q` (Iff.rfl), `accepted_llr_obstruction_iff/factors_iff/readout_iff/adequate_iff`, `empty_decode_is_not_total_empty_decoder : llrCheck [] ⟨[],[]⟩ = true ∧ decode [] [] = some [] ∧ ¬ Factors emptyReport emptyAnswer`.
- `0.8.1.0.5.LastLiteralCanonical.lean` (243; ← Laws): `lastOccurrences`, `normalizeColumn_dict/read/word`, `structuralCheck_exact`, `boundLLRCheck_unique_input`.
- `0.8.1.0.7.LastLiteralAppend.lean` (118; ← Canonical): `combine`, `combine_normalizeColumn/reconstructs/assoc`, `combineChecked_spec` + reject/accept concrete cases. (Discovery PartitionAppendObstruction imports this.)

### 2.6 Mirror / Retention / Torsor
- `1.2.0.0.34.MirrorNonIdentification.lean` (188; ← PrimitiveDifference; `OmegaCodex.MirrorNonIdentification`): two-model fixture; `mirror_non_identification`, `presentation_difference_does_not_descend`; local `def Decodes / FiberConstant` (⚠ model-specific: `FiberConstant o` unary, about identityAnswer); `decoding_requires_fiber_constancy`, `fiber_constant_iff_separates`, `decodes_iff_fiber_constant [DecidableEq X] (o : Model → X) : Decodes o ↔ FiberConstant o`; `def enhanced (extra) (m) := (observe m, extra m)`; `extra_observation_completion : Decodes (enhanced extra) ↔ extra .oneReferent ≠ extra .twoReferents`; `constant_extra_fails`; `target_bit_extra_suffices : Decodes (enhanced identityAnswer)` — one bit suffices *for this two-model task*; not a general stop-bit theorem.
- `1.2.0.0.43.RetentionAndRefusal.lean` (596; ← TorsorAndOperations, ZeroEquivalence): RMode/RState refusal dynamics, four-conditions characterization, counts = 16 / 4. ⚠ `def FactorsOn {α β γ} (D : List α) (p : α → β) (q : α → γ) : Prop := ∀ x ∈ D, ∀ y ∈ D, p x = p y → q x = q y` (L346) — **this "FactorsOn" is fiber constancy, not existence of a decoder.** Name ≠ Compression/RelativeCompression FactorsOn. Do not cite as factorization owner.
- `1.2.0.0.47.TorsorAndOperations.lean` (566; ← PrimitiveDifference, Mirror): Bool relation automorphisms (`D2_automorphism_trivial`, `S2_automorphism_iff`), C2 group, `singleton_action_trivial`, collapse homomorphisms. No fiber/report core.

### 2.7 Math/InformationTheory (7 files)
- `ReportFiberDescent.lean` (45; import Std; `ReportFiberDescent`):
  `abbrev Image (report : X → R) := {r : R // ∃ x, report x = r}` (⚠ subtype image, third realized-image presentation); `def lifted`; `def ConstantOnFibers (r) (d) := ∀ x y, r x = r y → d x = d y` (⚠ = FiberConstant, new name);
  `unique_decoder_iff : (∃ decoder : Image report → D, (∀ x, decoder (lifted report x) = decision x) ∧ ∀ other, (∀ x, other (lifted report x) = decision x) → other = decoder) ↔ ConstantOnFibers report decision` — **existence + uniqueness on realized image, classical proof**;
  `postprocess_obstruction (same : r x = r y) (different : d x ≠ d y) : ¬ ConstantOnFibers (p ∘ r) d`;
  `joint_report_sufficient : ConstantOnFibers (fun x => (r x, d x)) d` — joint with the demand itself; trivial sufficiency, no universal property;
  `lost_bit_obstruction : ¬ ConstantOnFibers (fun _ : Bool => ()) (fun b : Bool => b)`.
- `ObserverHierarchy.lean` (172; no imports; `HigherOrderDiagonalization`):
  `ScaleRegime` (depth + token list), `Iso` (equal depth + equal canonSeq), `prefixK`, `structure Observer (k) where resolutionDepth ≤ k; evalSignature; h_bound : ∀ s, evalSignature s < 2^resolutionDepth` (⚠ fourth Observer), `eval`, `eval_lt_capacity : eval O r < 2^k`, `eval_respects_iso`, `ObserverEquiv`, `observer_equiv_equivalence`, `observer_equiv_coarsening : Iso r1 r2 → ObserverEquiv O r1 r2` (⚠ doc says "strict coarsening"; statement has no strictness/separation conjunct), `composeHigherOrder`, `compose_higher_order_respects_iso`. Flip/canon sequence lemmas. No pigeonhole/collision conclusion.
- `SeparationCapacity.lean` (152; import `ObserverHierarchy` ⚠ bare module name; same ns):
  `natToBits/bitsToNat` inverse + injectivity below 2^len; `testRegime`, `testRegime_pairwise_non_isomorphic (i j < 2^(k+1)) (i ≠ j) : ¬ Iso (testRegime k i) (testRegime k j)`; `def capacity (k) := 2^k`; `def testFamilySize (k) := 2^(k+1)`; `test_family_size_gt_capacity`; `def capacityGap (k d) := if d > k+1 then 2^(d-1) - capacity k else 0`; gap positivity/lower-bound/exact-at-k+2 arithmetic. ⚠ **No theorem connects capacity to an observer collision** (no pigeonhole application); counting owner is ObserverResolution/ReportCapacity, not this file.
- `ObserverPairs.lean` (86; ← Observation; `OmegaCodexEschaton.ObserverPairs`):
  `descendMod_exists_iff`, `pair_descend_exists_iff : UnaryDescends (obsSetoid O) (fun x => (f x, g x)) ↔ UnaryDescends … f ∧ UnaryDescends … g`, `view_descends_pair_blocked`, `def DeltaConstant (O)`, `cross_delta_iff : BinaryDescends (obsSetoid O) P.delta ↔ BinaryCongruent (obsSetoid O) P.delta`, `deltaDescendMod_exists_iff`, `collapseAllObs` fixtures (`collapse_no_delta`, `collapse_no_identity`, `own_does_not_imply_cross`), `subsingleton_delta_constant`, `subsingleton_view_constant`.
- `StageRefinement.lean` (107; ← Observation; `OmegaCodexEschaton.StageRefinement`):
  `structure Stage (X R) where live; retained; guarded; obs : Observer X R` (⚠ ≠ ReportCapacity.Stage); `def ActiveObstruction (S) (x y) := S.retained x y ∧ ZeroRel S.obs x y ∧ S.guarded x y` (⚠ diagonal possible: `dormant_diagonal_obstruction : ∃ S x, ¬ S.live x ∧ ActiveObstruction S x x` — not an O/Collision);
  `def Refines (fine : Observer X R) (coarse : Observer X V) : Prop := ∀ x y, ZeroRel fine x y → ZeroRel coarse x y` — **the refinement preorder on observers (kernel inclusion), but refl/trans/antisym not packaged**;
  `refinement_preserves_distinction`, `obstruction_after_refinement`;
  `def coarsenMap (fine) (coarse) (h : Refines fine coarse) : ObsQuotient fine → ObsQuotient coarse`; `coarsen_project`, `coarsen_onto : ∀ q, ∃ p, coarsenMap … p = q`;
  `two_sided_iff_reverse (h : Refines fine coarse) : (∃ s : ObsQuotient coarse → ObsQuotient fine, (∀ q, coarsenMap … (s q) = q) ∧ (∀ p, s (coarsenMap … p) = p)) ↔ Refines coarse fine` — antisymmetry up to quotient isomorphism, one direction packaged;
  full/blind Bool fixture: `forgets : Refines full blind`, `cannot_restore`.
- `RelativeCompression.lean` (444; ← ObserverResolution, Observation, RetentionAndRefusal; `OmegaCodexEschaton.RelativeCompression`):
  Re-derives Compression's theory on ObserverResolution's SigEq/pQ: `Adequate/FiberConstant/FactorsOn` (same D/Nat statements ⚠), `factors_iff_fiberConstant`, `pQ_exact/adequate/coarsest`, separator/split/refinement-not-unique/tie, classCount chain bounds (same statements as §1.10). New bridges at end:
  `classConstant_iff_fiberConstant_all : ClassConstant (kernelObs p) q ↔ ∀ D : List Nat, FiberConstant D p q`;
  `descend_iff_factorsOn_all : (∃ F : ObsQuotient (kernelObs p) → Nat, ∀ x, F (project (kernelObs p) x) = q x) ↔ ∀ D, FactorsOn D p q`;
  `fiberConstant_fixed_D_not_classConstant : FiberConstant [] (fun _ => 0) id ∧ ¬ ClassConstant (kernelObs (fun _ => 0)) id` — **fixed empty D is vacuous; quantifier over D is load-bearing.**
- `PricedObservation.lean` (1610; no imports; `OmegaCodex.PricedObservation`):
  Finite priced measurement theory on `Fin n` states / `Fin k` instruments. `Cost` (fin/inf) order algebra; `structure Instance (n k) (P A M)` (fields incl. report/question/meas/price/den); `Tree/Suite`; `Unresolved/separators/BadPair/Sufficient` with `sufficient_iff_hits : Sufficient inst S ↔ ∀ x y, Unresolved inst x y → ∃ i ∈ S, i ∈ separators inst x y` (hitting-set characterization); `fixed_infeasible_iff : (¬ ∃ S, Sufficient inst S) ↔ ∃ x y, BadPair inst x y`; `fixedOpt_spec` (attainment + optimality), Bellman `V/Vf`, `V_bellman`, `bellman_unique`, `V_le_wc`, `optimalTree_spec`, `V_eq_fin_iff`, `V_eq_inf_iff`; `def fiber (x : Fin n) : List (Fin n)`, `mem_fiber : y ∈ fiber inst x ↔ inst.report y = inst.report x`; `adaptiveOpt_spec`, `adaptiveOpt_le_fixedOpt`, `feasibility_iff`, `strategy_exists_iff : (∃ σ, ReportFirstCorrect inst σ) ↔ ¬ ∃ x y, BadPair inst x y`; scaling invariance (`fixedOpt_scale`, `adaptiveOpt_scale`, optimal suite/strategy scale iff for c > 0, `same_rational_prices`); tables `fixedTable_complete/bellmanTable_complete`; concrete `fourState_fixed : fixedOpt fourState = .fin 7`, `fourState_adaptive : adaptiveOpt fourState = .fin 4`, `fano_fixed = .fin 3`, `submitted_infeasible`. Priced/optimality layer; does not state unpriced fiber-core lemmas in Aleph.Obstruction terms.

---

## 3. Cross-owner traps (name match ≠ equivalence)

1. **Five realized-image presentations, no bridges in baseline:**
   `Obstruction.RealizedReportFiber` (Quotient of ReportKernel),
   `InstitutionalReasoning.Image` (Quot), `Anomalon.Reports.FibreQuot` (Quot),
   `ReportFiberDescent.Image` (subtype `{r // ∃ x, report x = r}`),
   `Observation.ObsQuotient (kernelObs view)` (Quotient of obsSetoid).
   Each has its own fiber-constancy ⇔ decoder iff. None is proved
   equivalent/isomorphic to another in these 39 files.
2. **Fiber constancy under ≥6 names:** `InstitutionalReasoning.FiberConstant`,
   `Anomalon.Reports.FibreConstant` (alias), `Compression.FiberConstant D`
   (D-restricted Nat), `RelativeCompression.FiberConstant D` (duplicate),
   `ReportFiberDescent.ConstantOnFibers`, `Observation.ClassConstant (kernelObs p)`,
   `ZeroEquivalence.UnaryCongruent (zeroSetoid …)`, `ReportCapacity.Resolves`,
   `RetentionAndRefusal.FactorsOn` (⚠ misnamed), `Mirror.FiberConstant` (unary, model-specific).
   Only some bridges exist (`classConstant_iff_fiberConstant_all`,
   `quotient_factors_iff`, `ir_factorsOn_*`).
3. **Factors/FactorsOn:** `Obstruction.Factors` (total decoder, arbitrary types),
   `Anomalon.Reports.Factors` (alias), `Compression/RelativeCompression/LastLiteral.FactorsOn D`
   (total Nat decoder, equation on D), `RetentionAndRefusal.FactorsOn` (= fiber constancy ⚠).
4. **Adequate ×3:** Compression (family-relative, on D), TransformationDescent
   (`FiberConstant p (p∘t)`), RelativeCompression (= Compression's).
5. **Observer ×4, Stage ×2, Obstruction ×3** (namespace / ReportCapacity structure /
   StageRefinement.ActiveObstruction which admits diagonal pairs).
6. **Direction words verified:** infCriterion = GLB, supCriterion = LUB under
   acceptance-set inclusion; pQ_coarsest, behavioralEquiv_coarsest,
   rInfinity_coarsest_congruence, stabilized_coarsest_adequate all correct
   partition-wise (coarsest = largest kernel = fewest distinctions).
   ⚠ `coarsest_adequate_refinement` (finite piN not adequate),
   `stable_iterate_least` (no fixed-point conclusion),
   `observer_equiv_coarsening` doc "strict" (no strictness in statement),
   `MinimalQuotient` (minimal classes = coarsest congruence).

---

## 4. Residue: finite fiber/report core NOT owned in this baseline

Fence again: "not owned" = absent from the 39 files above. Each item states
what exists, the gap, and singleton/empty checks.

### 4.1 Joint reports / least distinguishing refinement
Exists: joint kernel condition as recovery iff (`side_recovery_iff`),
indexed profile demand (`profile_fiber_constant_iff`), profile relation
(`SameProfile`/`task_descent_iff`), signature agreement (`SigEq`, list family),
transformation profile report (`behavioralProfile` + `profile_eq_iff` +
`profile_recoverable_from_adequate`), trivial `joint_report_sufficient (r, d)`,
pair-demand descent splitting (`pair_descends_iff`).
**Gap (baseline only — superseded, see banner: `Aleph.Refinement` `Joint`/`joint_eq_iff`/`joint_adequate` exists and is reused):** no named joint-report construction in the 39 files for two arbitrary reports with its
universal property in Obstruction terms:
`ker (fun x => (pi₁ x, pi₂ x)) = ker pi₁ ∩ ker pi₂`, and
`(∀ a b, rho a = rho b → pi₁ a = pi₁ b) ∧ (… pi₂ …) ↔ ∀ a b, rho a = rho b → (pi₁ a, pi₂ a) = (pi₁ b, pi₂ b)`,
i.e. joint is the **coarsest common refinement / least distinguishing report
that distinguishes at least as much as each factor** (largest kernel among
common refinements; meet in kernel-inclusion order, join in
distinguishing-power order — state the kernel equation, not just least/greatest).
Also missing: `Factors (joint pi₁ pi₂) need ↔ fiber-constancy w.r.t. both`,
`Factors (joint pi₁ pi₂) piᵢ`, indexed-family version as a report function
(`fun x i => pi i x` with universal property; Observation has only the relation).
Empty family: joint over `I = Empty` is constant report, kernel = total relation
(coarsest); singleton family: joint ≅ the single report, not equal on the nose.
Neither boundary is stated.

### 4.2 Fiber constancy ⇔ factorization: realized image vs everywhere
Exists (realized image, unconditional): `realized_fiber_decode_iff`,
`recoverable_iff_fiber_constant`, `unique_decoder_iff` (+uniqueness),
`quotient_decoder_iff`, `descends_iff`, `unary_descends_iff`,
`adequate_iff_quotient`. Exists (total decoder, special hypotheses):
`decoder_iff_of_section` (section supplied), Compression/RelativeCompression
`factors_iff_fiberConstant` on finite D over Nat (pick + default 0),
`induced_transition_exists_on_image` (Fin m source, DecidableEq R),
`canonical_readout_iff` (mutual translation, arbitrary A).
**Gap:** the general total-decoder boundary is not packaged:
`Factors pi need → FiberConstant pi need` is not even a named lemma
(only contrapositive via O, and D/Nat versions); converse boundary, exact form (corrected): `Factors pi need ↔
Recoverable pi need ∧ (Nonempty R → Nonempty Q)`. `Nonempty Q` (or
`Nonempty X`, then `need x₀` inhabits Q) is **sufficient, not
necessary** — counterexample `X = R = Q = ∅` (`Factors`/`Recoverable`
hold, `Nonempty Q` false). Failure is exactly at empty source +
nonempty report type + empty answer type (witnessed only by the concrete `empty_source_no_factors`:
X = Empty, R = Unit, Q = Empty, fiber constancy vacuous). Singleton source:
no obstruction and Factors holds whenever `need` exists (Q inhabited by its
value); empty answer type with nonempty source is impossible since `need`
itself would inhabit Q. Also missing: extension of realized-quotient decoder
to total decoder under `Nonempty Q`; uniqueness of total decoder on image
stated generally (only Nat/D `factor_unique_on_image`, induced-transition
version); bridges among the five realized-image presentations (§3.1).
Any 010/110/130 claim "fiber constant iff factors" must name which decoder
type (realized quotient / subtype image / total R → Q) and price the
inhabitedness/choice/section Term.

### 4.3 Stop-bit / collision counting
Exists: decidable Collision, `push_irrefl_iff_no_collision`,
post-processing preserves collision (`removal_needs_structure`,
`postprocess_obstruction`); pigeonhole owners `fin_pigeonhole`,
ObserverResolution `pigeonhole/resolution_ceiling/not_sharp_of_many_fibers`,
`ch03_counting_obstruction_at_stage`; sufficiency of m bits
(`bitObserver_sharp`, `sharpObserver_sharp : classCount D [p] ≤ 2^m → Sharp …`);
one-pair separation (`markOne_separates`, `observer_cannot_read_resolution`,
Mirror `target_bit_extra_suffices` for its two-model task);
`distinct_answers_require_distinct_side_codes` (separation step);
width minima for single edge (=2) and C5 (=3); classCount monotonicity/chain
bounds; abstract `rounds_le_budget` (pair bound N(N−1)/2 explicitly *not* supplied).
**Gap:** no general stop-bit theorem, and the naive global form is **false**:
one Bool side-code does not recover an arbitrary demand on a fiber with ≥3
distinct need values (counterexample: X = Fin 3, pi constant, need = id;
any `side : Fin 3 → Bool` collides two points with different needs —
pigeonhole). What is missing and true: (a) local form — a Bool side separating
one named collision pair (owned only in ObserverResolution/Mirror special forms);
(b) finite counting form — necessity proved in piece 2, iff only for the constant-report specialization; general sufficiency outstanding (next slice, with `FiniteReportWidth` bridge). Target form: side-code cardinality =
max over pi-fibers of #distinct need values in the fiber; minimum width
`⌈log₂⌉` version; (c) collision-pair counting (number of obstructed pairs,
rounds-to-resolve bound) — only abstract decreasing-budget lemma exists.
ReportFibers `forged_stops` and SeparationCapacity `capacityGap` are concrete/
arithmetic only and do not own any of (a)–(c). Empty D: classCount = 0
(`classCount_pos` needs D ≠ []); singleton fiber: zero extra bits needed —
neither boundary packaged with a width theorem.

### 4.4 Descent along report composition
Exists: collision survives post-composition; derived questions don't refine
(`dup_no_refine`, `postcompose_no_refine`); family enlargement refines
(`enlarge_refines`); transformation descent (`Descends/Adequate`,
`quotientStep`, `adequate_iff_quotient`, behavioral coarsest);
quotient coarsening map + onto + two-sided iff reverse refinement
(StageRefinement); relabeling invariance (ZeroEquivalence);
`canonical_factors_iff/readout_iff` (kernel-preserving relabeling preserves FactorsOn).
**Gap:** elementary `Factors` composition calculus is unnamed in baseline:
transitivity `Factors pi rho → Factors rho need → Factors pi need`;
demand post-composition `Factors pi need → Factors pi (h ∘ need)`;
report pre-composition weakening `Factors (g ∘ pi) need → Factors pi need`
(converse false — post-processing can destroy factorization, witnessed by
collision preservation); refinement monotonicity
`(∀ a b, rho a = rho b → pi a = pi b) → Factors pi need → Factors rho need`
(equivalently `Factors rho pi → Factors pi need → Factors rho need`);
`Descends`/`Adequate` closure under composition of transformations as named
lemmas (only relation-level `behavioralEquiv_adequate`); induced-map
composition on R / on realized quotient. These are one-line proofs but
currently every consumer re-derives them; papers 010/110/130 will need them
named with exact hypotheses (total vs realized decoder matters: composition
for realized-quotient decoders needs the coarsenMap, not function composition).

### 4.5 Refinement order / lattice
Exists: criterion preorder + inf/sup universal properties + non-representation
+ Attainable + finite nested attainment (Relation); observer `Refines`
definition + coarsenMap + antisymmetry-up-to-quotient-iso (StageRefinement);
family-inclusion refinement + SplitsAt + strict chains bounded by |D|
(Compression); horizon monotonicity + coarsest congruence (FiniteDistinction);
coarsest adequate objects in three settings (pQ, BehavioralEquiv, stabilized piN).
**Gap (baseline only — superseded, see banner: `Aleph.Refinement` is the refinement-order owner):** no packaged refinement order on reports in the 39 files: named `Refines pi rho :=
∀ a b, pi a = pi b → rho a = rho b` (or kernel inclusion) with refl/trans,
antisymmetry up to kernel equality (`SameKernelOn` exists only on D/Nat),
meet = joint report (§4.1), and **join = greatest common coarsening**
(quotient by transitive closure of union of kernels — no owner at all;
not expressible as a pair/profile report). No complete-lattice statement for
partitions/reports, no Galois connection between refinement and Factors
(`Factors rho pi ↔ rho refines pi` under inhabitedness caveats of §4.2 —
note `Factors rho pi` is exactly "pi is fiber-constant w.r.t. rho" plus
total-decoder extension issue). Criterion inf/sup is the only true
lattice fragment, and it lives on predicates `R → Prop`, not on reports;
transferring it to reports via SameByReport kernels is not done.
Empty/singleton checks: inf over empty family = ⊤, sup = ⊥ (holds, unstated);
attainment over empty candidate list vacuous; refinement bounds need not be
represented in a given family (`criterion_bounds_need_not_be_represented` —
the report analogue, e.g. joint/join not in a finite menu of reports, unstated).

### 4.6 Suggested foundational slice order (for piece 1, if 010/110/130 need it)
1. `Factors` calculus + fiber-constancy boundary (§4.2, §4.4): named
   `factors_fiberConstant`, converse under `Nonempty Q` (classical, priced)
   and under section (constructive, reuse `decoder_iff_of_section`),
   empty-source counterexample as the exact failure case.
2. Joint report universal property (§4.1) in kernel-equation form, binary +
   indexed; empty/singleton family boundaries.
3. Refinement preorder on reports + meet = joint + antisymmetry up to kernel
   equality (§4.5); join explicitly deferred/priced (transitive closure).
4. Realized-image bridges (§3.1): at minimum
   `RealizedReportFiber pi ≃ InstitutionalReasoning.Image pi ≃ {r // ∃ x, pi x = r}`
   or a decision to standardize on one and alias the others.
5. Stop-bit counting (§4.3): local pair separation + finite fiber-width
   necessary/sufficient; explicitly refuse global one-bit form with Fin 3
   counterexample.
Each with exact int/statement discipline, core-only Lean, and
holds_on/boundary/does-not-establish fences per standing instructions.

Piece 5 (2026-12-13): 020+050 manuscripts fetched full; GaugeCountermodels.lean Discovery-local (58 thms, 0 choice); CE1-CE4 exact, CE5 finite-settled/real-open, 050 swap/triangle/PhiQ/non-selection/TV/stochastic finite cores, analytic quantum priced. Promotion homes unchanged (gauge/obstruction owners), Jeremy's call.

Piece 6 (2026-12-13): 070+010 manuscripts fetched full; HigherCellOnset.lean Discovery-local (52 thms, 13 axiom-free, choice in 18 grind/omega/simp-induced + classical onset search + Rat cokernel reuse, identical 4.33.0/4.35.0); Hodge triangle, (1,1,-2) exact correction, graded-square sign flip, chain-retraction defect 2-vs-0, cokernel[2] same-as-060 reused, Thm5.16 recurrence onset core with f(m)=0 correction; controls_higher.py 23,586 exact; analytic/dynamics/quantum priced. Combined audit 292 thms.
