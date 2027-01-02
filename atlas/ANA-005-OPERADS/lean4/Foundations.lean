import Init
import OmegaEngine.Moscow.Operads
import Ana054Operads.Crosswalk
import Ana054Operads.PlanarGraftSystem

/-!
# ANA-005-OPERADS — Mathematical Foundations of Skills, Rules, Patterns & Failure Calculus

AuthorityEffect: None. authorized_by: None.

Reuses the sovereign `OmegaEngine.Moscow.Operads` kernel (`Colours`, `Planar`,
`Subcolours`, `Polarized`, `WolandSwarm`) and `Ana054Operads.moscowPlanarGraftSystem`
without duplicating operad mathematics.

Repaired scope (PR #2014 review findings R01–R10):
1. **R01 (`PositiveRole`):** Definitional classification only (NOT irreducibility,
   minimality, or exhaustiveness). Recognizers and decidable constraints embed into a
   common partial-transformation shape (`Ctx → In → Option Out`).
2. **R02 (`SkillDecl` contracts):** `SkillDecl.Sound` is **partial correctness** only.
   `DomainSafe`, `Progress`, `TotalCorrect`, and `RefusalCorrect` (via `CheckedSkillDecl`
   integrating `SkillOutcome`) are separated, with explicit countermodels showing partial
   correctness implies none of them.
3. **R03 (`VerifiedExecution`):** Carries `hPreserves` explicitly (and constructs from
   `s.Sound` via `VerifiedExecution.ofSound`).
4. **R04 (`composeSkill` & `VerifiedComposition`):** Binds postcondition and preservation
   to the **same** intermediate execution witness `b`, with 3-stage custody proof.
5. **R05 (`Anti-Rule`):** Fixes `prohibitionRule` (`forbidden` parameter) and scopes
   `Anti-Rule` non-necessity to represented cases; `RuleViolation` and `ClaimRefutation`
   share the same underlying witness shape and differ in normative vs. descriptive role.
6. **R06 (`RepairCorrectnessContract`):** Renames `admissible_repair_non_unique` to
   `detector_cleared_wellTyped_non_unique` and separates detector clearance from
   structural validity, obstruction removal, and demand preservation (with ID-rename
   countermodel `rename_clears_detector_leaves_obstruction`).
7. **R07 (Anti-Pattern composition & non-involution):** Formalizes the actual historical
   composition `A ∘ H := fun c => A (H c)` from `encyclopedia/patterns/README.md` §1 and
   refutes `A ∘ H = EMPTY`, separately from recognizer overlap and lossy non-involution.
8. **R08 (Projection Obstruction descent):** Adds the fiber-constancy descent criterion
   matching `Aleph.Obstruction` (`fm/lean/Aleph/0.0.0.0.4.FiberObstruction.lean`),
   connecting `lossyProject` directly to obstruction descent failure.
9. **R09 (EIS provenance):** Separates supplied Boolean policy flags (`twoSignalScreen`,
   `tregSupervise`, `τ = 2/5` supplied policy) from provenance-bearing admission
   (`ProvenanceWitness`, `tryAdmitWithProvenance`).
10. **R10 (Operadic semantic bridge):** Defines `PlanarSemanticAlgebra`, `evalTree`, and
    `substAtMap`, proving exact compositional substitution
    `evalTree_graftAt : ⟦t ∘_i u⟧ = ⟦t⟧ ∘_i ⟦u⟧`, identity left law, `Terms` custody
    (`treeTerms_graftAt`), and exact unary agreement with `composeSkill`
    (`evalTree_unary_graft_eq_composeSkill`).
-/

namespace Ana054Operads.Foundations

open OmegaEngine.Moscow.Operads
open OmegaEngine.Moscow.Operads.Polarized
open OmegaEngine.Moscow.Operads.Subcolours (eraseTree eraseTree_preserves_graftAt)
open OmegaEngine.Moscow.Operads.WolandSwarm

/-! ## §1. Three Positive Roles (Definitional Classification) & Common Representation (R01) -/

/-- **Definitional classification** of positive semantic roles (`ANA005-C38`).
    This enumeration records intended semantic use (transformation vs. constraint vs.
    recognition). It does NOT prove exhaustiveness, irreducibility, or minimality;
    see `patternAsPartialTransform` and `ruleAsPartialTransform` below for the common
    computational representation `Ctx → In → Option Out`. -/
inductive PositiveRole where
  | transformation : PositiveRole
  | constraint     : PositiveRole
  | recognition    : PositiveRole
  deriving Repr, DecidableEq

/-- Meta-level transformation principles (the Anomalon Two Rules):
    orthogonal to domain-level `ScopedRule` predicates. -/
inductive MetaRuleStep where
  | repairR1 : MetaRuleStep
  | extendR2 : MetaRuleStep
  deriving Repr, DecidableEq

/-- Modality distinguishing mathematical laws, invariants, prohibitions,
    and governance policies within `ScopedRule`. -/
inductive RuleModality where
  | mathematicalLaw     : RuleModality
  | invariantConstraint : RuleModality
  | prohibition         : RuleModality
  | contextualDefeater  : RuleModality
  | governancePolicy    : RuleModality
  deriving Repr, DecidableEq

/-- **Target A (Skill)**: A reusable, partial typed transformation
    `run : Ctx → In → Option Out` paired with precondition, postcondition,
    preserved-distinction invariant, and `Terms`. -/
structure SkillDecl (Ctx In Out : Type) where
  name      : String
  pre       : Ctx → In → Prop
  run       : Ctx → In → Option Out
  post      : Ctx → In → Out → Prop
  preserves : Ctx → In → Out → Prop
  terms     : Terms

def SkillDecl.role {Ctx In Out : Type} (_ : SkillDecl Ctx In Out) : PositiveRole :=
  PositiveRole.transformation

/-- **Partial correctness** contract for a `SkillDecl`: whenever `pre` holds and
    execution returns `some y`, both `post` and `preserves` hold.
    Does NOT imply `DomainSafe`, `Progress`, `TotalCorrect`, or `RefusalCorrect`
    (see §1.1 countermodels). -/
def SkillDecl.Sound {Ctx In Out : Type} (s : SkillDecl Ctx In Out) : Prop :=
  ∀ ctx x y, s.pre ctx x → s.run ctx x = some y → s.post ctx x y ∧ s.preserves ctx x y

/-- **Domain safety**: successful execution only occurs on admissible inputs. -/
def SkillDecl.DomainSafe {Ctx In Out : Type} (s : SkillDecl Ctx In Out) : Prop :=
  ∀ ctx x y, s.run ctx x = some y → s.pre ctx x

/-- **Progress**: every admissible input produces some output. -/
def SkillDecl.Progress {Ctx In Out : Type} (s : SkillDecl Ctx In Out) : Prop :=
  ∀ ctx x, s.pre ctx x → ∃ y, s.run ctx x = some y

/-- **Total correctness**: every admissible input produces an output satisfying
    both `post` and `preserves`. -/
def SkillDecl.TotalCorrect {Ctx In Out : Type} (s : SkillDecl Ctx In Out) : Prop :=
  ∀ ctx x, s.pre ctx x → ∃ y, s.run ctx x = some y ∧ s.post ctx x y ∧ s.preserves ctx x y

/-- Typed execution outcome separating a successful output from a typed refusal code. -/
inductive SkillOutcome (Out : Type) where
  | ok      (val : Out) : SkillOutcome Out
  | refused (code : RefusalCode) : SkillOutcome Out
  deriving Repr, DecidableEq

/-- Skill declaration integrated directly with `SkillOutcome` and a declared
    refusal-validity predicate (R02). -/
structure CheckedSkillDecl (Ctx In Out : Type) where
  name         : String
  pre          : Ctx → In → Prop
  runOutcome   : Ctx → In → SkillOutcome Out
  post         : Ctx → In → Out → Prop
  preserves    : Ctx → In → Out → Prop
  refusalValid : Ctx → In → RefusalCode → Prop
  terms        : Terms

/-- Project a `CheckedSkillDecl` onto its partial-map `SkillDecl` view. -/
def CheckedSkillDecl.toSkillDecl {Ctx In Out : Type} (s : CheckedSkillDecl Ctx In Out) :
    SkillDecl Ctx In Out where
  name := s.name
  pre := s.pre
  run := fun ctx x =>
    match s.runOutcome ctx x with
    | .ok y => some y
    | .refused _ => none
  post := s.post
  preserves := s.preserves
  terms := s.terms

/-- **Refusal correctness**: every typed refusal emitted by `runOutcome` carries a
    valid refusal reason declared in `refusalValid`. -/
def CheckedSkillDecl.RefusalCorrect {Ctx In Out : Type} (s : CheckedSkillDecl Ctx In Out) : Prop :=
  ∀ ctx x code, s.runOutcome ctx x = .refused code → s.refusalValid ctx x code

/-- **Verified execution witness (R03)**: binds concrete `ctx`, `input`, and `output`
    to `pre`, `run`, `post`, AND the preserved-distinction invariant `hPreserves`. -/
structure VerifiedExecution {Ctx In Out : Type} (s : SkillDecl Ctx In Out) where
  ctx        : Ctx
  input      : In
  output     : Out
  hPre       : s.pre ctx input
  hRun       : s.run ctx input = some output
  hPost      : s.post ctx input output
  hPreserves : s.preserves ctx input output

/-- Construct a `VerifiedExecution` from a partial-correctness soundness witness `s.Sound`. -/
def VerifiedExecution.ofSound {Ctx In Out : Type} {s : SkillDecl Ctx In Out}
    (hs : s.Sound) {ctx : Ctx} {x : In} {y : Out}
    (hPre : s.pre ctx x) (hRun : s.run ctx x = some y) : VerifiedExecution s :=
  let h := hs ctx x y hPre hRun
  { ctx := ctx, input := x, output := y, hPre := hPre, hRun := hRun
  , hPost := h.1, hPreserves := h.2 }

/-- **Theorem 1 (Partial correctness of skill application)**: A partially sound skill
    applied inside its precondition yields both `post` and `preserves`. -/
theorem skill_apply_sound {Ctx In Out : Type} (s : SkillDecl Ctx In Out)
    (hs : s.Sound) {ctx : Ctx} {x : In} {y : Out}
    (hPre : s.pre ctx x) (hRun : s.run ctx x = some y) :
    s.post ctx x y ∧ s.preserves ctx x y :=
  hs ctx x y hPre hRun

/-! ### §1.1 Countermodels Separating Partial Correctness from Stronger Contracts (R02, R03) -/

/-- A skill that always returns `none` satisfies `Sound` vacuously, yet fails `Progress`
    and `TotalCorrect`. -/
def alwaysNoneSkill : SkillDecl Unit Unit Unit where
  name := "always_none"
  pre := fun _ _ => True
  run := fun _ _ => none
  post := fun _ _ _ => False
  preserves := fun _ _ _ => False
  terms := Terms.empty

theorem sound_not_implies_progress_or_total :
    alwaysNoneSkill.Sound ∧ ¬ alwaysNoneSkill.Progress ∧ ¬ alwaysNoneSkill.TotalCorrect := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ hRun; cases hRun
  · intro hProg
    obtain ⟨y, hy⟩ := hProg () () trivial
    cases hy
  · intro hTot
    obtain ⟨y, hy, _, _⟩ := hTot () () trivial
    cases hy

/-- A skill returning `some false` outside `pre` (`x = true`) satisfies `Sound`
    yet violates `DomainSafe`. -/
def unsafeDomainSkill : SkillDecl Unit Bool Bool where
  name := "unsafe_domain"
  pre := fun _ x => x = true
  run := fun _ x => some x
  post := fun _ x y => y = x
  preserves := fun _ x y => y = x
  terms := Terms.empty

theorem sound_not_implies_domain_safe :
    unsafeDomainSkill.Sound ∧ ¬ unsafeDomainSkill.DomainSafe := by
  refine ⟨?_, ?_⟩
  · intro _ x y _ hRun
    simp [unsafeDomainSkill] at hRun
    exact ⟨hRun.symm, hRun.symm⟩
  · intro hSafe
    have hPre := hSafe () false false rfl
    cases hPre

/-- A `CheckedSkillDecl` emitting an invalid refusal satisfies partial correctness
    of `toSkillDecl` vacuously yet fails `RefusalCorrect`. -/
def badRefusalSkill : CheckedSkillDecl Unit Unit Unit where
  name := "bad_refusal"
  pre := fun _ _ => True
  runOutcome := fun _ _ => .refused .illTypedTree
  post := fun _ _ _ => False
  preserves := fun _ _ _ => False
  refusalValid := fun _ _ _ => False
  terms := Terms.empty

theorem sound_not_implies_refusal_correct :
    badRefusalSkill.toSkillDecl.Sound ∧ ¬ badRefusalSkill.RefusalCorrect := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ hRun
    simp [CheckedSkillDecl.toSkillDecl, badRefusalSkill] at hRun
  · intro hRef
    exact hRef () () .illTypedTree rfl

/-- Witness showing that a bare `(hPre, hRun, hPost)` triple can violate `preserves`,
    justifying `hPreserves` in `VerifiedExecution` (R03). -/
def distinctionDestroyingSkill : SkillDecl Unit Bool Bool where
  name := "destroy_distinction"
  pre := fun _ _ => True
  run := fun _ _ => some false
  post := fun _ _ _ => True
  preserves := fun _ x y => y = x
  terms := Terms.empty

theorem bare_post_witness_can_violate_preserves :
    distinctionDestroyingSkill.pre () true ∧
    distinctionDestroyingSkill.run () true = some false ∧
    distinctionDestroyingSkill.post () true false ∧
    ¬ distinctionDestroyingSkill.preserves () true false :=
  ⟨trivial, rfl, trivial, fun h => Bool.noConfusion h⟩

/-! ### §1.2 Sequential Composition Binding Shared Intermediate Witnesses (R04) -/

/-- Joint intermediate witness binding `post` and `preserves` to the **same**
    intermediate value `b : B` (R04). -/
def JointCompositeWitness {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C)
    (ctx : Ctx) (a : A) (c : C) : Prop :=
  ∃ b, s₁.post ctx a b ∧ s₁.preserves ctx a b ∧
       s₂.post ctx b c ∧ s₂.preserves ctx b c

/-- Sequential composition of two typed partial skills. Both `post` and `preserves`
    now derive from the same joint witness `b` (no split `∃ b` vs `∃ b'`). -/
def composeSkill {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C)
    (combinedName : String) : SkillDecl Ctx A C where
  name := combinedName
  pre := s₁.pre
  run := fun ctx a => match s₁.run ctx a with | some b => s₂.run ctx b | none => none
  post := JointCompositeWitness s₁ s₂
  preserves := JointCompositeWitness s₁ s₂
  terms := Terms.combine s₁.terms s₂.terms

/-- Interface compatibility ensuring every admissible output of `s₁` satisfies
    the precondition of `s₂`. -/
def InterfaceCompat {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) : Prop :=
  ∀ ctx a b, s₁.pre ctx a → s₁.run ctx a = some b → s₂.pre ctx b

/-- **Theorem 2 (Sound composition with shared intermediate witness)**:
    When `s₁` and `s₂` are individually `Sound` and satisfy `InterfaceCompat s₁ s₂`,
    their composite satisfies `Sound` AND exhibits a single shared `b` for both stages. -/
theorem skill_compose_joint_witness_sound {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) (nm : String)
    (h₁ : s₁.Sound) (h₂ : s₂.Sound) (hCompat : InterfaceCompat s₁ s₂)
    {ctx : Ctx} {a : A} {c : C}
    (hPre : (composeSkill s₁ s₂ nm).pre ctx a)
    (hRun : (composeSkill s₁ s₂ nm).run ctx a = some c) :
    JointCompositeWitness s₁ s₂ ctx a c := by
  simp only [composeSkill] at hPre hRun
  cases hStep₁ : s₁.run ctx a with
  | none => simp [hStep₁] at hRun
  | some b =>
    simp [hStep₁] at hRun
    have hp₁ := h₁ ctx a b hPre hStep₁
    have hPre₂ : s₂.pre ctx b := hCompat ctx a b hPre hStep₁
    have hp₂ := h₂ ctx b c hPre₂ hRun
    exact ⟨b, hp₁.1, hp₁.2, hp₂.1, hp₂.2⟩

theorem skill_compose_wellTyped {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) (nm : String)
    (h₁ : s₁.Sound) (h₂ : s₂.Sound) (hCompat : InterfaceCompat s₁ s₂) :
    (composeSkill s₁ s₂ nm).Sound := by
  intro ctx a c hPre hRun
  have hw := skill_compose_joint_witness_sound s₁ s₂ nm h₁ h₂ hCompat hPre hRun
  exact ⟨hw, hw⟩

theorem invariant_preserved_under_composition {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) (nm : String)
    (h₁ : s₁.Sound) (h₂ : s₂.Sound) (hCompat : InterfaceCompat s₁ s₂)
    {ctx : Ctx} {a : A} {c : C}
    (hPre : (composeSkill s₁ s₂ nm).pre ctx a)
    (hRun : (composeSkill s₁ s₂ nm).run ctx a = some c) :
    (composeSkill s₁ s₂ nm).preserves ctx a c :=
  (skill_compose_wellTyped s₁ s₂ nm h₁ h₂ hCompat ctx a c hPre hRun).2

/-- Concrete multi-stage execution receipt retaining the exact intermediate value
    and both individual `VerifiedExecution` witnesses (R04). -/
structure VerifiedComposition {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) where
  mid    : B
  exec₁  : VerifiedExecution s₁
  exec₂  : VerifiedExecution s₂
  hCtx   : exec₁.ctx = exec₂.ctx
  hMidO  : exec₁.output = mid
  hMidI  : exec₂.input = mid

/-- Project a `VerifiedComposition` onto a `VerifiedExecution` of `composeSkill`. -/
def VerifiedComposition.toVerifiedExecution {Ctx A B C : Type}
    {s₁ : SkillDecl Ctx A B} {s₂ : SkillDecl Ctx B C} (nm : String)
    (vc : VerifiedComposition s₁ s₂) : VerifiedExecution (composeSkill s₁ s₂ nm) := by
  have hPost₂ : s₂.post vc.exec₁.ctx vc.mid vc.exec₂.output := by
    rw [vc.hCtx, ← vc.hMidI]; exact vc.exec₂.hPost
  have hPres₂ : s₂.preserves vc.exec₁.ctx vc.mid vc.exec₂.output := by
    rw [vc.hCtx, ← vc.hMidI]; exact vc.exec₂.hPreserves
  have hPost₁ : s₁.post vc.exec₁.ctx vc.exec₁.input vc.mid := by
    rw [← vc.hMidO]; exact vc.exec₁.hPost
  have hPres₁ : s₁.preserves vc.exec₁.ctx vc.exec₁.input vc.mid := by
    rw [← vc.hMidO]; exact vc.exec₁.hPreserves
  have hRun₁ : s₁.run vc.exec₁.ctx vc.exec₁.input = some vc.mid := by
    rw [← vc.hMidO]; exact vc.exec₁.hRun
  have hRun₂ : s₂.run vc.exec₁.ctx vc.mid = some vc.exec₂.output := by
    rw [vc.hCtx, ← vc.hMidI]; exact vc.exec₂.hRun
  have hw : JointCompositeWitness s₁ s₂ vc.exec₁.ctx vc.exec₁.input vc.exec₂.output :=
    ⟨vc.mid, hPost₁, hPres₁, hPost₂, hPres₂⟩
  exact
    { ctx := vc.exec₁.ctx
    , input := vc.exec₁.input
    , output := vc.exec₂.output
    , hPre := vc.exec₁.hPre
    , hRun := by simp [composeSkill, hRun₁, hRun₂]
    , hPost := hw
    , hPreserves := hw }

/-- Three-stage composition retains BOTH concrete intermediate witnesses `(b₁, b₂)`
    and combines all three `Terms` lists associatively (R04). -/
theorem compose_three_stage_custody {Ctx A B C D : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) (s₃ : SkillDecl Ctx C D)
    (h₁ : s₁.Sound) (h₂ : s₂.Sound) (h₃ : s₃.Sound)
    (hC12 : InterfaceCompat s₁ s₂) (hC23 : InterfaceCompat s₂ s₃)
    {ctx : Ctx} {a : A} {d : D}
    (hPre : s₁.pre ctx a)
    (hRun : (composeSkill (composeSkill s₁ s₂ "s12") s₃ "s123").run ctx a = some d) :
    (∃ b₁ b₂,
      s₁.post ctx a b₁ ∧ s₁.preserves ctx a b₁ ∧
      s₂.post ctx b₁ b₂ ∧ s₂.preserves ctx b₁ b₂ ∧
      s₃.post ctx b₂ d ∧ s₃.preserves ctx b₂ d) ∧
    (composeSkill (composeSkill s₁ s₂ "s12") s₃ "s123").terms =
      Terms.combine s₁.terms (Terms.combine s₂.terms s₃.terms) := by
  refine ⟨?_, terms_combine_assoc s₁.terms s₂.terms s₃.terms⟩
  have h12 := skill_compose_wellTyped s₁ s₂ "s12" h₁ h₂ hC12
  simp only [composeSkill] at hRun
  cases hStep₁ : s₁.run ctx a with
  | none => simp [hStep₁] at hRun
  | some b₁ =>
    simp [hStep₁] at hRun
    cases hStep₂ : s₂.run ctx b₁ with
    | none => simp [hStep₂] at hRun
    | some b₂ =>
      simp [hStep₂] at hRun
      have hp₁ := h₁ ctx a b₁ hPre hStep₁
      have hp₂ := h₂ ctx b₁ b₂ (hC12 ctx a b₁ hPre hStep₁) hStep₂
      have hRun12 : (composeSkill s₁ s₂ "s12").run ctx a = some b₂ := by
        simp [composeSkill, hStep₁, hStep₂]
      have hp₃ := h₃ ctx b₂ d (hC23 ctx b₁ b₂ (hC12 ctx a b₁ hPre hStep₁) hStep₂) hRun
      exact ⟨b₁, b₂, hp₁.1, hp₁.2, hp₂.1, hp₂.2, hp₃.1, hp₃.2⟩

/-- **Target B (Rule)**: A scoped constraint over context and trace/state. -/
structure ScopedRule (Ctx Trace : Type) where
  ruleId   : String
  modality : RuleModality
  scope    : Ctx → Prop
  holds    : Ctx → Trace → Prop
  terms    : Terms

def ScopedRule.role {Ctx Trace : Type} (_ : ScopedRule Ctx Trace) : PositiveRole :=
  PositiveRole.constraint

/-- Target C (Pattern): A structural recognition classifier `Pres → Option Epitope`
    (Signal 1). Recognition supplies a structural match ONLY, not a confirmed obstruction. -/
structure StructuralPattern (Pres Epitope : Type) where
  patternId   : String
  recognizeFn : Pres → Option Epitope
  terms       : Terms

def StructuralPattern.role {Pres Epitope : Type} (_ : StructuralPattern Pres Epitope) : PositiveRole :=
  PositiveRole.recognition

def classifyPositive : PositiveRole → String
  | .transformation => "Skill / Operadic Operation"
  | .constraint     => "Scoped Rule / Guard"
  | .recognition    => "Structural Pattern (Signal 1)"

/-- Common computational representation (R01): every recognizer is already a partial
    transformation `Unit → Pres → Option Epitope`. -/
def patternAsPartialTransform {Pres Epitope : Type} (p : StructuralPattern Pres Epitope) :
    Unit → Pres → Option Epitope :=
  fun _ x => p.recognizeFn x

theorem role_common_representation_pattern {Pres Epitope : Type}
    (p : StructuralPattern Pres Epitope) (x : Pres) :
    patternAsPartialTransform p () x = p.recognizeFn x := rfl

/-- Under decidability, every `ScopedRule` is representable as a recognizer / partial
    transformation `(Ctx × Trace) → Option Unit` (R01). -/
def ruleAsPartialTransform {Ctx Trace : Type} (r : ScopedRule Ctx Trace)
    (decScope : ∀ c, Decidable (r.scope c))
    (decHolds : ∀ c t, Decidable (r.holds c t)) :
    Unit → (Ctx × Trace) → Option Unit :=
  fun _ ⟨c, t⟩ =>
    if (decScope c).decide && (decHolds c t).decide then some () else none

theorem role_common_representation_rule_iff {Ctx Trace : Type} (r : ScopedRule Ctx Trace)
    (decScope : ∀ c, Decidable (r.scope c))
    (decHolds : ∀ c t, Decidable (r.holds c t)) (c : Ctx) (t : Trace) :
    ruleAsPartialTransform r decScope decHolds () (c, t) = some () ↔ r.scope c ∧ r.holds c t := by
  unfold ruleAsPartialTransform
  cases hS : decScope c with
  | isFalse hnS =>
    simp [hnS]
  | isTrue hSt =>
    cases hH : decHolds c t with
    | isFalse hnH =>
      simp [hSt, hnH]
    | isTrue hHt =>
      simp [hSt, hHt]

/-! ## §2. Operadic Semantic Bridge: `⟦-⟧ : WellTypedPlanarTree → PartialMap` (R10) -/

/-- Heterogeneous ordered tuple indexed by a `List Colour`. -/
inductive HList (F : Colour → Type) : List Colour → Type where
  | nil  : HList F []
  | cons : {c : Colour} → {cs : List Colour} → F c → HList F cs → HList F (c :: cs)

def HList.append {F : Colour → Type} :
    ∀ {xs ys : List Colour}, HList F xs → HList F ys → HList F (xs ++ ys)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons x xs, ys => .cons x (HList.append xs ys)

def HList.splitAppend {F : Colour → Type} :
    ∀ {xs ys : List Colour}, HList F (xs ++ ys) → HList F xs × HList F ys
  | [], _, h => (.nil, h)
  | _ :: _, _, .cons x rest =>
    let p := HList.splitAppend rest
    (.cons x p.1, p.2)

theorem HList.splitAppend_append {F : Colour → Type} :
    ∀ {xs ys : List Colour} (hx : HList F xs) (hy : HList F ys),
      HList.splitAppend (HList.append hx hy) = (hx, hy)
  | [], _, .nil, hy => rfl
  | _ :: _, _, .cons x hx, hy => by
    simp [HList.append, HList.splitAppend, HList.splitAppend_append hx hy]

theorem HList.append_splitAppend {F : Colour → Type} :
    ∀ {xs ys : List Colour} (h : HList F (xs ++ ys)),
      HList.append (HList.splitAppend h).1 (HList.splitAppend h).2 = h
  | [], _, h => rfl
  | _ :: _, _, .cons x rest => by
    simp [HList.splitAppend, HList.append, HList.append_splitAppend rest]

def HList.cast {F : Colour → Type} {xs ys : List Colour} (h : xs = ys) (v : HList F xs) :
    HList F ys :=
  h ▸ v

/-- Partial semantic algebra interpreting the 10-colour Moscow planar kernel into
    partial typed transformations `Ctx → HList Val op.inputs → Option (Val op.output)`. -/
structure PlanarSemanticAlgebra (Ctx : Type) where
  Val       : Colour → Type
  interp    : (op : OperadOp) → Ctx → HList Val op.inputs → Option (Val op.output)
  interp_id : ∀ (c : Colour) (w : SwarmWing) (ctx : Ctx) (v : Val c),
    interp (identityOp c w) ctx (.cons v .nil) = some v

mutual
  /-- Compositional tree interpreter `⟦t⟧` propagating refusal (`none`) fail-closed. -/
  def evalTree {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx) :
      (t : PlanarTree) → WellTyped t → Ctx → HList alg.Val (leaves t) → Option (alg.Val (treeOutput t))
    | .leaf _, _, _, .cons v .nil => some v
    | .node op cs, ⟨_, hmap, hwt⟩, ctx, xs =>
      match evalChildren alg cs hwt ctx xs with
      | none => none
      | some vals => alg.interp op ctx (HList.cast hmap vals)

  def evalChildren {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx) :
      (cs : List PlanarTree) → WellTypedList cs → Ctx →
      HList alg.Val (leavesList cs) → Option (HList alg.Val (cs.map treeOutput))
    | [], _, _, .nil => some .nil
    | c :: cs, ⟨hwc, hwcs⟩, ctx, xs =>
      let p := HList.splitAppend (xs := leaves c) (ys := leavesList cs) xs
      match evalTree alg c hwc ctx p.1, evalChildren alg cs hwcs ctx p.2 with
      | some v, some vs => some (.cons v vs)
      | _, _ => none
end

/-- Left-hand helper: `evalTree` at the identity tree equals the identity partial map. -/
theorem evalTree_identity_left {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    (c : Colour) (w : SwarmWing) (ctx : Ctx) (v : alg.Val c) :
    evalTree alg (identityTree c w) (identityTree_wellTyped c w) ctx (.cons v .nil) = some v := by
  simp only [identityTree, evalTree, evalChildren, HList.cast]
  exact alg.interp_id c w ctx v

private theorem evalChildren_congr_input {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    (cs : List PlanarTree) (hwt : WellTypedList cs) (ctx : Ctx)
    {xs ys : HList alg.Val (leavesList cs)} (heq : xs = ys) :
    evalChildren alg cs hwt ctx xs = evalChildren alg cs hwt ctx ys := by
  subst heq; rfl

private theorem HList.cast_trans {F : Colour → Type} {xs ys zs : List Colour}
    (h1 : xs = ys) (h2 : ys = zs) (v : HList F xs) :
    HList.cast h2 (HList.cast h1 v) = HList.cast (h1.trans h2) v := by
  subst h1; subst h2; rfl

private theorem HList.cast_append_eq {F : Colour → Type} {a b c d : List Colour}
    (h : a ++ b = c ++ d) (ha : a = c) (hb : b = d)
    (hx : HList F a) (hy : HList F b) :
    HList.cast h (HList.append hx hy) = HList.append (HList.cast ha hx) (HList.cast hb hy) := by
  subst ha; subst hb; rfl

private theorem HList.cast_cons {F : Colour → Type} {c : Colour} {xs ys : List Colour}
    (h : xs = ys) (x : F c) (v : HList F xs) :
    HList.cast (congrArg (c :: ·) h) (.cons x v) = .cons x (HList.cast h v) := by
  subst h; rfl

/-- Helper: `xs ++ [] = xs` for `HList` under `HList.cast`. -/
private theorem HList.append_nil {F : Colour → Type} {xs : List Colour} (hx : HList F xs) :
    HList.cast (List.append_nil xs) (HList.append hx .nil) = hx := by
  induction hx with
  | nil => rfl
  | @cons c cs x hx ih =>
    have h1 : HList.cast (List.append_nil (c :: cs)) (HList.append (.cons x hx) .nil) =
        HList.cast (congrArg (c :: ·) (List.append_nil cs)) (.cons x (HList.append hx .nil)) := rfl
    rw [h1, HList.cast_cons (List.append_nil cs) x (HList.append hx .nil), ih]

private theorem HList.append_assoc_cast {F : Colour → Type} {xs ys zs : List Colour}
    (hx : HList F xs) (hy : HList F ys) (hz : HList F zs) :
    HList.cast (List.append_assoc xs ys zs) (HList.append (HList.append hx hy) hz) =
      HList.append hx (HList.append hy hz) := by
  induction hx with
  | nil => rfl
  | @cons c cs x hx ih =>
    have h1 : HList.cast (List.append_assoc (c :: cs) ys zs) (HList.append (HList.append (.cons x hx) hy) hz) =
        HList.cast (congrArg (c :: ·) (List.append_assoc cs ys zs))
          (.cons x (HList.append (HList.append hx hy) hz)) := rfl
    rw [h1, HList.cast_cons (List.append_assoc cs ys zs) x (HList.append (HList.append hx hy) hz), ih]
    rfl

private theorem HList.append_assoc_cast_symm {F : Colour → Type} {xs ys zs : List Colour}
    (hx : HList F xs) (hy : HList F ys) (hz : HList F zs) :
    HList.cast (List.append_assoc xs ys zs).symm (HList.append hx (HList.append hy hz)) =
      HList.append (HList.append hx hy) hz := by
  rw [← HList.append_assoc_cast hx hy hz, HList.cast_trans]
  rfl

private theorem evalChildren_cast_output {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    {cs cs' : List PlanarTree} (hwt : WellTypedList cs) (hwt' : WellTypedList cs')
    (hmap : cs'.map treeOutput = cs.map treeOutput)
    (ctx : Ctx) (xs' : HList alg.Val (leavesList cs')) (xs : HList alg.Val (leavesList cs))
    (hres :
      (evalChildren alg cs' hwt' ctx xs').map (HList.cast hmap) =
      evalChildren alg cs hwt ctx xs)
    {op : OperadOp} (hwf : OpWellFormed op) (hmapOp : cs.map treeOutput = op.inputs) :
    evalTree alg (.node op cs') ⟨hwf, hmap.trans hmapOp, hwt'⟩ ctx xs' =
      evalTree alg (.node op cs) ⟨hwf, hmapOp, hwt⟩ ctx xs := by
  simp only [evalTree]
  cases h1 : evalChildren alg cs' hwt' ctx xs' with
  | none =>
    rw [h1] at hres
    simp only [Option.map_none] at hres
    rw [← hres]
    rfl
  | some vals' =>
    rw [h1] at hres
    simp only [Option.map_some] at hres
    rw [← hres]
    dsimp only
    congr 1
    exact (HList.cast_trans hmap hmapOp vals').symm

/-- Helper: splitting `HList.append (HList.append pref mid) suff` into `(pref, mid, suff)`. -/
private theorem evalChildren_split_left {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    {c : PlanarTree} {rest : List PlanarTree}
    (hwc : WellTyped c) (hwrest : WellTypedList rest) (ctx : Ctx)
    (xs : HList alg.Val (leaves c)) (ys : HList alg.Val (leavesList rest)) :
    evalChildren alg (c :: rest) ⟨hwc, hwrest⟩ ctx (HList.append xs ys) =
      match evalTree alg c hwc ctx xs, evalChildren alg rest hwrest ctx ys with
      | some v, some vs => some (.cons v vs)
      | _, _ => none := by
  simp only [evalChildren, HList.splitAppend_append]

/- Constructive zipper witness for grafting `u` into `t` with explicit surrounding
   leaf lists `pref` and `suff` (avoiding `List.take`/`List.drop` index casts). -/
mutual
  inductive GraftWit (u : PlanarTree) :
      PlanarTree → PlanarTree → List Colour → List Colour → Prop where
    | leaf (c : Colour) (h : treeOutput u = c) :
        GraftWit u (.leaf c) u [] []
    | node (op : OperadOp) (cs cs' : List PlanarTree) (pref suff : List Colour) :
        GraftChildrenWit u cs cs' pref suff →
        GraftWit u (.node op cs) (.node op cs') pref suff

  inductive GraftChildrenWit (u : PlanarTree) :
      List PlanarTree → List PlanarTree → List Colour → List Colour → Prop where
    | head (c c' : PlanarTree) (rest : List PlanarTree) (pref suff : List Colour) :
        GraftWit u c c' pref suff →
        GraftChildrenWit u (c :: rest) (c' :: rest) pref (suff ++ leavesList rest)
    | tail (c : PlanarTree) (rest rest' : List PlanarTree) (pref suff : List Colour) :
        GraftChildrenWit u rest rest' pref suff →
        GraftChildrenWit u (c :: rest) (c :: rest') (leaves c ++ pref) suff
end

/- Completeness of `GraftWit`: every successful `graftAt t i u = some r` produces
   an explicit surrounding-leaf decomposition `(pref, suff)` with `i = pref.length`. -/
mutual
  theorem graftAt_to_graftWit :
      ∀ {t u r : PlanarTree} {i : Nat},
        graftAt t i u = some r →
        ∃ pref suff, GraftWit u t r pref suff ∧ pref.length = i
    | .leaf c, u, r, 0, hg => by
      simp only [graftAt] at hg
      split at hg
      · rename_i heq
        cases hg
        exact ⟨[], [], .leaf c (beq_iff_eq.mp heq), rfl⟩
      · cases hg
    | .leaf _, _, _, _ + 1, hg => by
      simp [graftAt] at hg
    | .node op cs, u, r, i, hg => by
      simp only [graftAt] at hg
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at hg
      | some cs' =>
        simp [hcs] at hg
        cases hg
        obtain ⟨pref, suff, hw, hlen⟩ := graftChildren_to_graftWit hcs
        exact ⟨pref, suff, .node op cs cs' pref suff hw, hlen⟩

  theorem graftChildren_to_graftWit :
      ∀ {cs : List PlanarTree} {u : PlanarTree} {cs' : List PlanarTree} {i : Nat},
        graftChildren cs i u = some cs' →
        ∃ pref suff, GraftChildrenWit u cs cs' pref suff ∧ pref.length = i
    | [], _, _, _, hg => by simp [graftChildren] at hg
    | c :: rest, u, cs', i, hg => by
      simp only [graftChildren] at hg
      split at hg
      · rename_i hlt
        cases hc : graftAt c i u with
        | none => simp [hc] at hg
        | some c' =>
          simp [hc] at hg
          cases hg
          obtain ⟨pref, suff, hw, hlen⟩ := graftAt_to_graftWit hc
          exact ⟨pref, suff ++ leavesList rest, .head c c' rest pref suff hw, hlen⟩
      · rename_i hge
        cases hrest : graftChildren rest (i - (leaves c).length) u with
        | none => simp [hrest] at hg
        | some rest' =>
          simp [hrest] at hg
          cases hg
          obtain ⟨pref, suff, hw, hlen⟩ := graftChildren_to_graftWit hrest
          refine ⟨leaves c ++ pref, suff, .tail c rest rest' pref suff hw, ?_⟩
          simp only [List.length_append, hlen]
          omega
end

/- Leaf-list equations (right-associated) determined directly by `GraftWit`. -/
mutual
  theorem graftWit_leaves_t {u t r : PlanarTree} {pref suff : List Colour}
      (hw : GraftWit u t r pref suff) :
      leaves t = pref ++ (treeOutput u :: suff) := by
    cases hw with
    | leaf c h => simp [leaves, h]
    | node _ _ _ _ _ hcs => exact graftChildrenWit_leaves_cs hcs

  theorem graftChildrenWit_leaves_cs {u : PlanarTree} {cs cs' : List PlanarTree}
      {pref suff : List Colour} (hw : GraftChildrenWit u cs cs' pref suff) :
      leavesList cs = pref ++ (treeOutput u :: suff) := by
    cases hw with
    | head c c' rest pref suff hc =>
      change leaves c ++ leavesList rest = pref ++ (treeOutput u :: (suff ++ leavesList rest))
      rw [graftWit_leaves_t hc]
      simp [List.append_assoc]
    | tail c rest rest' pref suff hrest =>
      change leaves c ++ leavesList rest = (leaves c ++ pref) ++ (treeOutput u :: suff)
      rw [graftChildrenWit_leaves_cs hrest, List.append_assoc]
end

mutual
  theorem graftWit_leaves_r {u t r : PlanarTree} {pref suff : List Colour}
      (hw : GraftWit u t r pref suff) :
      leaves r = pref ++ (leaves u ++ suff) := by
    cases hw with
    | leaf c _ => simp
    | node _ _ _ _ _ hcs => exact graftChildrenWit_leaves_cs' hcs

  theorem graftChildrenWit_leaves_cs' {u : PlanarTree} {cs cs' : List PlanarTree}
      {pref suff : List Colour} (hw : GraftChildrenWit u cs cs' pref suff) :
      leavesList cs' = pref ++ (leaves u ++ suff) := by
    cases hw with
    | head c c' rest pref suff hc =>
      change leaves c' ++ leavesList rest = pref ++ (leaves u ++ (suff ++ leavesList rest))
      rw [graftWit_leaves_r hc]
      simp [List.append_assoc]
    | tail c rest rest' pref suff hrest =>
      change leaves c ++ leavesList rest' = (leaves c ++ pref) ++ (leaves u ++ suff)
      rw [graftChildrenWit_leaves_cs' hrest, List.append_assoc]
end

/- Output & well-typedness preservation determined directly by `GraftWit`. -/
theorem graftWit_output {u t r : PlanarTree} {pref suff : List Colour}
    (hw : GraftWit u t r pref suff) : treeOutput r = treeOutput t := by
  exact @GraftWit.rec u
    (fun t r _ _ _ => treeOutput r = treeOutput t)
    (fun cs cs' _ _ _ => cs'.map treeOutput = cs.map treeOutput)
    (fun _ h => h)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ ih => by simp [ih])
    (fun _ _ _ _ _ _ ih => by simp [ih])
    t r pref suff hw

theorem graftChildrenWit_map_output {u : PlanarTree} {cs cs' : List PlanarTree}
    {pref suff : List Colour} (hw : GraftChildrenWit u cs cs' pref suff) :
    cs'.map treeOutput = cs.map treeOutput := by
  exact @GraftChildrenWit.rec u
    (fun t r _ _ _ => treeOutput r = treeOutput t)
    (fun cs cs' _ _ _ => cs'.map treeOutput = cs.map treeOutput)
    (fun _ h => h)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ ih => by simp [ih])
    (fun _ _ _ _ _ _ ih => by simp [ih])
    cs cs' pref suff hw

mutual
  theorem graftWit_wellTyped {u t r : PlanarTree} {pref suff : List Colour}
      (hw : GraftWit u t r pref suff) (ht : WellTyped t) (hu : WellTyped u) :
      WellTyped r := by
    cases hw with
    | leaf _ _ => exact hu
    | node op cs cs' pref suff hcs =>
      rcases ht with ⟨hwf, hmap, hwt⟩
      exact ⟨hwf, (graftChildrenWit_map_output hcs).trans hmap,
             graftChildrenWit_wellTyped hcs hwt hu⟩

  theorem graftChildrenWit_wellTyped {u : PlanarTree} {cs cs' : List PlanarTree}
      {pref suff : List Colour} (hw : GraftChildrenWit u cs cs' pref suff)
      (hwt : WellTypedList cs) (hu : WellTyped u) : WellTypedList cs' := by
    cases hw with
    | head c c' rest pref suff hc =>
      exact ⟨graftWit_wellTyped hc hwt.1 hu, hwt.2⟩
    | tail c rest rest' pref suff hrest =>
      exact ⟨hwt.1, graftChildrenWit_wellTyped hrest hwt.2 hu⟩
end

/- Helper: right-associated 3-way and 4-way append regrouping on `HList`. -/
private theorem HList.append_cons_assoc {F : Colour → Type} {p : List Colour} {c : Colour}
    {s₁ s₂ : List Colour} (hp : HList F p) (v : F c) (hs₁ : HList F s₁) (hs₂ : HList F s₂) :
    HList.cast (by simp [List.append_assoc] : p ++ (c :: (s₁ ++ s₂)) = (p ++ (c :: s₁)) ++ s₂)
      (HList.append hp (.cons v (HList.append hs₁ hs₂))) =
    HList.append (HList.append hp (.cons v hs₁)) hs₂ := by
  induction hp with
  | nil =>
    exact (HList.append_assoc_cast (.cons v .nil) hs₁ hs₂).symm ▸ rfl
  | @cons a as x hx ih =>
    have h1 := HList.cast_cons
      (by simp [List.append_assoc] : as ++ (c :: (s₁ ++ s₂)) = (as ++ (c :: s₁)) ++ s₂)
      x (HList.append hx (.cons v (HList.append hs₁ hs₂)))
    exact h1.trans (congrArg (HList.cons x) ih)

private theorem HList.append_mid_assoc {F : Colour → Type} {p m s₁ s₂ : List Colour}
    (hp : HList F p) (hm : HList F m) (hs₁ : HList F s₁) (hs₂ : HList F s₂) :
    HList.cast (by simp [List.append_assoc] : p ++ (m ++ (s₁ ++ s₂)) = (p ++ (m ++ s₁)) ++ s₂)
      (HList.append hp (HList.append hm (HList.append hs₁ hs₂))) =
    HList.append (HList.append hp (HList.append hm hs₁)) hs₂ := by
  induction hp with
  | nil =>
    dsimp [HList.append]
    rw [← HList.append_assoc_cast hm hs₁ hs₂, HList.cast_trans]
    rfl
  | @cons a as x hx ih =>
    have h1 := HList.cast_cons
      (by simp [List.append_assoc] : as ++ (m ++ (s₁ ++ s₂)) = (as ++ (m ++ s₁)) ++ s₂)
      x (HList.append hx (HList.append hm (HList.append hs₁ hs₂)))
    exact h1.trans (congrArg (HList.cons x) ih)

private theorem HList.cast_cons_head {F : Colour → Type} {a b : Colour} {xs : List Colour}
    (h : a = b) (x : F a) (v : HList F xs) :
    HList.cast (congrArg (· :: xs) h) (.cons x v) = .cons (h ▸ x) v := by
  subst h; rfl

/- R10 Full N-ary Compositional Semantics Theorem (`⟦t ∘_i u⟧ = ⟦t⟧ ∘_i ⟦u⟧`). -/
mutual
  theorem evalTree_graftWit {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
      {u t r : PlanarTree} {pref suff : List Colour}
      (hw : GraftWit u t r pref suff)
      (ht : WellTyped t) (hu : WellTyped u) (ctx : Ctx)
      (hp : HList alg.Val pref) (hm : HList alg.Val (leaves u)) (hs : HList alg.Val suff) :
      (evalTree alg r (graftWit_wellTyped hw ht hu) ctx
        (HList.cast (graftWit_leaves_r hw).symm (HList.append hp (HList.append hm hs)))).map
        (fun x => graftWit_output hw ▸ x) =
      match evalTree alg u hu ctx hm with
      | none => none
      | some v =>
        evalTree alg t ht ctx
          (HList.cast (graftWit_leaves_t hw).symm (HList.append hp (.cons v hs))) := by
    cases hw with
    | leaf c h =>
      subst h
      cases hp; cases hs
      have hcast_r :
          HList.cast (graftWit_leaves_r (GraftWit.leaf (treeOutput u) rfl)).symm
            (HList.append .nil (HList.append hm .nil)) = hm :=
        HList.append_nil hm
      rw [hcast_r]
      cases hru : evalTree alg u hu ctx hm <;> rfl
    | node op cs cs' pref suff hcs =>
      rcases ht with ⟨hwf, hmap, hwt⟩
      have ih := evalChildren_graftChildrenWit alg hcs hwt hu ctx hp hm hs
      have hmap_node : ∀ (o : Option (alg.Val op.output)),
          o.map (fun x => (rfl : op.output = op.output) ▸ x) = o := fun o => by cases o <;> rfl
      change Option.map (fun x => (rfl : op.output = op.output) ▸ x)
          (match evalChildren alg cs' (graftChildrenWit_wellTyped hcs hwt hu) ctx
              (HList.cast (graftChildrenWit_leaves_cs' hcs).symm
                (HList.append hp (HList.append hm hs))) with
           | none => none
           | some vals' => alg.interp op ctx (HList.cast ((graftChildrenWit_map_output hcs).trans hmap) vals')) = _
      rw [hmap_node]
      dsimp only [evalTree]
      cases hru : evalTree alg u hu ctx hm with
      | none =>
        rw [hru] at ih
        cases hec : evalChildren alg cs' (graftChildrenWit_wellTyped hcs hwt hu) ctx
            (HList.cast (graftChildrenWit_leaves_cs' hcs).symm
              (HList.append hp (HList.append hm hs))) with
        | none => rfl
        | some vals' =>
          rw [hec] at ih
          cases ih
      | some v =>
        rw [hru] at ih
        dsimp only at ih ⊢
        exact evalChildren_cast_output alg hwt (graftChildrenWit_wellTyped hcs hwt hu)
          (graftChildrenWit_map_output hcs) ctx
          (HList.cast (graftChildrenWit_leaves_cs' hcs).symm
            (HList.append hp (HList.append hm hs)))
          (HList.cast (graftChildrenWit_leaves_cs hcs).symm
            (HList.append hp (.cons v hs)))
          ih hwf hmap

  theorem evalChildren_graftChildrenWit {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
      {u : PlanarTree} {cs cs' : List PlanarTree} {pref suff : List Colour}
      (hw : GraftChildrenWit u cs cs' pref suff)
      (hwt : WellTypedList cs) (hu : WellTyped u) (ctx : Ctx)
      (hp : HList alg.Val pref) (hm : HList alg.Val (leaves u)) (hs : HList alg.Val suff) :
      (evalChildren alg cs' (graftChildrenWit_wellTyped hw hwt hu) ctx
        (HList.cast (graftChildrenWit_leaves_cs' hw).symm
          (HList.append hp (HList.append hm hs)))).map (HList.cast (graftChildrenWit_map_output hw)) =
      match evalTree alg u hu ctx hm with
      | none => none
      | some v =>
        evalChildren alg cs hwt ctx
          (HList.cast (graftChildrenWit_leaves_cs hw).symm (HList.append hp (.cons v hs))) := by
    cases hw with
    | head c c' rest pref suff₀ hc =>
      rcases hwt with ⟨hwc, hwrest⟩
      have hs_eq : (HList.splitAppend hs).1.append (HList.splitAppend hs).2 = hs :=
        HList.append_splitAppend hs
      let hs₀ := (HList.splitAppend hs).1
      let hrest := (HList.splitAppend hs).2
      have hl_r :
          HList.cast (graftChildrenWit_leaves_cs' (GraftChildrenWit.head c c' rest pref suff₀ hc)).symm
            (HList.append hp (HList.append hm (HList.append hs₀ hrest))) =
          HList.append (HList.cast (graftWit_leaves_r hc).symm
            (HList.append hp (HList.append hm hs₀))) hrest := by
        have hstep1 := (HList.cast_trans
          (by simp [List.append_assoc] : pref ++ (leaves u ++ (suff₀ ++ leavesList rest)) = (pref ++ (leaves u ++ suff₀)) ++ leavesList rest)
          (congrArg (· ++ leavesList rest) (graftWit_leaves_r hc).symm)
          (HList.append hp (HList.append hm (HList.append hs₀ hrest)))).symm
        have hstep2 := congrArg
          (HList.cast (congrArg (· ++ leavesList rest) (graftWit_leaves_r hc).symm))
          (HList.append_mid_assoc hp hm hs₀ hrest)
        have hstep3 := HList.cast_append_eq
          (congrArg (· ++ leavesList rest) (graftWit_leaves_r hc).symm)
          (graftWit_leaves_r hc).symm rfl
          (HList.append hp (HList.append hm hs₀)) hrest
        exact hstep1.trans (hstep2.trans hstep3)
      have hl_t : ∀ v : alg.Val (treeOutput u),
          HList.cast (graftChildrenWit_leaves_cs (GraftChildrenWit.head c c' rest pref suff₀ hc)).symm
            (HList.append hp (.cons v (HList.append hs₀ hrest))) =
          HList.append (HList.cast (graftWit_leaves_t hc).symm
            (HList.append hp (.cons v hs₀))) hrest := fun v => by
        have hstep1 := (HList.cast_trans
          (by simp [List.append_assoc] : pref ++ (treeOutput u :: (suff₀ ++ leavesList rest)) = (pref ++ (treeOutput u :: suff₀)) ++ leavesList rest)
          (congrArg (· ++ leavesList rest) (graftWit_leaves_t hc).symm)
          (HList.append hp (.cons v (HList.append hs₀ hrest)))).symm
        have hstep2 := congrArg
          (HList.cast (congrArg (· ++ leavesList rest) (graftWit_leaves_t hc).symm))
          (HList.append_cons_assoc hp v hs₀ hrest)
        have hstep3 := HList.cast_append_eq
          (congrArg (· ++ leavesList rest) (graftWit_leaves_t hc).symm)
          (graftWit_leaves_t hc).symm rfl
          (HList.append hp (.cons v hs₀)) hrest
        exact hstep1.trans (hstep2.trans hstep3)
      have hl_r' :
          HList.cast (graftChildrenWit_leaves_cs' (GraftChildrenWit.head c c' rest pref suff₀ hc)).symm
            (HList.append hp (HList.append hm hs)) =
          HList.append (HList.cast (graftWit_leaves_r hc).symm
            (HList.append hp (HList.append hm hs₀))) hrest := by
        simpa [hs₀, hrest, hs_eq] using hl_r
      have hl_t' : ∀ v : alg.Val (treeOutput u),
          HList.cast (graftChildrenWit_leaves_cs (GraftChildrenWit.head c c' rest pref suff₀ hc)).symm
            (HList.append hp (.cons v hs)) =
          HList.append (HList.cast (graftWit_leaves_t hc).symm
            (HList.append hp (.cons v hs₀))) hrest := fun v => by
        simpa [hs₀, hrest, hs_eq] using hl_t v
      rw [hl_r', evalChildren_split_left alg (graftWit_wellTyped hc hwc hu) hwrest ctx]
      have ih := evalTree_graftWit alg hc hwc hu ctx hp hm hs₀
      cases hru : evalTree alg u hu ctx hm with
      | none =>
        rw [hru] at ih
        cases hrc : evalTree alg c' (graftWit_wellTyped hc hwc hu) ctx
            (HList.cast (graftWit_leaves_r hc).symm (HList.append hp (HList.append hm hs₀))) with
        | none => simp
        | some vc' =>
          rw [hrc] at ih
          cases ih
      | some v =>
        rw [hru] at ih
        dsimp only at ih ⊢
        rw [hl_t' v, evalChildren_split_left alg hwc hwrest ctx]
        cases hrc : evalTree alg c' (graftWit_wellTyped hc hwc hu) ctx
            (HList.cast (graftWit_leaves_r hc).symm (HList.append hp (HList.append hm hs₀))) with
        | none =>
          rw [hrc] at ih
          simp only [Option.map_none] at ih
          rw [← ih]
          simp
        | some vc' =>
          rw [hrc] at ih
          simp only [Option.map_some] at ih
          rw [← ih]
          cases evalChildren alg rest hwrest ctx hrest with
          | none => simp
          | some vr =>
            simp only [Option.map_some]
            congr 1
            exact HList.cast_cons_head (graftWit_output hc) vc' vr
    | tail c rest rest' pref₀ suff hrest =>
      rcases hwt with ⟨hwc, hwrest⟩
      have hp_eq : (HList.splitAppend hp).1.append (HList.splitAppend hp).2 = hp :=
        HList.append_splitAppend hp
      let hc_in := (HList.splitAppend hp).1
      let hp₀ := (HList.splitAppend hp).2
      have hl_r :
          HList.cast (graftChildrenWit_leaves_cs' (GraftChildrenWit.tail c rest rest' pref₀ suff hrest)).symm
            (HList.append (HList.append hc_in hp₀) (HList.append hm hs)) =
          HList.append hc_in (HList.cast (graftChildrenWit_leaves_cs' hrest).symm
            (HList.append hp₀ (HList.append hm hs))) := by
        have hstep1 := (HList.cast_trans
          (List.append_assoc (leaves c) pref₀ (leaves u ++ suff))
          (congrArg (leaves c ++ ·) (graftChildrenWit_leaves_cs' hrest).symm)
          (HList.append (HList.append hc_in hp₀) (HList.append hm hs))).symm
        have hstep2 := congrArg
          (HList.cast (congrArg (leaves c ++ ·) (graftChildrenWit_leaves_cs' hrest).symm))
          (HList.append_assoc_cast hc_in hp₀ (HList.append hm hs))
        have hstep3 := HList.cast_append_eq
          (congrArg (leaves c ++ ·) (graftChildrenWit_leaves_cs' hrest).symm)
          rfl (graftChildrenWit_leaves_cs' hrest).symm
          hc_in (HList.append hp₀ (HList.append hm hs))
        exact hstep1.trans (hstep2.trans hstep3)
      have hl_t : ∀ v : alg.Val (treeOutput u),
          HList.cast (graftChildrenWit_leaves_cs (GraftChildrenWit.tail c rest rest' pref₀ suff hrest)).symm
            (HList.append (HList.append hc_in hp₀) (.cons v hs)) =
          HList.append hc_in (HList.cast (graftChildrenWit_leaves_cs hrest).symm
            (HList.append hp₀ (.cons v hs))) := fun v => by
        have hstep1 := (HList.cast_trans
          (List.append_assoc (leaves c) pref₀ (treeOutput u :: suff))
          (congrArg (leaves c ++ ·) (graftChildrenWit_leaves_cs hrest).symm)
          (HList.append (HList.append hc_in hp₀) (.cons v hs))).symm
        have hstep2 := congrArg
          (HList.cast (congrArg (leaves c ++ ·) (graftChildrenWit_leaves_cs hrest).symm))
          (HList.append_assoc_cast hc_in hp₀ (.cons v hs))
        have hstep3 := HList.cast_append_eq
          (congrArg (leaves c ++ ·) (graftChildrenWit_leaves_cs hrest).symm)
          rfl (graftChildrenWit_leaves_cs hrest).symm
          hc_in (HList.append hp₀ (.cons v hs))
        exact hstep1.trans (hstep2.trans hstep3)
      have hl_r' :
          HList.cast (graftChildrenWit_leaves_cs' (GraftChildrenWit.tail c rest rest' pref₀ suff hrest)).symm
            (HList.append hp (HList.append hm hs)) =
          HList.append hc_in (HList.cast (graftChildrenWit_leaves_cs' hrest).symm
            (HList.append hp₀ (HList.append hm hs))) := by
        simpa [hc_in, hp₀, hp_eq] using hl_r
      have hl_t' : ∀ v : alg.Val (treeOutput u),
          HList.cast (graftChildrenWit_leaves_cs (GraftChildrenWit.tail c rest rest' pref₀ suff hrest)).symm
            (HList.append hp (.cons v hs)) =
          HList.append hc_in (HList.cast (graftChildrenWit_leaves_cs hrest).symm
            (HList.append hp₀ (.cons v hs))) := fun v => by
        simpa [hc_in, hp₀, hp_eq] using hl_t v
      rw [hl_r', evalChildren_split_left alg hwc (graftChildrenWit_wellTyped hrest hwrest hu) ctx]
      have ih := evalChildren_graftChildrenWit alg hrest hwrest hu ctx hp₀ hm hs
      cases hru : evalTree alg u hu ctx hm with
      | none =>
        rw [hru] at ih
        cases hec : evalChildren alg rest' (graftChildrenWit_wellTyped hrest hwrest hu) ctx
            (HList.cast (graftChildrenWit_leaves_cs' hrest).symm
              (HList.append hp₀ (HList.append hm hs))) with
        | none =>
          cases evalTree alg c hwc ctx hc_in <;> simp
        | some vr' =>
          rw [hec] at ih
          cases ih
      | some v =>
        rw [hru] at ih
        dsimp only at ih ⊢
        rw [hl_t' v, evalChildren_split_left alg hwc hwrest ctx]
        cases hcval : evalTree alg c hwc ctx hc_in with
        | none => simp
        | some vc =>
          cases hec : evalChildren alg rest' (graftChildrenWit_wellTyped hrest hwrest hu) ctx
              (HList.cast (graftChildrenWit_leaves_cs' hrest).symm
                (HList.append hp₀ (HList.append hm hs))) with
          | none =>
            rw [hec] at ih
            simp only [Option.map_none] at ih
            rw [← ih]
            simp
          | some vr' =>
            rw [hec] at ih
            simp only [Option.map_some] at ih
            rw [← ih]
            simp only [Option.map_some]
            congr 1
            have hmo := graftChildrenWit_map_output hrest
            rw [HList.cast_cons hmo vc vr']
end

/-- Direct `graftAt` corollary of `evalTree_graftWit`: every successful
    `graftAt t i u = some r` satisfies the full compositional substitution law! -/
theorem evalTree_graftAt {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    {t u r : PlanarTree} {i : Nat}
    (ht : WellTyped t) (hu : WellTyped u) (hg : graftAt t i u = some r) :
    ∃ (pref suff : List Colour) (hw : GraftWit u t r pref suff),
      pref.length = i ∧
      ∀ (ctx : Ctx) (hp : HList alg.Val pref) (hm : HList alg.Val (leaves u)) (hs : HList alg.Val suff),
        (evalTree alg r (graftWit_wellTyped hw ht hu) ctx
          (HList.cast (graftWit_leaves_r hw).symm (HList.append hp (HList.append hm hs)))).map
          (fun x => graftWit_output hw ▸ x) =
        match evalTree alg u hu ctx hm with
        | none => none
        | some v =>
          evalTree alg t ht ctx
            (HList.cast (graftWit_leaves_t hw).symm (HList.append hp (.cons v hs))) := by
  obtain ⟨pref, suff, hw, hlen⟩ := graftAt_to_graftWit hg
  exact ⟨pref, suff, hw, hlen, fun ctx hp hm hs => evalTree_graftWit alg hw ht hu ctx hp hm hs⟩

/- Exact tree terms custody under grafting: `treeTerms` of a grafted tree collects
   the `Terms` of both `t` and `u`. -/
mutual
  theorem mem_treeTerms_graftAt {t u r : PlanarTree} {i : Nat} {s : String}
      (hg : graftAt t i u = some r) :
      s ∈ (treeTerms r).holdsOn ↔ s ∈ (treeTerms t).holdsOn ∨ s ∈ (treeTerms u).holdsOn := by
    cases t with
    | leaf c =>
      cases i with
      | zero =>
        simp only [graftAt] at hg
        split at hg
        · cases hg; simp [treeTerms, Terms.empty]
        · cases hg
      | succ i' => simp [graftAt] at hg
    | node op cs =>
      simp only [graftAt] at hg
      cases hcs : graftChildren cs i u with
      | none => simp [hcs] at hg
      | some cs' =>
        simp [hcs] at hg
        cases hg
        simp only [treeTerms, Terms.combine, List.mem_append, mem_treeTermsList_graftChildren hcs, or_assoc]

  theorem mem_treeTermsList_graftChildren {cs cs' : List PlanarTree} {u : PlanarTree}
      {i : Nat} {s : String} (hg : graftChildren cs i u = some cs') :
      s ∈ (treeTermsList cs').holdsOn ↔
        s ∈ (treeTermsList cs).holdsOn ∨ s ∈ (treeTerms u).holdsOn := by
    cases cs with
    | nil => simp [graftChildren] at hg
    | cons c rest =>
      simp only [graftChildren] at hg
      split at hg
      · cases hc : graftAt c i u with
        | none => simp [hc] at hg
        | some c' =>
          simp [hc] at hg
          cases hg
          simp only [treeTermsList, Terms.combine, List.mem_append, mem_treeTerms_graftAt hc]
          constructor
          · rintro ((ht | hu) | hr)
            · exact Or.inl (Or.inl ht)
            · exact Or.inr hu
            · exact Or.inl (Or.inr hr)
          · rintro ((ht | hr) | hu)
            · exact Or.inl (Or.inl ht)
            · exact Or.inr hr
            · exact Or.inl (Or.inr hu)
      · cases hrest : graftChildren rest (i - (leaves c).length) u with
        | none => simp [hrest] at hg
        | some rest' =>
          simp [hrest] at hg
          cases hg
          simp only [treeTermsList, Terms.combine, List.mem_append, mem_treeTermsList_graftChildren hrest, or_assoc]
end

/-- **R10 Unary Bridge Theorem**: Lifting a unary `OperadOp` (`inputs = [cIn]`, `output = cOut`)
    to a `SkillDecl`, sequential grafting `t ∘_0 u` in `Planar.graftAt` agrees identically with
    `composeSkill` on the underlying partial transformations! -/
def opAsUnarySkill {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    (op : OperadOp) (cIn cOut : Colour) (hin : op.inputs = [cIn]) (hout : op.output = cOut) :
    SkillDecl Ctx (alg.Val cIn) (alg.Val cOut) where
  name := op.name
  pre := fun _ _ => True
  run := fun ctx x =>
    match alg.interp op ctx (HList.cast hin.symm (.cons x .nil)) with
    | none => none
    | some y => some (hout ▸ y)
  post := fun _ _ _ => True
  preserves := fun _ _ _ => True
  terms := op.terms

private theorem evalTree_unary_node_eq {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    (op : OperadOp) (c : PlanarTree) (hwf : OpWellFormed op) (hwc : WellTyped c)
    (hmap : [treeOutput c] = op.inputs) (ctx : Ctx)
    (xs : HList alg.Val (leaves (.node op [c]))) :
    evalTree alg (.node op [c]) ⟨hwf, hmap, hwc, trivial⟩ ctx xs =
      match evalTree alg c hwc ctx (HList.cast (List.append_nil (leaves c)) xs) with
      | none => none
      | some v => alg.interp op ctx (HList.cast hmap (.cons v .nil)) := by
  have hxs : HList.append (HList.cast (List.append_nil (leaves c)) xs) (HList.nil (F := alg.Val)) = xs := by
    have h := HList.append_splitAppend xs
    have h2 : (HList.splitAppend xs).2 = .nil := by cases (HList.splitAppend xs).2; rfl
    have h1 : (HList.splitAppend xs).1 = HList.cast (List.append_nil (leaves c)) xs := by
      have ha : HList.append (HList.splitAppend xs).1 .nil = xs := by rw [← h2]; exact h
      have := congrArg (HList.cast (List.append_nil (leaves c))) ha
      rw [HList.append_nil] at this
      exact this
    rw [← h1, ← h2]
    exact h
  have h_ec := evalChildren_split_left alg hwc (by trivial : WellTypedList []) ctx
    (HList.cast (List.append_nil (leaves c)) xs) .nil
  dsimp only [evalTree]
  rw [evalChildren_congr_input alg [c] ⟨hwc, trivial⟩ ctx hxs.symm]
  have h_ec' :
      evalChildren alg [c] ⟨hwc, trivial⟩ ctx
        (HList.append (HList.cast (List.append_nil (leaves c)) xs) .nil) =
      match evalTree alg c hwc ctx (HList.cast (List.append_nil (leaves c)) xs) with
      | none => none
      | some v => some (.cons v .nil) := by
    exact h_ec.trans (by
      cases evalTree alg c hwc ctx (HList.cast (List.append_nil (leaves c)) xs) <;> rfl)
  have h_step := congrArg
    (fun o => match o with
              | none => none
              | some vals => alg.interp op ctx (HList.cast hmap vals)) h_ec'
  refine h_step.trans ?_
  cases evalTree alg c hwc ctx (HList.cast (List.append_nil (leaves c)) xs) <;> rfl

theorem evalTree_unary_graft_eq_composeSkill {Ctx : Type} (alg : PlanarSemanticAlgebra Ctx)
    (op₁ op₂ : OperadOp) (cA cB cC : Colour)
    (hwf₁ : OpWellFormed op₁) (hwf₂ : OpWellFormed op₂)
    (hIn₁ : op₁.inputs = [cB]) (hOut₁ : op₁.output = cC)
    (hIn₂ : op₂.inputs = [cA]) (hOut₂ : op₂.output = cB)
    (ctx : Ctx) (x : alg.Val cA) :
    let t₁ : PlanarTree := .node op₁ [.leaf cB]
    let t₂ : PlanarTree := .node op₂ [.leaf cA]
    let compT : PlanarTree := .node op₁ [.node op₂ [.leaf cA]]
    have ht₁ : WellTyped t₁ := ⟨hwf₁, by simp [treeOutput, hIn₁], trivial, trivial⟩
    have ht₂ : WellTyped t₂ := ⟨hwf₂, by simp [treeOutput, hIn₂], trivial, trivial⟩
    have hg : graftAt t₁ 0 t₂ = some compT := by
      simp [t₁, t₂, compT, graftAt, graftChildren, leaves, treeOutput, hOut₂]
    (evalTree alg compT (graftAt_wellTyped ht₁ ht₂ hg) ctx (.cons x .nil)).map (fun y => hOut₁ ▸ y) =
      (composeSkill (opAsUnarySkill alg op₂ cA cB hIn₂ hOut₂)
                    (opAsUnarySkill alg op₁ cB cC hIn₁ hOut₁)
                    (op₂.name ++ ";" ++ op₁.name)).run ctx x := by
  intro t₁ t₂ compT ht₁ ht₂ hg
  rcases op₁ with ⟨id1, nm1, ins1, out1, pol1, res1, wg1, tm1, isId1⟩
  rcases op₂ with ⟨id2, nm2, ins2, out2, pol2, res2, wg2, tm2, isId2⟩
  dsimp only at hIn₁ hOut₁ hIn₂ hOut₂
  subst hIn₁ hOut₁ hIn₂ hOut₂
  have ht2_eval :
      evalTree alg t₂ ht₂ ctx (.cons x .nil) =
      alg.interp ⟨id2, nm2, [cA], out2, pol2, res2, wg2, tm2, isId2⟩ ctx (.cons x .nil) := by
    exact evalTree_unary_node_eq alg ⟨id2, nm2, [cA], out2, pol2, res2, wg2, tm2, isId2⟩
      (.leaf cA) hwf₂ trivial rfl ctx (.cons x .nil)
  have hcomp_eval :
      evalTree alg compT (graftAt_wellTyped ht₁ ht₂ hg) ctx (.cons x .nil) =
      match evalTree alg t₂ ht₂ ctx (.cons x .nil) with
      | none => none
      | some b => alg.interp ⟨id1, nm1, [out2], out1, pol1, res1, wg1, tm1, isId1⟩ ctx (.cons b .nil) := by
    exact evalTree_unary_node_eq alg ⟨id1, nm1, [out2], out1, pol1, res1, wg1, tm1, isId1⟩
      t₂ hwf₁ ht₂ rfl ctx (.cons x .nil)
  rw [hcomp_eval, ht2_eval]
  dsimp only [composeSkill, opAsUnarySkill, Option.map, HList.cast]
  cases alg.interp ⟨id2, nm2, [cA], out2, pol2, res2, wg2, tm2, isId2⟩ ctx (.cons x .nil) with
  | none => rfl
  | some b =>
    dsimp only
    cases alg.interp ⟨id1, nm1, [out2], out1, pol1, res1, wg1, tm1, isId1⟩ ctx (.cons b .nil) <;> rfl

/-- **R10 Operad-to-Skill Kernel Bridge**: Checked composition `composeAt` in the Moscow
    planar kernel preserves well-typedness, `AgentSlice` containment, non-expansion,
    and `AuthorityEffect.none`. -/
theorem planar_compose_sound {t u r : PlanarTree} {i : Nat}
    (h : composeAt t i u = Except.ok r) :
    WellTyped t ∧ WellTyped u ∧ graftAt t i u = some r ∧ WellTyped r :=
  composeAt_ok_sound h

theorem planar_graft_preserves_slice_and_contractive
    (s : AgentSlice) (delta : OperadOp → Int) {t u r : PlanarTree} {i : Nat}
    (hGraft : graftAt t i u = some r)
    (htSlice : TreeInSlice s t) (huSlice : TreeInSlice s u)
    (htCon : treeDeltaPhi delta t ≤ 0) (huCon : treeDeltaPhi delta u ≤ 0) :
    TreeInSlice s r ∧ treeDeltaPhi delta r ≤ 0 := by
  refine ⟨graftAt_preserves_slice s t u r i htSlice huSlice hGraft, ?_⟩
  rw [treeDeltaPhi_graftAt delta hGraft]
  omega

/-- Toy domain carrier illustrating exact rational vs. lossy float presentation. -/
structure NumericCarrier where
  exactTag : Bool
  num      : Int
  den      : Int
  deriving Repr, DecidableEq

/-- `skillApprox` returns a rounded carrier (`exactTag = false`). -/
def skillApprox : SkillDecl Unit NumericCarrier NumericCarrier where
  name := "silently_round_to_float"
  pre := fun _ x => x.den ≠ 0
  run := fun _ x => some { exactTag := false, num := x.num, den := 1 }
  post := fun _ _ y => y.den = 1
  preserves := fun _ _ y => y.den ≠ 0
  terms := Terms.empty

/-- `skillExactCertify` requires `x.exactTag = true`. -/
def skillExactCertify : SkillDecl Unit NumericCarrier Bool where
  name := "certify_exact_invariant"
  pre := fun _ x => x.exactTag = true ∧ x.den ≠ 0
  run := fun _ x => if x.exactTag then some (x.num ≠ 0) else none
  post := fun _ x ok => ok = (x.num ≠ 0) ∧ x.exactTag = true
  preserves := fun _ x _ => x.exactTag = true
  terms := Terms.empty

theorem skillApprox_locally_sound : skillApprox.Sound := by
  intro _ x y _ hRun
  simp [skillApprox] at hRun
  cases hRun
  exact ⟨rfl, by simp [skillApprox]⟩

theorem skillExactCertify_locally_sound : skillExactCertify.Sound := by
  intro _ x ok hPre hRun
  simp [skillExactCertify] at hRun hPre
  rcases hRun with ⟨hex, hdec⟩
  cases ok <;> simp_all [skillExactCertify]

/-- **Theorem 4 (Hidden intermediate obligation breaks composite)**:
    Individually `skillApprox` and `skillExactCertify` are partially sound, yet their
    composition fails because `skillApprox` breaks `skillExactCertify.pre`. -/
theorem hidden_intermediate_obligation_breaks_composite :
    skillApprox.Sound ∧
    skillExactCertify.Sound ∧
    ¬ InterfaceCompat skillApprox skillExactCertify ∧
    (∃ x, skillApprox.pre () x ∧
      (composeSkill skillApprox skillExactCertify "approx_then_certify").run () x = none) := by
  refine ⟨skillApprox_locally_sound, skillExactCertify_locally_sound, ?_, ?_⟩
  · intro hCompat
    let inp : NumericCarrier := { exactTag := true, num := 1, den := 3 }
    have hPre : skillApprox.pre () inp := by simp [skillApprox, inp]
    have hRun : skillApprox.run () inp = some { exactTag := false, num := 1, den := 1 } := rfl
    have hNext := hCompat () inp { exactTag := false, num := 1, den := 1 } hPre hRun
    simp [skillExactCertify] at hNext
  · refine ⟨{ exactTag := true, num := 1, den := 3 }, ?_, rfl⟩
    simp [skillApprox]

/-- **Theorem 12a (Locally valid rules can be globally incompatible)**. -/
theorem local_valid_rules_globally_incompatible :
    let r₁ : ScopedRule Unit Bool :=
      { ruleId := "require_true", modality := .invariantConstraint
      , scope := fun _ => True, holds := fun _ b => b = true, terms := Terms.empty }
    let r₂ : ScopedRule Unit Bool :=
      { ruleId := "require_false", modality := .prohibition
      , scope := fun _ => True, holds := fun _ b => b = false, terms := Terms.empty }
    (∃ b, r₁.holds () b) ∧ (∃ b, r₂.holds () b) ∧ (¬ ∃ b, r₁.holds () b ∧ r₂.holds () b) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨b, h1, h2⟩
  cases b <;> simp_all

/-- **Theorem 12b (Locally valid subtrees can violate a global slice/wing contract)**. -/
def opInTechne : OperadOp :=
  { id := 1, name := "techne_stage", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .contractive, wing := .techne
  , terms := Terms.empty, isIdentity := false }

def opInOoutwire : OperadOp :=
  { id := 2, name := "ooutwire_stage", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .contractive, wing := .ooutwire
  , terms := Terms.empty, isIdentity := false }

def treeInTechne : PlanarTree := .node opInTechne [.leaf .state]
def treeInOoutwire : PlanarTree := .node opInOoutwire [.leaf .state]

def sliceTechne : AgentSlice :=
  { agentId := "techne_only", allowedWings := [.techne], licensedOpIds := [1, 2]
  , allowedInputs := [.state], allowedOutputs := [.state] }

def sliceOoutwire : AgentSlice :=
  { agentId := "ooutwire_only", allowedWings := [.ooutwire], licensedOpIds := [1, 2]
  , allowedInputs := [.state], allowedOutputs := [.state] }

theorem local_valid_trees_violate_global_slice :
    WellTyped treeInTechne ∧
    WellTyped treeInOoutwire ∧
    TreeInSlice sliceTechne treeInTechne ∧
    TreeInSlice sliceOoutwire treeInOoutwire ∧
    ∃ merged, graftAt treeInTechne 0 treeInOoutwire = some merged ∧
      WellTyped merged ∧
      ¬ TreeInSlice sliceTechne merged := by
  refine ⟨(wellTypedBool_iff treeInTechne).mp rfl, (wellTypedBool_iff treeInOoutwire).mp rfl, ?_, ?_, ?_⟩
  · intro op hMem
    simp [treeInTechne, treeOps, treeOpsList] at hMem
    subst hMem
    exact ⟨by decide, by decide, fun _ hc => by simp [opInTechne] at hc; subst hc; decide, by decide⟩
  · intro op hMem
    simp [treeInOoutwire, treeOps, treeOpsList] at hMem
    subst hMem
    exact ⟨by decide, by decide, fun _ hc => by simp [opInOoutwire] at hc; subst hc; decide, by decide⟩
  · refine ⟨.node opInTechne [.node opInOoutwire [.leaf .state]], rfl, (wellTypedBool_iff _).mp rfl, ?_⟩
    intro hSlice
    have hMem : opInOoutwire ∈ treeOps (.node opInTechne [.node opInOoutwire [.leaf .state]]) := by
      simp [treeOps, treeOpsList]
    have hw : opInOoutwire.wing ∈ sliceTechne.allowedWings := (hSlice opInOoutwire hMem).1
    simp [sliceTechne, opInOoutwire] at hw

/-! ## §3. Negative Counterparts, Anti-Rule Analysis, Repair Correctness & Anti-Patterns (R05–R07) -/

/-- **R05 repaired**: Prohibitions negate a predicate named `forbidden` (NOT `permitted`).
    No irreducible `AntiRule` primitive is introduced in this design (scoped architectural
    decision supported by represented cases). -/
def prohibitionRule {Ctx Trace : Type}
    (id : String) (scope : Ctx → Prop) (forbidden : Ctx → Trace → Prop)
    (terms : Terms) : ScopedRule Ctx Trace where
  ruleId := id
  modality := .prohibition
  scope := scope
  holds := fun c t => ¬ forbidden c t
  terms := terms

theorem prohibitionRule_iff_not_forbidden {Ctx Trace : Type}
    (id : String) (scope : Ctx → Prop) (forbidden : Ctx → Trace → Prop) (terms : Terms)
    (c : Ctx) (t : Trace) :
    (prohibitionRule id scope forbidden terms).holds c t ↔ ¬ forbidden c t := Iff.rfl

def contextualDefeaterRule {Ctx Trace : Type}
    (id : String) (base : ScopedRule Ctx Trace)
    (exception : Ctx → Trace → Prop) : ScopedRule Ctx Trace where
  ruleId := id
  modality := .contextualDefeater
  scope := base.scope
  holds := fun c t => ¬ exception c t → base.holds c t
  terms := base.terms

/-- Normative violation witness. Shares the exact witness shape `scope c ∧ ¬ P c t` with
    `ClaimRefutation`; the distinction is **semantic/epistemic** (violating a norm does not
    repeal it), not a difference in witness structure (R05). -/
structure RuleViolation {Ctx Trace : Type} (r : ScopedRule Ctx Trace) where
  ctx    : Ctx
  trace  : Trace
  hScope : r.scope ctx
  hFails : ¬ r.holds ctx trace

/-- Descriptive refutation witness for a universal claim `∀ c t, scope c → claim c t`. -/
structure ClaimRefutation (Ctx Trace : Type) (scope : Ctx → Prop) (claim : Ctx → Trace → Prop) where
  ctx      : Ctx
  trace    : Trace
  hScope   : scope ctx
  hCounter : ¬ claim ctx trace

theorem claimRefutation_refutes_universal {Ctx Trace : Type}
    {scope : Ctx → Prop} {claim : Ctx → Trace → Prop}
    (w : ClaimRefutation Ctx Trace scope claim) :
    ¬ (∀ c t, scope c → claim c t) := by
  intro hAll
  exact w.hCounter (hAll w.ctx w.trace w.hScope)

/-- Normative violation vs. descriptive refutation on the same witness `false`. -/
theorem rule_violation_vs_refutation_distinct :
    let normExact : ScopedRule Unit Bool :=
      { ruleId := "preserve_exact_arithmetic", modality := .invariantConstraint
      , scope := fun _ => True, holds := fun _ isExact => isExact = true, terms := Terms.empty }
    let v : RuleViolation normExact :=
      { ctx := (), trace := false, hScope := trivial, hFails := by decide }
    (∃ compliant, normExact.holds () compliant) ∧
    (¬ normExact.holds () v.trace) ∧
    (¬ ∀ (_c : Unit) (b : Bool), True → b = true) := by
  refine ⟨⟨true, rfl⟩, by decide, ?_⟩
  exact claimRefutation_refutes_universal
    { ctx := (), trace := false, hScope := trivial, hCounter := by decide }

/-- Target D (Anti-Skill): Composite EIS artifact unifying failure class, subject-preserving
    interrogative detector (`NodeAntiOp`), optional proposed repair (`CorrectiveOp`),
    and deterministic dual-control fixture. -/
structure AntiSkillUnit where
  id             : String
  failureClass   : String
  detector       : NodeAntiOp
  hInterrogative : detector.isInterrogative
  proposedRepair : Option CorrectiveOp
  dualControl    : DualControlFixture
  terms          : Terms

def defectDetector : NodeAntiOp where
  detectorId := 7
  name := "reject_99_defect"
  polarity := .minus
  checkOp := fun op => if op.id == 99 then some RefusalCode.authorityViolation else none

def opDefect99 : OperadOp :=
  { id := 99, name := "defective_float_step", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .dilative, wing := .techne
  , terms := Terms.empty, isIdentity := false }

def opValidA : OperadOp :=
  { id := 10, name := "candidate_a", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .contractive, wing := .techne
  , terms := Terms.empty, isIdentity := false }

def opValidB : OperadOp :=
  { id := 11, name := "candidate_b", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .contractive, wing := .techne
  , terms := Terms.empty, isIdentity := false }

/-- **R06 countermodel op**: identical `.dilative` semantic defect as `opDefect99`,
    only `id` renamed from `99` to `10` to spoof `defectDetector`. -/
def opSpoofedRename : OperadOp :=
  { id := 10, name := "defective_float_step_renamed", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .dilative, wing := .techne
  , terms := Terms.empty, isIdentity := false }

def obstructedSubject : PlanarTree := .node opDefect99 [.leaf .state]

def failedRepairOp : CorrectiveOp where
  opId := 501
  name := "cosmetic_rename_leaving_99"
  proposeCandidate := fun _ _ => .node opDefect99 [.leaf .state]
  terms := Terms.empty

/-- **Theorem 6 (Detection does not imply successful repair)**. -/
theorem detection_does_not_imply_repair :
    let proposal := failedRepairOp.run obstructedSubject
      (evaluateInterrogative [defectDetector] .vertex obstructedSubject).2
    screenTree [defectDetector] obstructedSubject = .refused .authorityViolation ∧
    proposal.authorityEffect = .none ∧
    proposal.originalSubject = obstructedSubject ∧
    screenTree [defectDetector] proposal.candidateTree = .refused .authorityViolation :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **R06 renamed honestly**: two distinct well-typed trees with matching output colour
    both clear `defectDetector`. Does NOT establish repair optimality or obstruction removal. -/
theorem detector_cleared_wellTyped_non_unique :
    let rA : PlanarTree := .node opValidA [.leaf .state]
    let rB : PlanarTree := .node opValidB [.leaf .state]
    rA ≠ rB ∧
    WellTyped rA ∧ WellTyped rB ∧
    treeOutput rA = .state ∧ treeOutput rB = .state ∧
    screenTree [defectDetector] rA = .cleared ∧
    screenTree [defectDetector] rB = .cleared := by
  refine ⟨?_, (wellTypedBool_iff _).mp rfl, (wellTypedBool_iff _).mp rfl, rfl, rfl, rfl, rfl⟩
  intro hEq
  cases hEq

/-- **R06 Repair Correctness Contract**: explicitly separates detector clearance,
    structural validity, obstruction removal, and preservation of prior demands.
    (Connects to `ANA-013-CODA` / `ANA-020-FIN-OBS-CALC` / `ANA-021-PROJ-OBS`.) -/
structure RepairCorrectnessContract (Subj Obs Demand : Type) where
  hasObstruction  : Subj → Obs → Prop
  obeysDemand     : Subj → Demand → Prop
  structuralValid : Subj → Prop
  detectorCleared : Subj → Prop

def IsAdmissibleRepair {Subj Obs Demand : Type}
    (c : RepairCorrectnessContract Subj Obs Demand)
    (orig : Subj) (obs : Obs) (cand : Subj) : Prop :=
  c.structuralValid cand ∧
  ¬ c.hasObstruction cand obs ∧
  (∀ d, c.obeysDemand orig d → c.obeysDemand cand d)

/-- Semantic residual-effect contract where `.dilative` constitutes the actual obstruction
    (independent of operation ID). -/
def treeHasDilativeOp (t : PlanarTree) : Prop :=
  ∃ op ∈ treeOps t, op.residualEffect = .dilative

def dilativeRepairContract : RepairCorrectnessContract PlanarTree Unit Colour where
  hasObstruction  := fun t _ => treeHasDilativeOp t
  obeysDemand     := fun t c => treeOutput t = c
  structuralValid := WellTyped
  detectorCleared := fun t => screenTree [defectDetector] t = .cleared

/-- **R06 Core Countermodel (`DetectorCleared(r) ⇏ ObstructionRemoved(r)`)**:
    Changing `opId` from `99` to `10` (`opSpoofedRename`) clears `defectDetector`
    and stays `WellTyped`, yet leaves the `.dilative` semantic obstruction intact,
    so it is NOT an admissible repair under `dilativeRepairContract`. -/
theorem rename_clears_detector_leaves_obstruction :
    let spoof : PlanarTree := .node opSpoofedRename [.leaf .state]
    dilativeRepairContract.detectorCleared spoof ∧
    dilativeRepairContract.structuralValid spoof ∧
    dilativeRepairContract.hasObstruction spoof () ∧
    ¬ IsAdmissibleRepair dilativeRepairContract obstructedSubject () spoof := by
  refine ⟨rfl, (wellTypedBool_iff _).mp rfl, ?_, ?_⟩
  · exact ⟨opSpoofedRename, by simp [treeOps, treeOpsList], rfl⟩
  · intro ⟨_, hNoObs, _⟩
    exact hNoObs ⟨opSpoofedRename, by simp [treeOps, treeOpsList], rfl⟩

/-- Target F (Anti-Pattern): Separates syntactic pattern indicator (Signal 1) from
    context-dependent harmfulness and obstruction witness. -/
structure AntiPatternRecognizer (Ctx Pres Obst : Type) where
  patternId   : String
  indicator   : Pres → Bool
  harmful     : Ctx → Pres → Bool
  obstruction : Ctx → Pres → Option Obst

inductive DemoContext where
  | approxDisplay : DemoContext
  | exactCertifier : DemoContext
  deriving Repr, DecidableEq

inductive DemoPres where
  | floatCast : DemoPres
  | divByZero : DemoPres
  deriving Repr, DecidableEq

def floatCastAntiPattern : AntiPatternRecognizer DemoContext DemoPres RefusalCode where
  patternId := "AP_FLOAT_CAST"
  indicator := fun p => match p with | .floatCast => true | .divByZero => false
  harmful := fun ctx p => match ctx, p with
    | .approxDisplay, .floatCast => false
    | .exactCertifier, .floatCast => true
    | _, .divByZero => true
  obstruction := fun ctx p => match ctx, p with
    | .approxDisplay, .floatCast => none
    | .exactCertifier, .floatCast => some .dilativeResidual
    | _, .divByZero => some .illTypedTree

theorem antipattern_context_dependent :
    floatCastAntiPattern.indicator .floatCast = true ∧
    floatCastAntiPattern.harmful .approxDisplay .floatCast = false ∧
    floatCastAntiPattern.obstruction .approxDisplay .floatCast = none ∧
    floatCastAntiPattern.harmful .exactCertifier .floatCast = true ∧
    floatCastAntiPattern.obstruction .exactCertifier .floatCast = some .dilativeResidual :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **R07 Actual Historical Composition (`A ∘ H := fun c => A (H c)`)**:
    Matches `omega_engine/moscow/operads/encyclopedia/patterns/README.md` §1 where
    `A : Pres → Option Wit` and `H : Pres → Pres`. -/
def antiComposeHelpful {Pres Wit : Type} (A : Pres → Option Wit) (H : Pres → Pres) :
    Pres → Option Wit :=
  fun c => A (H c)

/-- **R07 Refutation of Universal `A ∘ H = EMPTY`**:
    For the anti-pattern morphism `A := floatCastAntiPattern.obstruction .exactCertifier`
    and a benign refactoring endomorphism `H := id` (preserving the code AST),
    `(A ∘ H) .floatCast = some .dilativeResidual ≠ none`. -/
theorem anti_after_helpful_nonempty_countermodel :
    let A : DemoPres → Option RefusalCode := floatCastAntiPattern.obstruction .exactCertifier
    let H : DemoPres → DemoPres := id
    ∃ c : DemoPres, antiComposeHelpful A H c ≠ none :=
  ⟨.floatCast, by simp [antiComposeHelpful, floatCastAntiPattern]⟩

/-- **R07 Renamed Honestly**: Recognizer overlap (`∃ p, A(p) ∧ H(p)`), distinct from
    morphismic composition `A ∘ H`. -/
theorem anti_helpful_recognizer_overlap_nonempty :
    let antiHits : DemoPres → Bool := floatCastAntiPattern.indicator
    let helpfulMatch : DemoPres → Bool := fun p => match p with | .floatCast => true | .divByZero => false
    ∃ p : DemoPres, antiHits p = true ∧ helpfulMatch p = true :=
  ⟨.floatCast, rfl, rfl⟩

/-- **R07 True Non-Involution**: ANY recovery map `fromAnti : Bool → OperadOp` through the
    lossy single-bit detector `fun op => (defectDetector.checkOp op).isSome` fails to recover
    at least one of `opValidA` or `opValidB` (`opValidA ≠ opValidB`). -/
theorem lossy_detector_no_recovery_involution (fromAnti : Bool → OperadOp) :
    ∃ op : OperadOp, fromAnti (defectDetector.checkOp op).isSome ≠ op := by
  have hA : (defectDetector.checkOp opValidA).isSome = false := rfl
  have hB : (defectDetector.checkOp opValidB).isSome = false := rfl
  by_cases h : fromAnti false = opValidA
  · refine ⟨opValidB, ?_⟩
    rw [hB, h]
    decide
  · refine ⟨opValidA, ?_⟩
    rw [hA]
    exact h

theorem anti_involution_and_removal_countermodels :
    (opValidA ≠ opValidB ∧
      defectDetector.checkOp opValidA = none ∧
      defectDetector.checkOp opValidB = none) ∧
    (floatCastAntiPattern.indicator .divByZero = false ∧
      floatCastAntiPattern.harmful .exactCertifier .divByZero = true ∧
      floatCastAntiPattern.obstruction .exactCertifier .divByZero = some .illTypedTree) :=
  ⟨⟨by decide, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ## §4. Projection Obstruction Descent, EIS Provenance & Scoped Admission (R08–R09) -/

/-- **R08 (Elementary transfer under assumed equivalence)**: Explicitly fenced as
    unpacking the supplied iff assumption `hFaithful`. -/
theorem obstruction_iff_transfer {PresA PresB : Type}
    (enc : PresA → PresB) (ObstA : PresA → Prop) (ObstB : PresB → Prop)
    (hFaithful : ∀ a, ObstA a ↔ ObstB (enc a)) :
    (∀ a, ObstA a → ObstB (enc a)) ∧ (∀ a, ObstB (enc a) → ObstA a) :=
  ⟨fun a h => (hFaithful a).mp h, fun a h => (hFaithful a).mpr h⟩

/-- **R08 Obstruction Descent Criterion** (mirrors `Aleph.Obstruction.realized_fiber_decode_iff`
    at `fm/lean/Aleph/0.0.0.0.4.FiberObstruction.lean` for `Prop`-valued obstructions):
    `O : X → Prop` is constant on the fibers of `q : X → Y`. -/
def FiberConstantProp {X Y : Type} (q : X → Y) (O : X → Prop) : Prop :=
  ∀ x x', q x = q x' → (O x ↔ O x')

def ProjectionSetoid {X Y : Type} (q : X → Y) : Setoid X where
  r := fun a b => q a = q b
  iseqv := { refl := fun _ => rfl, symm := fun h => h.symm, trans := fun h1 h2 => h1.trans h2 }

abbrev RealizedProjFiber {X Y : Type} (q : X → Y) := Quotient (ProjectionSetoid q)

/-- **R08 Descent Theorem (Realized Fiber)**: An obstruction predicate `O : X → Prop`
    factors through the realized projection quotient `RealizedProjFiber q` iff it is
    constant on the fibers of `q`. -/
theorem obstruction_descends_realized_fiber_iff {X Y : Type}
    (q : X → Y) (O : X → Prop) :
    (∃ Obar : RealizedProjFiber q → Prop,
      ∀ x, Obar (Quotient.mk (ProjectionSetoid q) x) ↔ O x) ↔
    FiberConstantProp q O := by
  constructor
  · rintro ⟨Obar, hO⟩ x x' heq
    have hq : Quotient.mk (ProjectionSetoid q) x = Quotient.mk (ProjectionSetoid q) x' :=
      Quotient.sound heq
    exact (hO x).symm.trans (hq ▸ hO x')
  · intro hfc
    refine ⟨Quotient.lift O (fun a b hab => propext (hfc a b hab)), fun _ => Iff.rfl⟩

/-- **R08 Descent Extension with Section**: Given a right-inverse section `s : Y → X`,
    fiber constancy yields a factor `Obar : Y → Prop` on all of `Y`. -/
theorem obstruction_factors_of_fiber_constant_with_section {X Y : Type}
    (q : X → Y) (O : X → Prop) (s : Y → X) (hs : ∀ y, q (s y) = y)
    (hfc : FiberConstantProp q O) :
    ∃ Obar : Y → Prop, ∀ x, Obar (q x) ↔ O x :=
  ⟨fun y => O (s y), fun x => hfc (s (q x)) x (hs (q x))⟩

/-- **R08 Witnessed Obstruction Blocks Descent**: One colliding pair `(x, x')` with
    `q x = q x'`, `O x`, and `¬ O x'` rules out ANY `Obar : Y → Prop` factoring `O`. -/
theorem obstruction_pair_blocks_descent {X Y : Type}
    (q : X → Y) (O : X → Prop) {x x' : X}
    (hSame : q x = q x') (hOx : O x) (hNotOx' : ¬ O x') :
    ¬ ∃ Obar : Y → Prop, ∀ z, Obar (q z) ↔ O z := by
  rintro ⟨Obar, hO⟩
  have h1 : Obar (q x) := (hO x).mpr hOx
  rw [hSame] at h1
  exact hNotOx' ((hO x').mp h1)

theorem faithful_subcolour_erasure_preserves_graft {t u r : Subcolours.SubPlanarTree} {i : Nat}
    (h : Subcolours.graftAt t i u = some r) :
    Subcolours.graftAt (eraseTree t) i (eraseTree u) = some (eraseTree r) :=
  eraseTree_preserves_graftAt h

def lossyProject (c : NumericCarrier) : Int :=
  c.num / (if c.den = 0 then 1 else c.den)

/-- **Theorem 8 (Lossy projection blocks exactness obstruction descent)**. -/
theorem lossy_repr_breaks_witness_transfer :
    let validRat : NumericCarrier := { exactTag := true, num := 1, den := 3 }
    let badApprox : NumericCarrier := { exactTag := false, num := 0, den := 1 }
    lossyProject validRat = lossyProject badApprox ∧
    ¬ ∃ Obar : Int → Prop, ∀ c, Obar (lossyProject c) ↔ c.exactTag = true := by
  refine ⟨rfl, ?_⟩
  exact obstruction_pair_blocks_descent lossyProject (fun c => c.exactTag = true)
    (x := { exactTag := true, num := 1, den := 3 })
    (x' := { exactTag := false, num := 0, den := 1 })
    rfl rfl (by decide)

/-- **Theorem 9b (Policy model for two-signal + Treg supervision)**.
    Note: `τ = 2/5` (`5 * fp > 2 * total`, `total ≥ 3`) is **supplied policy**,
    not a derived optimal threshold (R09). -/
theorem antibody_two_signal_and_treg_scoping :
    (twoSignalScreen true false true).disposition = .diagnosticOnly ∧
    (twoSignalScreen true true false).disposition = .twoSignalCollapse ∧
    (twoSignalScreen true true true).disposition = .quarantine ∧
    (twoSignalScreen true true true).authorityEffect = .none ∧
    tregSupervise false true 3 5 .blockingGate = .diagnosticOnly :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

theorem treg_threshold_is_supplied_policy :
    tregTauNum = 2 ∧ tregTauDen = 5 ∧ tregMinSuppressions = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- Candidate admission lifecycle separating observations/fixtures from scoped admission. -/
inductive AdmissionStage where
  | observed  : AdmissionStage
  | candidate : AdmissionStage
  | evaluated : AdmissionStage
  | admitted  : AdmissionStage
  | suspended : AdmissionStage
  | retired   : AdmissionStage
  deriving Repr, DecidableEq

/-- **Policy-model submission (Boolean flags supplied by caller; see `ProvenanceWitness`
    for provenance-bound admission)**. -/
structure CandidateSubmission where
  id                  : String
  consensusCount      : Nat
  fixturePassCount    : Nat
  prMerged            : Bool
  independentVerified : Bool
  dualControlPassed   : Bool
  terms               : Terms
  deriving Repr, DecidableEq

/-- Scoped admitted record: strictly retains `AuthorityEffect.none` and `AuthorizedBy.none`. -/
structure AdmittedRecord where
  id              : String
  stage           : AdmissionStage
  terms           : Terms
  authorityEffect : AuthorityEffect
  authorizedBy    : AuthorizedBy
  deriving Repr, DecidableEq

def tryAdmitCandidate (c : CandidateSubmission) : Option AdmittedRecord :=
  if c.independentVerified && c.dualControlPassed then
    some { id := c.id, stage := .admitted, terms := c.terms
         , authorityEffect := .none, authorizedBy := .none }
  else
    none

theorem cannot_admit_without_independent_verification (c : CandidateSubmission)
    (hMissing : c.independentVerified = false ∨ c.dualControlPassed = false) :
    tryAdmitCandidate c = none := by
  rcases hMissing with h | h <;> simp [tryAdmitCandidate, h]

theorem consensus_fixture_pr_insufficient_witness :
    let hypedCandidate : CandidateSubmission :=
      { id := "cand_hyped", consensusCount := 1000, fixturePassCount := 500
      , prMerged := true, independentVerified := false, dualControlPassed := true
      , terms := Terms.empty }
    tryAdmitCandidate hypedCandidate = none := rfl

theorem admitted_always_authority_none {c : CandidateSubmission} {adm : AdmittedRecord}
    (hAdm : tryAdmitCandidate c = some adm) :
    adm.stage = .admitted ∧ adm.authorityEffect = .none ∧ adm.authorizedBy = .none := by
  unfold tryAdmitCandidate at hAdm
  split at hAdm
  · cases hAdm; exact ⟨rfl, rfl, rfl⟩
  · cases hAdm

/-- **R09 Provenance-Bearing Admission Witness** (mirrors binding fields in
    `omega_engine/crates_rs/omega_epistemic_immune_system/src/admission.rs`):
    replaces bare Boolean assertions with explicit identity, digest, producer/verifier
    separation, distinct control fixtures, and currency checks. -/
structure ProvenanceWitness where
  candidateId           : String
  candidateDigest       : String
  sourceManifestDigest  : String
  producerSystem        : String
  verifierSystem        : String
  positiveFixtureDigest : String
  negativeFixtureDigest : String
  evidenceCurrent       : Bool
  deriving Repr, DecidableEq

def validProvenanceBool (targetId targetDigest targetManifest : String)
    (w : ProvenanceWitness) : Bool :=
  (w.candidateId == targetId) &&
  (w.candidateDigest == targetDigest) &&
  (w.sourceManifestDigest == targetManifest) &&
  !(w.producerSystem == w.verifierSystem) &&
  !(w.positiveFixtureDigest == w.negativeFixtureDigest) &&
  w.evidenceCurrent

def tryAdmitWithProvenance (targetId targetDigest targetManifest : String)
    (w : ProvenanceWitness) (terms : Terms) : Option AdmittedRecord :=
  if validProvenanceBool targetId targetDigest targetManifest w then
    some { id := targetId, stage := .admitted, terms := terms
         , authorityEffect := .none, authorizedBy := .none }
  else
    none

theorem cannot_admit_same_producer_verifier (tid td tm : String)
    (w : ProvenanceWitness) (terms : Terms) (hSame : w.producerSystem = w.verifierSystem) :
    tryAdmitWithProvenance tid td tm w terms = none := by
  simp [tryAdmitWithProvenance, validProvenanceBool, hSame]

theorem cannot_admit_identical_fixtures (tid td tm : String)
    (w : ProvenanceWitness) (terms : Terms)
    (hSame : w.positiveFixtureDigest = w.negativeFixtureDigest) :
    tryAdmitWithProvenance tid td tm w terms = none := by
  simp [tryAdmitWithProvenance, validProvenanceBool, hSame]

theorem cannot_admit_stale_candidate (tid td tm : String)
    (w : ProvenanceWitness) (terms : Terms) (hMismatch : w.candidateDigest ≠ td) :
    tryAdmitWithProvenance tid td tm w terms = none := by
  have hbeq : (w.candidateDigest == td) = false := beq_eq_false_iff_ne.mpr hMismatch
  simp [tryAdmitWithProvenance, validProvenanceBool, hbeq]

theorem provenance_admitted_always_authority_none {tid td tm : String}
    {w : ProvenanceWitness} {terms : Terms} {adm : AdmittedRecord}
    (hAdm : tryAdmitWithProvenance tid td tm w terms = some adm) :
    adm.stage = .admitted ∧ adm.authorityEffect = .none ∧ adm.authorizedBy = .none := by
  unfold tryAdmitWithProvenance at hAdm
  split at hAdm
  · cases hAdm; exact ⟨rfl, rfl, rfl⟩
  · cases hAdm

end Ana054Operads.Foundations
