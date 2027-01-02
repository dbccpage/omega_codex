import Init
import OmegaEngine.Moscow.Operads
import Crosswalk
import PlanarGraftSystem

/-!
# ANA-005-OPERADS — Mathematical Foundations of Skills, Rules, Patterns & Failure Calculus

AuthorityEffect: None. authorized_by: None.

Reuses the sovereign `OmegaEngine.Moscow.Operads` kernel (`Colours`, `Planar`,
`Subcolours`, `Polarized`, `WolandSwarm`) and `Ana054Operads.moscowPlanarGraftSystem`
without duplicating operad mathematics.

Key structural findings formalized here:
1. Positive objects compress into three underlying roles (`PositiveRole`):
   - **Transformation** (`SkillDecl`: partial typed morphism `Ctx × In → Option Out`)
   - **Constraint** (`ScopedRule`: predicate `Ctx × Trace → Prop` over terms, distinct from meta-level `MetaRuleStep` R1/R2)
   - **Recognition** (`StructuralPattern`: classifier `Pres → Option Epitope`, Signal 1 only)
2. Negative counterparts (`AntiPatternRecognizer`, `AntiSkillUnit`, failure witnesses)
   are NOT algebraic duals or involutive complements of positive objects (`anti_involution_fails`).
3. **No irreducible `AntiRule` primitive is required**: prohibitions and contextual defeaters
   are constructors inside `ScopedRule`, while violations vs. universal-claim refutations
   live at the trace/witness level and are separated by finite model (`rule_violation_vs_refutation_distinct`).
4. **Epistemic Immune System (EIS)** operates over witnessed failures by separating
   detection (`NodeAntiOp`), two-signal confirmation (`twoSignalScreen`), false-positive
   supervision (`tregSupervise`), bounded repair proposal (`CorrectiveOp`), fail-closed
   gating (`evaluateGate4`), and scoped non-authoritative admission (`AuthorityEffect.none`).
-/

namespace Ana054Operads.Foundations

open OmegaEngine.Moscow.Operads
open OmegaEngine.Moscow.Operads.Polarized
open OmegaEngine.Moscow.Operads.Subcolours
open OmegaEngine.Moscow.Operads.WolandSwarm

/-! ## §1. Three Positive Roles: Transformation, Constraint, Recognition -/

/-- The three foundational positive mathematical roles into which `Skill`,
    `Rule`, and `Pattern` factor cleanly. -/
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

/-- Soundness contract for a `SkillDecl`: whenever `pre` holds and execution
    returns `some y`, both `post` and the preserved-distinction invariant `preserves` hold. -/
def SkillDecl.Sound {Ctx In Out : Type} (s : SkillDecl Ctx In Out) : Prop :=
  ∀ ctx x y, s.pre ctx x → s.run ctx x = some y → s.post ctx x y ∧ s.preserves ctx x y

/-- Typed execution outcome separating a verified step from typed refusal. -/
inductive SkillOutcome (Out : Type) where
  | ok      (val : Out) : SkillOutcome Out
  | refused (code : RefusalCode) : SkillOutcome Out
  deriving Repr, DecidableEq

/-- Verified execution witness binding a concrete input/output step to `s.Sound`. -/
structure VerifiedExecution {Ctx In Out : Type} (s : SkillDecl Ctx In Out) where
  ctx    : Ctx
  input  : In
  output : Out
  hPre   : s.pre ctx input
  hRun   : s.run ctx input = some output
  hPost  : s.post ctx input output

/-- **Theorem 1 (Soundness of skill application)**: A sound skill applied inside its
    precondition yields both its postcondition and preserved-distinction invariant. -/
theorem skill_apply_sound {Ctx In Out : Type} (s : SkillDecl Ctx In Out)
    (hs : s.Sound) {ctx : Ctx} {x : In} {y : Out}
    (hPre : s.pre ctx x) (hRun : s.run ctx x = some y) :
    s.post ctx x y ∧ s.preserves ctx x y :=
  hs ctx x y hPre hRun

/-- Sequential composition of two typed partial skills. -/
def composeSkill {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C)
    (combinedName : String) : SkillDecl Ctx A C where
  name := combinedName
  pre := s₁.pre
  run := fun ctx a => match s₁.run ctx a with | some b => s₂.run ctx b | none => none
  post := fun ctx a c => ∃ b, s₁.post ctx a b ∧ s₂.post ctx b c
  preserves := fun ctx a c => ∃ b, s₁.preserves ctx a b ∧ s₂.preserves ctx b c
  terms := Terms.combine s₁.terms s₂.terms

/-- Interface compatibility ensuring every admissible output of `s₁` satisfies
    the precondition of `s₂`. -/
def InterfaceCompat {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) : Prop :=
  ∀ ctx a b, s₁.pre ctx a → s₁.run ctx a = some b → s₂.pre ctx b

/-- **Theorem 2 & Theorem 3 (Well-typed composition & invariant preservation)**:
    When `s₁` and `s₂` are individually `Sound` and satisfy `InterfaceCompat s₁ s₂`,
    their sequential composite `composeSkill s₁ s₂` is `Sound` and preserves the
    composed distinction invariants. -/
theorem skill_compose_wellTyped {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) (nm : String)
    (h₁ : s₁.Sound) (h₂ : s₂.Sound) (hCompat : InterfaceCompat s₁ s₂) :
    (composeSkill s₁ s₂ nm).Sound := by
  intro ctx a c hPre hRun
  simp only [composeSkill] at hPre hRun ⊢
  cases hStep₁ : s₁.run ctx a with
  | none => simp [hStep₁] at hRun
  | some b =>
    simp [hStep₁] at hRun
    have hp₁ := h₁ ctx a b hPre hStep₁
    have hPre₂ : s₂.pre ctx b := hCompat ctx a b hPre hStep₁
    have hp₂ := h₂ ctx b c hPre₂ hRun
    exact ⟨⟨b, hp₁.1, hp₂.1⟩, ⟨b, hp₁.2, hp₂.2⟩⟩

theorem invariant_preserved_under_composition {Ctx A B C : Type}
    (s₁ : SkillDecl Ctx A B) (s₂ : SkillDecl Ctx B C) (nm : String)
    (h₁ : s₁.Sound) (h₂ : s₂.Sound) (hCompat : InterfaceCompat s₁ s₂)
    {ctx : Ctx} {a : A} {c : C}
    (hPre : (composeSkill s₁ s₂ nm).pre ctx a)
    (hRun : (composeSkill s₁ s₂ nm).run ctx a = some c) :
    (composeSkill s₁ s₂ nm).preserves ctx a c :=
  (skill_compose_wellTyped s₁ s₂ nm h₁ h₂ hCompat ctx a c hPre hRun).2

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

/-! ## §2. Crosswalk to Moscow Planar Graft System & Composition Countermodels -/

/-- **Theorem 1 & 2 (Operad Kernel)**: Well-typed checked composition `composeAt`
    in the Moscow planar kernel yields well-typedness of inputs, graft success,
    and well-typedness of the composite `PlanarTree`. (Reuses owner theorem directly.) -/
theorem planar_compose_sound {t u r : PlanarTree} {i : Nat}
    (h : composeAt t i u = Except.ok r) :
    WellTyped t ∧ WellTyped u ∧ graftAt t i u = some r ∧ WellTyped r :=
  composeAt_ok_sound h

/-- **Theorem 3 (Operad Kernel)**: Grafting inside a declared `AgentSlice` with
    non-dilative `PlanarTree`s preserves slice membership and non-expansion. -/
theorem planar_graft_preserves_slice_and_contractive
    (s : AgentSlice) (delta : OperadOp → Int) {t u r : PlanarTree} {i : Nat}
    (hGraft : graftAt t i u = some r)
    (htSlice : TreeInSlice s t) (huSlice : TreeInSlice s u)
    (htCon : treeDeltaPhi delta t ≤ 0) (huCon : treeDeltaPhi delta u ≤ 0) :
    TreeInSlice s r ∧ treeDeltaPhi delta r ≤ 0 := by
  refine ⟨graftAt_preserves_slice s t u r i htSlice huSlice hGraft, ?_⟩
  rw [treeDeltaPhi_graftAt delta hGraft]
  omega

/-- Toy domain carrier illustrating exact rational vs. lossy float presentation
    for Theorems 4 and 8. -/
structure NumericCarrier where
  exactTag : Bool
  num      : Int
  den      : Int
  deriving Repr, DecidableEq

/-- `skillApprox` returns a valid rounded carrier (exactTag = false) cleanly matching its own local postcondition. -/
def skillApprox : SkillDecl Unit NumericCarrier NumericCarrier where
  name := "silently_round_to_float"
  pre := fun _ x => x.den ≠ 0
  run := fun _ x => some { exactTag := false, num := x.num, den := 1 }
  post := fun _ _ y => y.den = 1
  preserves := fun _ _ y => y.den ≠ 0
  terms := Terms.empty

/-- `skillExactCertify` requires `x.exactTag = true` as its precondition! -/
def skillExactCertify : SkillDecl Unit NumericCarrier Bool where
  name := "certify_exact_invariant"
  pre := fun _ x => x.exactTag = true ∧ x.den ≠ 0
  run := fun _ x => if x.exactTag then some (x.num ≠ 0) else none
  post := fun _ x ok => ok = (x.num ≠ 0) ∧ x.exactTag = true
  preserves := fun _ x _ => x.exactTag = true
  terms := Terms.empty

theorem skillApprox_locally_sound : skillApprox.Sound := by
  intro _ x y hPre hRun
  simp [skillApprox] at hRun
  cases hRun
  refine ⟨rfl, ?_⟩
  simp [skillApprox]

theorem skillExactCertify_locally_sound : skillExactCertify.Sound := by
  intro _ x ok hPre hRun
  simp [skillExactCertify] at hRun hPre
  rcases hRun with ⟨hex, hdec⟩
  cases ok <;> simp_all [skillExactCertify]

/-- **Theorem 4 (Hidden intermediate obligation breaks composite)**:
    Individually `skillApprox` and `skillExactCertify` are both `Sound`, yet their
    sequential composition fails to certify `exactTag = true` because `skillApprox`
    breaks the hidden intermediate precondition `skillExactCertify.pre`. -/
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

/-- **Theorem 12a (Locally valid rules can be globally incompatible)**:
    Two individually satisfiable `ScopedRule`s whose conjunction has no common trace. -/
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

/-- **Theorem 12b (Locally valid subtrees can violate a global slice/wing contract)**:
    Two well-typed trees `t₁` (in `.w4`) and `u₁` (in `.w2`) graft cleanly under `graftAt`,
    yet the composite fails `TreeInSlice .w4`. -/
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

/-! ## §3. Negative Counterparts, Anti-Rule Analysis & Non-Involution -/

/-- Target E: Prohibitions and contextual defeaters are constructible directly
    as `ScopedRule` values; no irreducible `AntiRule` primitive is needed. -/
def prohibitionRule {Ctx Trace : Type}
    (id : String) (scope : Ctx → Prop) (permitted : Ctx → Trace → Prop)
    (terms : Terms) : ScopedRule Ctx Trace where
  ruleId := id
  modality := .prohibition
  scope := scope
  holds := fun c t => ¬ permitted c t
  terms := terms

def contextualDefeaterRule {Ctx Trace : Type}
    (id : String) (base : ScopedRule Ctx Trace)
    (exception : Ctx → Trace → Prop) : ScopedRule Ctx Trace where
  ruleId := id
  modality := .contextualDefeater
  scope := base.scope
  holds := fun c t => ¬ exception c t → base.holds c t
  terms := base.terms

/-- Normative violation witness: asserts a trace failed a norm inside scope,
    NOT that the normative rule itself is false. -/
structure RuleViolation {Ctx Trace : Type} (r : ScopedRule Ctx Trace) where
  ctx    : Ctx
  trace  : Trace
  hScope : r.scope ctx
  hFails : ¬ r.holds ctx trace

/-- Refutation witness for an alleged universal claim `∀ c t, scope c → claim c t`:
    a single admissible witness derives `¬ (∀ c t, scope c → claim c t)`. -/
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

/-- **Theorem 5 (Rule violation ≠ Rule refutation)**:
    On the exact-arithmetic norm (`trace.exactTag = true`), the violating trace `false`
    creates a valid `RuleViolation` while compliant traces (`true`) still satisfy the norm;
    conversely, for the universal empirical claim "every execution preserves exactTag = true",
    that exact same counterexample witness `false` refutes the universal claim. -/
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
    and deterministic dual-control fixture, respecting `Polarity4` orthogonality. -/
structure AntiSkillUnit where
  id             : String
  failureClass   : String
  detector       : NodeAntiOp
  hInterrogative : detector.isInterrogative
  proposedRepair : Option CorrectiveOp
  dualControl    : DualControlFixture
  terms          : Terms

/-- Finite countermodel for **Theorem 6 (Detection does not imply successful repair)**
    and **Theorem 10 (Non-uniqueness of admissible repair)**:
    a detector flags `opId = 99`; one `CorrectiveOp` (`failedRepairOp`) leaves the defect
    present (still triggers detection), while two distinct candidate ops (`opValidA ≠ opValidB`)
    both eliminate every detector finding! -/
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
  { id := 10, name := "exact_gaussian_repair", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .contractive, wing := .techne
  , terms := Terms.empty, isIdentity := false }

def opValidB : OperadOp :=
  { id := 11, name := "exact_lu_repair", inputs := [.state], output := .state
  , polarity := .plus, residualEffect := .contractive, wing := .techne
  , terms := Terms.empty, isIdentity := false }

def obstructedSubject : PlanarTree := .node opDefect99 [.leaf .state]

def failedRepairOp : CorrectiveOp where
  opId := 501
  name := "cosmetic_rename_leaving_99"
  proposeCandidate := fun _ _ => .node opDefect99 [.leaf .state]
  terms := Terms.empty

/-- **Theorem 6 (Detection does not imply successful repair)**:
    `defectDetector` catches `obstructedSubject`, `failedRepairOp.run` proposes a candidate
    preserving `AuthorityEffect.none` and `originalSubject`, yet screening the candidate
    STILL emits `RefusalCode.authorityViolation` (`GateOutcome.refused`). -/
theorem detection_does_not_imply_repair :
    let proposal := failedRepairOp.run obstructedSubject
      (evaluateInterrogative [defectDetector] .vertex obstructedSubject).2
    screenTree [defectDetector] obstructedSubject = .refused .authorityViolation ∧
    proposal.authorityEffect = .none ∧
    proposal.originalSubject = obstructedSubject ∧
    screenTree [defectDetector] proposal.candidateTree = .refused .authorityViolation := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **Theorem 10 (Non-uniqueness of admissible repair)**:
    Two distinct `PlanarTree`s `rA` and `rB` (`rA ≠ rB`) both clear `defectDetector`
    (`screenTree = .cleared`), are `WellTyped`, and match the target output colour `.state`. -/
theorem admissible_repair_non_unique :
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

/-- **Theorem 9a (Context dependence of anti-patterns)** & syntactic false-positive boundary:
    The same `DemoPres.floatCast` triggers `indicator = true` in both contexts, yet is
    harmless (`obstruction = none`) in `approxDisplay` and obstructed in `exactCertifier`. -/
theorem antipattern_context_dependent :
    floatCastAntiPattern.indicator .floatCast = true ∧
    floatCastAntiPattern.harmful .approxDisplay .floatCast = false ∧
    floatCastAntiPattern.obstruction .approxDisplay .floatCast = none ∧
    floatCastAntiPattern.harmful .exactCertifier .floatCast = true ∧
    floatCastAntiPattern.obstruction .exactCertifier .floatCast = some .dilativeResidual :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Countermodel refuting the legacy encyclopedia claim `A ∘ H = EMPTY`:
    composing an admissible helpful pattern and an anti-pattern recognizer on a 2-step
    pipeline does NOT automatically annihilate to empty (`empty = false`). -/
theorem anti_helpful_composition_nonempty_countermodel :
    let antiHits : DemoPres → Bool := floatCastAntiPattern.indicator
    let helpfulMatch : DemoPres → Bool := fun p => match p with | .floatCast => true | .divByZero => false
    ∃ p : DemoPres, antiHits p = true ∧ helpfulMatch p = true :=
  ⟨.floatCast, rfl, rfl⟩

/-- **Theorem 11 (Failure of automatic positive/negative involution and anti-removal)**:
    (1) Syntactic negative rejection (`Pres → Bool`) collapses constructive transformation choices,
        so two distinct transformations (`exact_gaussian_repair` and `exact_lu_repair`) share the
        same forbidden-set complement, breaking unique `anti(anti(s)) = s`;
    (2) Clearing a single syntactic anti-pattern indicator (`indicator p = false`) does NOT imply
        absence of obstruction (`divByZero` has `indicator = false` yet `harmful = true`). -/
theorem anti_involution_and_removal_countermodels :
    (opValidA ≠ opValidB ∧
      defectDetector.checkOp opValidA = none ∧
      defectDetector.checkOp opValidB = none) ∧
    (floatCastAntiPattern.indicator .divByZero = false ∧
      floatCastAntiPattern.harmful .exactCertifier .divByZero = true ∧
      floatCastAntiPattern.obstruction .exactCertifier .divByZero = some .illTypedTree) :=
  ⟨⟨by decide, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ## §4. Witness Transfer, Two-Signal + Treg EIS, & Scoped Admission -/

/-- **Theorem 7 (Sound transfer through faithful representations)**:
    Whenever `enc : PresA → PresB` faithfully preserves an obstruction property
    (`∀ a, ObstA a ↔ ObstB (enc a)`), witness transfer holds bidirectionally;
    in Moscow operads, `Subcolours.eraseTree` also preserves checked grafting (`eraseTree_preserves_graftAt`). -/
theorem faithful_repr_transfers_witness {PresA PresB : Type}
    (enc : PresA → PresB) (ObstA : PresA → Prop) (ObstB : PresB → Prop)
    (hFaithful : ∀ a, ObstA a ↔ ObstB (enc a)) :
    (∀ a, ObstA a → ObstB (enc a)) ∧ (∀ a, ObstB (enc a) → ObstA a) :=
  ⟨fun a h => (hFaithful a).mp h, fun a h => (hFaithful a).mpr h⟩

theorem faithful_subcolour_erasure_preserves_graft {t u r : Subcolours.SubPlanarTree} {i : Nat}
    (h : Subcolours.graftAt t i u = some r) :
    Subcolours.graftAt (eraseTree t) i (eraseTree u) = some (eraseTree r) :=
  eraseTree_preserves_graftAt h

/-- **Theorem 8 (Failure of transfer through lossy presentations)**:
    When a lossy map `lossyFloat` identifies exact `1/3` (`exactTag = true`) and
    truncated `0/1` (`exactTag = false`), no downstream predicate `Q` over the lossy
    image can simultaneously distinguish the valid presentation from the invalid one. -/
def lossyProject (c : NumericCarrier) : Int :=
  c.num / (if c.den = 0 then 1 else c.den)

theorem lossy_repr_breaks_witness_transfer :
    let validRat : NumericCarrier := { exactTag := true, num := 1, den := 3 }
    let badApprox : NumericCarrier := { exactTag := false, num := 0, den := 1 }
    validRat.exactTag = true ∧
    badApprox.exactTag = false ∧
    lossyProject validRat = lossyProject badApprox ∧
    (∀ Q : Int → Prop, Q (lossyProject validRat) ↔ Q (lossyProject badApprox)) := by
  refine ⟨rfl, rfl, rfl, fun Q => ?_⟩
  have heq : lossyProject { exactTag := true, num := 1, den := 3 } =
             lossyProject { exactTag := false, num := 0, den := 1 } := rfl
  rw [heq]

/-- **Theorem 9b (Antibody two-signal scoping and Treg overgeneralization guard)**:
    Signal 1 alone (`diagnosticOnly`) never quarantines; Signal 2 without an independent
    observer collapses (`twoSignalCollapse`); and a noisy learned detector above
    false-positive threshold `τ = 2/5` (`5 * fp > 2 * total`, `total ≥ 3`) is downgraded
    from `.blockingGate` to `.diagnosticOnly` by `tregSupervise`. -/
theorem antibody_two_signal_and_treg_scoping :
    (twoSignalScreen true false true).disposition = .diagnosticOnly ∧
    (twoSignalScreen true true false).disposition = .twoSignalCollapse ∧
    (twoSignalScreen true true true).disposition = .quarantine ∧
    (twoSignalScreen true true true).authorityEffect = .none ∧
    tregSupervise false true 3 5 .blockingGate = .diagnosticOnly :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- Candidate admission lifecycle separating observations/fixtures from scoped admission. -/
inductive AdmissionStage where
  | observed  : AdmissionStage
  | candidate : AdmissionStage
  | evaluated : AdmissionStage
  | admitted  : AdmissionStage
  | suspended : AdmissionStage
  | retired   : AdmissionStage
  deriving Repr, DecidableEq

/-- Evidence bundle submitted for candidate admission. High consensus or fixture counts
    or a merged PR do NOT bypass independent verification and dual-control checks. -/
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

/-- **Target I (Admission without automatic authority)**: Fail-closed admission gate. -/
def tryAdmitCandidate (c : CandidateSubmission) : Option AdmittedRecord :=
  if c.independentVerified && c.dualControlPassed then
    some { id := c.id, stage := .admitted, terms := c.terms
         , authorityEffect := .none, authorizedBy := .none }
  else
    none

/-- **Theorem (Consensus, fixtures, and merged PRs never auto-admit or grant authority)**:
    A candidate with `consensusCount = 1000`, `fixturePassCount = 500`, `prMerged = true`,
    but missing `independentVerified` or `dualControlPassed` is rejected (`none`);
    and every admitted record carries `AuthorityEffect.none` and `AuthorizedBy.none`. -/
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

end Ana054Operads.Foundations
