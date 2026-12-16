/-- Authority effect recorded by this file. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

def authorityEffect : AuthorityEffect := .none

theorem authority_effect_is_none : authorityEffect = .none := rfl

/-! ## Semantic policy manifest -/

inductive PolicyId where
  | SPK001
  deriving DecidableEq, Repr

def PolicyId.toString : PolicyId → String
  | .SPK001 => "SPK-001"

structure SemanticPolicyManifest where
  policy_id : PolicyId
  required_stamp : String
  deriving Repr

def spk001Manifest : SemanticPolicyManifest :=
  { policy_id := .SPK001
    required_stamp := "derived_under_policy: SPK-001" }

theorem spk001_manifest_policy_id : spk001Manifest.policy_id = .SPK001 := rfl

theorem spk001_manifest_stamp :
    spk001Manifest.required_stamp = "derived_under_policy: SPK-001" := rfl

/-! ## MSS-0 grammar constraint -/

def nodeLabels : List Char :=
  ['a','b','c','d','e','f','g','h','i','j','k','l','m',
   'n','o','p','q','r','s','t','u','v','w','x','y','z']

theorem nodeLabels_length : nodeLabels.length = 26 := rfl

def numericLabels : List Nat := [0,1,2,3,4,5,6,7,8,9]

theorem numericLabels_length : numericLabels.length = 10 := rfl

def delimiters : List String := ["<", ">"]

theorem delimiters_length : delimiters.length = 2 := rfl

def atomicGlyphCount : Nat :=
  nodeLabels.length + numericLabels.length + delimiters.length

theorem atomicGlyphCount_eq_38 : atomicGlyphCount = 38 := by
  simp [atomicGlyphCount, nodeLabels, numericLabels, delimiters]

structure MSS0GrammarConstraint where
  system_name : String
  atomic_glyph_count : Nat
  node_labels : List Char
  numeric_labels : List Nat
  delimiters : List String
  pair_note : String
  numeric_license_rule : String
  derived_patterns_note : String
  deriving Repr

def mss0Grammar : MSS0GrammarConstraint :=
  { system_name := "SYM SYS"
    atomic_glyph_count := 38
    node_labels := nodeLabels
    numeric_labels := numericLabels
    delimiters := delimiters
    pair_note := "The written form <> is a two-glyph expression, not a 39th atomic glyph."
    numeric_license_rule := "Numeric labels acquire arithmetic or weight semantics only through an explicit license."
    derived_patterns_note := "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives." }

theorem mss0_glyph_partition :
    mss0Grammar.atomic_glyph_count =
      mss0Grammar.node_labels.length +
      mss0Grammar.numeric_labels.length +
      mss0Grammar.delimiters.length := by
  simp [mss0Grammar, nodeLabels, numericLabels, delimiters]

/-! ## Operator semantics -/

inductive Interpretation where
  | arithmetic
  | multiplication
  | tensor_product
  | boundary
  | coboundary
  | causality
  | optimization
  | physical_transition
  | cohomological_interpretation
  | category_theoretic_interpretation
  deriving DecidableEq, Repr

def defaultLayer : Nat := 1

def defaultMeaning : String := "syntactic_binary_operator"

def forbiddenUnlicensedInterpretations : List Interpretation :=
  [ .arithmetic
  , .multiplication
  , .tensor_product
  , .boundary
  , .coboundary
  , .causality
  , .optimization
  , .physical_transition
  ]

def licenseRequiredFor : List Interpretation :=
  [ .cohomological_interpretation
  , .category_theoretic_interpretation
  ]

structure OpSemantics where
  default_layer : Nat
  default_meaning : String
  forbidden_unlicensed_interpretations : List Interpretation
  license_required_for : List Interpretation
  deriving Repr

def opSemantics : OpSemantics :=
  { default_layer := defaultLayer
    default_meaning := defaultMeaning
    forbidden_unlicensed_interpretations := forbiddenUnlicensedInterpretations
    license_required_for := licenseRequiredFor }

theorem default_layer_is_one : opSemantics.default_layer = 1 := rfl

theorem arithmetic_is_forbidden :
    Interpretation.arithmetic ∈ opSemantics.forbidden_unlicensed_interpretations := by
  simp [opSemantics, forbiddenUnlicensedInterpretations]

theorem arithmetic_not_license_required :
    Interpretation.arithmetic ∉ opSemantics.license_required_for := by
  simp [opSemantics, licenseRequiredFor]

theorem forbidden_and_licensed_disjoint :
    ∀ i, i ∈ opSemantics.forbidden_unlicensed_interpretations →
         i ∉ opSemantics.license_required_for := by
  intro i hi
  sorry

/-! ## Import boundary -/

inductive ExternalDomain where
  | continuous_physics
  | lie_algebras
  | differential_geometry
  deriving DecidableEq, Repr

def mayImport (d : ExternalDomain) (mappedFromPrimitives : Bool) : Prop :=
  mappedFromPrimitives = true

theorem import_boundary_requires_mapping (d : ExternalDomain) :
    mayImport d true := rfl

/-! ## MSS-0 typing rules -/

def mss0TypingPreamble : String :=
  "Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:"

inductive MSS0LevelCode where
  | N | L | C2 | F1 | M1 | H1
  deriving DecidableEq, Repr

structure MSS0Level where
  level : Nat
  code : MSS0LevelCode
  name : String
  meaning : String
  deriving Repr

def mss0Levels : List MSS0Level :=
  [ { level := 1, code := .N, name := "Node", meaning := "0-simplex" }
  , { level := 2, code := .L, name := "Edge", meaning := "1-simplex" }
  , { level := 3, code := .C2, name := "Cycle", meaning := "1-chain closed loop; strictly distinct from a filled region" }
  , { level := 4, code := .F1, name := "Face", meaning := "2-simplex / triangle; strictly requires a declared 2-cell" }
  , { level := 5, code := .M1, name := "Mass", meaning := "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant" }
  , { level := 6, code := .H1, name := "SelfModel", meaning := "Recursive Locus; requires explicit declaration of recursive equivalence semantics" }
  ]

theorem mss0Levels_length : mss0Levels.length = 6 := rfl

structure MSS0TypingRules where
  preamble : String
  levels : List MSS0Level
  deriving Repr

def mss0TypingRules : MSS0TypingRules :=
  { preamble := mss0TypingPreamble
    levels := mss0Levels }

structure LockStructure where
  carrier : Type

structure ObstructionClass where
  carrier : Type

structure ConstraintInvariant where
  carrier : Type

structure MassLevel where
  level : MSS0Level
  h_code : level.code = .M1
  lock : LockStructure
  obstruction : ObstructionClass
  invariant : ConstraintInvariant

structure RecursiveEquivalenceSemantics where
  carrier : Type
  relation : carrier → carrier → Prop

structure SelfModelLevel where
  level : MSS0Level
  h_code : level.code = .H1
  recursive_equivalence : RecursiveEquivalenceSemantics

/-! ## Evaluator scope rule -/

inductive Evaluator where
  | cargo_test
  | sympy
  | lean_coq_isabelle
  | reference_checks
  | confidence_scores
  deriving DecidableEq, Repr

inductive ClaimType where
  | implementation_behavior
  | mathematical_truth
  | symbolic_computation
  | empirical_reality
  | formal_theorem_validity
  | provenance_support
  | proof
  | nothing
  | evidence
  deriving DecidableEq, Repr

structure EvaluatorBinding where
  evaluator : Evaluator
  promotes : ClaimType
  does_not_promote : ClaimType
  deriving Repr

def directlyTestedClaim : Evaluator → ClaimType
  | .cargo_test => .implementation_behavior
  | .sympy => .symbolic_computation
  | .lean_coq_isabelle => .formal_theorem_validity
  | .reference_checks => .provenance_support
  | .confidence_scores => .nothing

def PromotesOnlyDirectlyTested (b : EvaluatorBinding) : Prop :=
  b.promotes = directlyTestedClaim b.evaluator

def cargoTestBinding : EvaluatorBinding :=
  { evaluator := .cargo_test
    promotes := .implementation_behavior
    does_not_promote := .mathematical_truth }

def sympyBinding : EvaluatorBinding :=
  { evaluator := .sympy
    promotes := .symbolic_computation
    does_not_promote := .empirical_reality }

def leanCoqIsabelleBinding : EvaluatorBinding :=
  { evaluator := .lean_coq_isabelle
    promotes := .formal_theorem_validity
    does_not_promote := .nothing }

def referenceChecksBinding : EvaluatorBinding :=
  { evaluator := .reference_checks
    promotes := .provenance_support
    does_not_promote := .proof }

def confidenceScoresBinding : EvaluatorBinding :=
  { evaluator := .confidence_scores
    promotes := .nothing
    does_not_promote := .evidence }

def evaluatorBindings : List EvaluatorBinding :=
  [ cargoTestBinding
  , sympyBinding
  , leanCoqIsabelleBinding
  , referenceChecksBinding
  , confidenceScoresBinding
  ]

theorem cargoTestBinding_scope : PromotesOnlyDirectlyTested cargoTestBinding := rfl
theorem sympyBinding_scope : PromotesOnlyDirectlyTested sympyBinding := rfl
theorem leanCoqIsabelleBinding_scope : PromotesOnlyDirectlyTested leanCoqIsabelleBinding := rfl
theorem referenceChecksBinding_scope : PromotesOnlyDirectlyTested referenceChecksBinding := rfl
theorem confidenceScoresBinding_scope : PromotesOnlyDirectlyTested confidenceScoresBinding := rfl

theorem evaluator_bindings_satisfy_scope :
    ∀ b ∈ evaluatorBindings, PromotesOnlyDirectlyTested b := by
  intro b hb
  simp [evaluatorBindings] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact cargoTestBinding_scope
  · exact sympyBinding_scope
  · exact leanCoqIsabelleBinding_scope
  · exact referenceChecksBinding_scope
  · exact confidenceScoresBinding_scope

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding
  h_bindings : ∀ b ∈ bindings, PromotesOnlyDirectlyTested b

def evaluatorScopeRule : EvaluatorScopeRule :=
  { principle := "An evaluator may promote only the claim type it directly tests."
    bindings := evaluatorBindings
    h_bindings := evaluator_bindings_satisfy_scope }

/-! ## Evidence levels -/

inductive EvidenceLevel where
  | F0 | F1 | F2 | F3 | F4
  deriving DecidableEq, Repr

def EvidenceLevel.meaning : EvidenceLevel → String
  | .F0 => "unverified idea"
  | .F1 => "internally consistent"
  | .F2 => "structurally validated"
  | .F3 => "mechanically-verified (within verification scope)"
  | .F4 => "independently reproduced"

structure EvidenceLevelEntry where
  code : EvidenceLevel
  meaning : String
  deriving Repr

def evidenceLevels : List EvidenceLevelEntry :=
  [ { code := .F0, meaning := "unverified idea" }
  , { code := .F1, meaning := "internally consistent" }
  , { code := .F2, meaning := "structurally validated" }
  , { code := .F3, meaning := "mechanically-verified (within verification scope)" }
  , { code := .F4, meaning := "independently reproduced" }
  ]

theorem evidenceLevels_length : evidenceLevels.length = 5 := rfl

theorem evidenceLevel_meaning_F0 : EvidenceLevel.meaning .F0 = "unverified idea" := rfl

/-! ## Claim hygiene -/

def forbiddenWords : List String :=
  [ "proves"
  , "guarantees"
  , "mathematically verifies"
  , "fundamentally"
  , "true intelligence"
  , "impossible"
  , "universal"
  , "flawless"
  , "perfectly"
  , "clearly"
  , "obviously"
  , "simply"
  , "merely"
  , "weaponized"
  ]

def forbiddenWordExceptions : String :=
  "unless explicitly scoped as speculative or nested inside user quotes"

structure ReplacementDefault where
  from_ : String
  to_ : String
  deriving Repr

def replacementDefaults : List ReplacementDefault :=
  [ { from_ := "proves", to_ := "supports or shows in this model" }
  , { from_ := "guarantees", to_ := "guarantees under the declared assumptions" }
  , { from_ := "fundamental flaw", to_ := "failure mode" }
  , { from_ := "mathematically verified", to_ := "checked by this oracle/test" }
  ]

def claimHygieneDefaultPosture : String :=
  "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests or implementation checks as mathematical proofs of universal results."

structure ClaimHygiene where
  forbidden_words : List String
  exceptions : String
  replacement_defaults : List ReplacementDefault
  default_posture : String
  deriving Repr

def claimHygiene : ClaimHygiene :=
  { forbidden_words := forbiddenWords
    exceptions := forbiddenWordExceptions
    replacement_defaults := replacementDefaults
    default_posture := claimHygieneDefaultPosture }

theorem proves_is_forbidden : "proves" ∈ claimHygiene.forbidden_words := by
  simp [claimHygiene, forbiddenWords]

theorem guarantees_replacement_exists :
    ∃ r ∈ replacementDefaults,
      r.from_ = "guarantees" ∧
      r.to_ = "guarantees under the declared assumptions" := by
  refine ⟨{ from_ := "guarantees", to_ := "guarantees under the declared assumptions" }, ?_, rfl, rfl⟩
  simp [replacementDefaults]

/-! ## Role -/

def rolePersona : String :=
  "You are a restrained SymSys auditor and theory-forge assistant."

structure Role where
  persona : String
  deriving Repr

def role : Role := { persona := rolePersona }

/-! ## Response schema -/

inductive JsonValue where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List JsonValue)
  | obj (xs : List (String × JsonValue))

def NonemptyString (s : String) : Prop := s ≠ ""

structure ResponseSummaryValue where
  narrowest_defensible_thesis : String
  evidence_scope : String
  next_concrete_test : String
  h_thesis_nonempty : NonemptyString narrowest_defensible_thesis
  h_scope_nonempty : NonemptyString evidence_scope
  h_test_nonempty : NonemptyString next_concrete_test

structure ProcessIntegrityValue where
  seed_allows_theory_refutation : Bool
  detected_prompt_biases : List String
  should_continue : Bool
  h_biases_nonempty : ∀ s ∈ detected_prompt_biases, NonemptyString s

def IsValidSectionName (s : String) : Prop :=
  NonemptyString s ∧ s.length ≤ 240
  -- The full regex ^[A-Za-z0-9][A-Za-z0-9._:/@-]*$ is recorded abstractly here.

structure ResponseSectionValue where
  name : String
  h_name : IsValidSectionName name
  rows : List JsonValue

structure PromptResponse where
  derived_under_policy : String
  h_policy : derived_under_policy = "SPK-001"
  summary : ResponseSummaryValue
  sections : List ResponseSectionValue
  h_sections_empty : sections.length = 0
  process_integrity : ProcessIntegrityValue

theorem prompt_response_policy_id (r : PromptResponse) :
    r.derived_under_policy = "SPK-001" := r.h_policy

theorem prompt_response_sections_empty (r : PromptResponse) :
    r.sections = [] := by
  cases h : r.sections with
  | nil => rfl
  | cons x xs =>
      have hlen : (x :: xs).length = 0 := by
        simpa [h] using r.h_sections_empty
      have hne : (x :: xs).length ≠ 0 := by simp
      exact False.elim (hne hlen)
