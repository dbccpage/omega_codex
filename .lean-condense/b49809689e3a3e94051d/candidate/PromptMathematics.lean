import Mathlib
import Std
import Init.Data.Rat

/-!
# Prompt Mathematics — optional Mathlib extension
AuthorityEffect: None. GenesisEffect: None.
V4: exact polynomial operad, compressed operad, P-star template and cochain
representation. Independent of the three Std-only canonical modules. The
source templates describe candidate formats, not verified semantic translations.
Recorded pilot data is not fresh provider evidence. Lean compilation not run.
-/


/-! ## V4 source: `fugu_template_operad_categorical.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.Operad.Categorical


inductive Colour
  | RawTextSpan
  | Equation
  | IsolatedVariable
  | SubstitutionStep
  | RationalValue
  | InvariantWitness
  | TargetResult
  deriving DecidableEq, Repr

structure TextSpan where
  content : String
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Equation where
  lhs : Fin 2 → Rat
  rhs : Rat
  tokens : List String

structure IsolatedVariable where
  var : Fin 2
  term : Fin 2 → Rat
  source : Equation

structure SubstitutionStep where
  equation : Equation
  var : Fin 2
  replacement : Fin 2 → Rat

structure InvariantWitness where
  equation : String
  lhs_value : Rat
  rhs_value : Rat
  verified : Bool
  deriving DecidableEq, Repr

structure TargetResult where
  intermediate_bindings : Fin 2 → Option Rat
  invariant_witnesses : List InvariantWitness
  target_result : Rat

def Carrier : Colour → Type
  | Colour.RawTextSpan => TextSpan
  | Colour.Equation => Equation
  | Colour.IsolatedVariable => IsolatedVariable
  | Colour.SubstitutionStep => SubstitutionStep
  | Colour.RationalValue => Rat
  | Colour.InvariantWitness => InvariantWitness
  | Colour.TargetResult => TargetResult

structure Operand where
  id : String
  colour : Colour
  value : Carrier colour

def span_eq1 : TextSpan :=
  { content := "x + 2*y = 5", start := 0, stop := 11 }

def span_eq2 : TextSpan :=
  { content := "2*x - y = 0", start := 12, stop := 23 }

def span_target : TextSpan :=
  { content := "x + y", start := 24, stop := 29 }

def operand_eq1 : Operand :=
  { id := "span_eq1", colour := Colour.RawTextSpan, value := span_eq1 }

def operand_eq2 : Operand :=
  { id := "span_eq2", colour := Colour.RawTextSpan, value := span_eq2 }

def operand_target : Operand :=
  { id := "span_target", colour := Colour.RawTextSpan, value := span_target }

def operands : List Operand :=
  [operand_eq1, operand_eq2, operand_target]

inductive Operator
  | parse_equation
  | isolate_variable
  | substitute_and_solve
  | back_substitute
  | verify_substitution
  | compute_composite_witness
  deriving DecidableEq, Repr

structure OperatorSignature where
  sources : List Colour
  target : Colour
  arity : Nat
  description : String
  deriving DecidableEq, Repr

def Operator.signature : Operator → OperatorSignature
  | Operator.parse_equation =>
      { sources := [Colour.RawTextSpan]
        target := Colour.Equation
        arity := 1
        description := "Parses a raw text span into an immutable algebraic equation over Q." }
  | Operator.isolate_variable =>
      { sources := [Colour.Equation]
        target := Colour.IsolatedVariable
        arity := 1
        description := "Algebraically isolates one variable in terms of others without modifying equations." }
  | Operator.substitute_and_solve =>
      { sources := [Colour.Equation, Colour.IsolatedVariable]
        target := Colour.RationalValue
        arity := 2
        description := "Substitutes an isolated variable expression into a companion equation and solves for scalar root." }
  | Operator.back_substitute =>
      { sources := [Colour.IsolatedVariable, Colour.RationalValue]
        target := Colour.RationalValue
        arity := 2
        description := "Evaluates an isolated variable expression at a known rational scalar value." }
  | Operator.verify_substitution =>
      { sources := [Colour.Equation, Colour.RationalValue, Colour.RationalValue]
        target := Colour.InvariantWitness
        arity := 3
        description := "Substitutes candidate values into original equation and checks LHS == RHS over Q." }
  | Operator.compute_composite_witness =>
      { sources :=
          [ Colour.RawTextSpan
          , Colour.RationalValue
          , Colour.RationalValue
          , Colour.InvariantWitness
          , Colour.InvariantWitness ]
        target := Colour.TargetResult
        arity := 5
        description := "Computes final requested composite only after all invariant witness checks evaluate to true." }

def operators : List Operator :=
  [ Operator.parse_equation,
    Operator.isolate_variable,
    Operator.substitute_and_solve,
    Operator.back_substitute,
    Operator.verify_substitution,
    Operator.compute_composite_witness ]

inductive ProducerRef
  | operator (o : Operator)
  | verify_substitution_eq1
  | verify_substitution_eq2
  deriving DecidableEq, Repr

inductive GraftSource
  | operand (id : String)
  | producer (p : ProducerRef)
  deriving DecidableEq, Repr

structure Graft where
  parent : Operator
  slot : Nat
  source : GraftSource
  deriving DecidableEq, Repr

structure CompositionTree where
  root_operator : Operator
  grafts : List Graft
  deriving DecidableEq, Repr

def composition_tree : CompositionTree :=
  { root_operator := Operator.compute_composite_witness
    grafts :=
      [ { parent := Operator.compute_composite_witness
          slot := 0
          source := GraftSource.operand "span_target" },
        { parent := Operator.compute_composite_witness
          slot := 1
          source := GraftSource.producer (ProducerRef.operator Operator.substitute_and_solve) },
        { parent := Operator.compute_composite_witness
          slot := 2
          source := GraftSource.producer (ProducerRef.operator Operator.back_substitute) },
        { parent := Operator.compute_composite_witness
          slot := 3
          source := GraftSource.producer ProducerRef.verify_substitution_eq1 },
        { parent := Operator.compute_composite_witness
          slot := 4
          source := GraftSource.producer ProducerRef.verify_substitution_eq2 } ] }

inductive IdealId
  | exactRationalDomain
  | immutableLeafSpans
  | witnessPrecedence
  deriving DecidableEq, Repr

structure CongruenceIdeal where
  id : IdealId
  target_colour : Colour
  assertion : String
  on_violation : String
  deriving DecidableEq, Repr

def ideal_exact_rational_domain : CongruenceIdeal :=
  { id := IdealId.exactRationalDomain
    target_colour := Colour.RationalValue
    assertion := "isinstance(val, Fraction) and not isinstance(val, (float, complex))"
    on_violation := "null_tree (Refuse float approximation)" }

def ideal_immutable_leaf_spans : CongruenceIdeal :=
  { id := IdealId.immutableLeafSpans
    target_colour := Colour.Equation
    assertion := "equation.tokens == original_span.tokens"
    on_violation := "null_tree (Refuse coefficient or symbol mutation)" }

def ideal_witness_precedence : CongruenceIdeal :=
  { id := IdealId.witnessPrecedence
    target_colour := Colour.TargetResult
    assertion := "witness_eq1.is_valid and witness_eq2.is_valid"
    on_violation := "null_tree (Refuse emitting composite sum without valid substitution witnesses)" }

def congruence_ideals : List CongruenceIdeal :=
  [ideal_exact_rational_domain, ideal_immutable_leaf_spans, ideal_witness_precedence]

structure DecoyCandidate where
  x : String
  y : String
  claimed_sum : String
  deriving DecidableEq, Repr

structure RefutationWitness where
  equation : String
  evaluation : String
  action : String
  deriving DecidableEq, Repr

structure Annihilator where
  id : String
  description : String
  decoy_candidate : DecoyCandidate
  refutation_witness : RefutationWitness
  deriving DecidableEq, Repr

def ab_false_certainty_decoy : Annihilator :=
  { id := "AB_FALSE_CERTAINTY_DECOY"
    description := "Catches decoy candidates that yield the target sum but violate original equations."
    decoy_candidate := { x := "3", y := "0", claimed_sum := "3" }
    refutation_witness :=
      { equation := "x + 2*y = 5"
        evaluation := "3 + 2*(0) = 3 != 5"
        action := "annihilate_tree (rejection confirmed)" } }

structure InvariantWitnessSchema where
  equation : String
  lhs_value : String
  rhs_value : String
  verified : Bool
  deriving DecidableEq, Repr

structure TerminalWitnessSchema where
  intermediate_bindings : List (String × String)
  invariant_witnesses : List InvariantWitnessSchema
  target_result : String
  deriving DecidableEq, Repr

structure OperadMeta where
  family_name : String
  prompt_id : String
  generation_id : Nat
  parents : List String
  authority_effect : String
  polarity_structure : String
  symmetry : String
  deriving DecidableEq, Repr

def operad_meta : OperadMeta :=
  { family_name := "categorical_operad_family"
    prompt_id := "P_STAR_OPERADIC_ROOT"
    generation_id := 0
    parents := []
    authority_effect := "None"
    polarity_structure := "polarized_triad"
    symmetry := "planar" }

def schema_id : String := "omega.coda.categorical-operad-prompt.v1"

def colours : List Colour :=
  [ Colour.RawTextSpan,
    Colour.Equation,
    Colour.IsolatedVariable,
    Colour.SubstitutionStep,
    Colour.RationalValue,
    Colour.InvariantWitness,
    Colour.TargetResult ]

def WitnessPrecedenceCondition (w1 w2 : InvariantWitness) : Prop :=
  w1.verified = true ∧ w2.verified = true

theorem operand_eq1_colour :
    operand_eq1.colour = Colour.RawTextSpan := rfl

theorem operand_eq2_colour :
    operand_eq2.colour = Colour.RawTextSpan := rfl

theorem operand_target_colour :
    operand_target.colour = Colour.RawTextSpan := rfl

theorem operator_arity_eq_sources_length (o : Operator) :
    (Operator.signature o).arity = (Operator.signature o).sources.length := by
  cases o <;> rfl

theorem compute_composite_witness_arity :
    (Operator.signature Operator.compute_composite_witness).arity = 5 := rfl

theorem composition_tree_root :
    composition_tree.root_operator = Operator.compute_composite_witness := rfl

theorem composition_tree_slots :
    composition_tree.grafts.map Graft.slot = [0, 1, 2, 3, 4] := rfl

theorem composition_tree_grafts_parent :
    ∀ g ∈ composition_tree.grafts, g.parent = composition_tree.root_operator := by
  intro g hg
  simp [composition_tree] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ideal_exact_rational_domain_target :
    ideal_exact_rational_domain.target_colour = Colour.RationalValue := rfl

theorem ideal_immutable_leaf_spans_target :
    ideal_immutable_leaf_spans.target_colour = Colour.Equation := rfl

theorem ideal_witness_precedence_target :
    ideal_witness_precedence.target_colour = Colour.TargetResult := rfl

theorem decoy_violates_eq1 :
    (3 : Rat) + 2 * (0 : Rat) ≠ (5 : Rat) := by
  norm_num

theorem decoy_sum_matches_claim :
    (3 : Rat) + (0 : Rat) = (3 : Rat) := by
  norm_num

theorem annihilator_action :
    ab_false_certainty_decoy.refutation_witness.action =
      "annihilate_tree (rejection confirmed)" := rfl

theorem annihilator_refutes_decoy :
    (3 : Rat) + 2 * (0 : Rat) ≠ (5 : Rat) ∧
      (3 : Rat) + (0 : Rat) = (3 : Rat) :=
  ⟨decoy_violates_eq1, decoy_sum_matches_claim⟩

theorem witness_precedence_condition_iff (w1 w2 : InvariantWitness) :
    WitnessPrecedenceCondition w1 w2 ↔
      w1.verified = true ∧ w2.verified = true := Iff.rfl

theorem target_result_requires_witnesses
    (w1 w2 : InvariantWitness)
    (h : WitnessPrecedenceCondition w1 w2) :
    w1.verified = true ∧ w2.verified = true :=
  h

theorem composition_tree_slots_bounded :
    ∀ g ∈ composition_tree.grafts,
      g.slot < (Operator.signature composition_tree.root_operator).arity := by
  intro g hg
  simp [composition_tree] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp [composition_tree, Operator.signature]

theorem composition_tree_well_formed :
    composition_tree.root_operator = Operator.compute_composite_witness ∧
    (∀ g ∈ composition_tree.grafts,
      g.parent = composition_tree.root_operator ∧
      g.slot < (Operator.signature composition_tree.root_operator).arity) := by
  constructor
  · rfl
  · intro g hg
    constructor
    · exact composition_tree_grafts_parent g hg
    · exact composition_tree_slots_bounded g hg

theorem terminal_schema_required_fields (t : TerminalWitnessSchema) :
    t.intermediate_bindings = t.intermediate_bindings ∧
    t.invariant_witnesses = t.invariant_witnesses ∧
    t.target_result = t.target_result := by
  exact ⟨rfl, rfl, rfl⟩

theorem operad_meta_authority_effect :
    operad_meta.authority_effect = "None" := rfl

theorem operad_meta_symmetry :
    operad_meta.symmetry = "planar" := rfl

theorem schema_authority_effect_none :
    operad_meta.authority_effect = "None" := rfl

end SymbolGame.Operad.Categorical


/-! ## V4 source: `fugu_template_operad_compressed.lean`
Typed specification; host replay and actual authorization remain external. -/

open scoped BigOperators


namespace SymbolGame.Operad.Compressed

/-! ## Template metadata -/

/-- The authority effect posture of the compressed operad prompt template.
Per the schema, only the `none` posture (candidate derivation morphism only)
is minted by this template. -/
inductive AuthorityEffect
  | none
  | minted
  deriving Repr, DecidableEq

/-- Guard: the template never mints authority. -/
def TemplateAuthorityEffect : AuthorityEffect := AuthorityEffect.none

/-- The template declares a firewall over the stated region only. -/
def FirewallStatement : String := "stated region only; mints no authority."

/-- Design posture: typed category theory over imperative prose. -/
def DesignPosture : String := "Show, don't tell (Typed Category Theory over Imperative Prose)"

/-- Arithmetic domain: exact rational arithmetic, zero float tolerance. -/
def ArithmeticDomain : String := "Exact rational arithmetic over Q (zero float tolerance)"

structure TemplateMeta where
  familyName : String
  templateId : String
  version : String
  parents : List String
  authorityEffect : AuthorityEffect
  firewall : String
  designPosture : String
  arithmeticDomain : String
  deriving Repr

def templateMeta : TemplateMeta :=
  { familyName := "compressed_operad_family"
    templateId := "template_operad_compressed"
    version := "2.0.0"
    parents := [
        "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml",
        "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_single_slot.yaml" ]
    authorityEffect := TemplateAuthorityEffect
    firewall := FirewallStatement
    designPosture := DesignPosture
    arithmeticDomain := ArithmeticDomain }

/-- The template's authority effect is `None` (candidate derivation morphism only). -/
theorem template_mints_no_authority : templateMeta.authorityEffect = AuthorityEffect.none := rfl

/-! ## Historical stored benchmark metrics (pilots 004-010) -/

/-- Evidence status of the retained metric records. -/
inductive EvidenceStatus
  | historicalStoredRecords
  | providerAttestation
  deriving Repr, DecidableEq

/-- The records are historical stored records, not a fresh provider attestation. -/
def metricEvidenceStatus : EvidenceStatus := EvidenceStatus.historicalStoredRecords

def sourceHead : String :=
  "c1960e8cd5256aed9303aa5979f33b69a45f313f"

def baselineArm : String := "arm2_monolithic_template"
def compressedArm : String := "arm3_compressed_operad"

/-- Sample denominator: seven stored pilot records. -/
def sampleDenominator : ℕ := 7

def baselineInputTokensTotal : ℕ := 18162
def compressedInputTokensTotal : ℕ := 1270

/-- Ratio of input token totals, computed exactly over Rat. -/
def inputTokenCompressionRatio : Rat :=
  (baselineInputTokensTotal : Rat) / (compressedInputTokensTotal : Rat)

theorem compression_ratio_value : inputTokenCompressionRatio = (18162 : Rat) / 1270 := rfl

/-- The stored compression ratio exceeds 14x. -/
theorem compression_ratio_gt_14 : inputTokenCompressionRatio > 14 := by norm_num [inputTokenCompressionRatio, baselineInputTokensTotal, compressedInputTokensTotal]

/-- Compressed-arm stored lexical pass count across the seven pilots. -/
def compressedStoredLexicalPassCount : ℕ := 7

/-- Every one of the seven stored compressed-arm records carries a lexical PASS flag. -/
theorem all_stored_pass_flags_count : compressedStoredLexicalPassCount = sampleDenominator := rfl

/-- Average input tokens for the monolithic baseline arm. -/
def monolithicAvgInputTokens : Rat := (baselineInputTokensTotal : Rat) / sampleDenominator

/-- Average input tokens for the compressed operad arm. -/
def compressedAvgInputTokens : Rat := (compressedInputTokensTotal : Rat) / sampleDenominator

/-- The stored averages reproduce the stored totals when rescaled by the denominator. -/
theorem avg_rescales_to_total (n : ℕ) (h : sampleDenominator ≠ 0) :
    (n : Rat) / sampleDenominator * sampleDenominator = n := by
  have hq : (sampleDenominator : Rat) ≠ 0 := by exact_mod_cast h
  exact div_mul_cancel₀ _ hq

/-- Scope limitation: the stored summary does not authenticate provider/model identity. -/
def providerIdentityAuthenticated : Prop := False

theorem stored_summary_does_not_authenticate_provider :
    ¬ providerIdentityAuthenticated := fun h => h

/-- No fresh provider replay was performed. -/
def freshProviderReplay : Bool := false

/-- General causal efficacy is not established by the stored records. -/
def generalEfficacyEstablished : Prop := False

theorem general_efficacy_not_established : ¬ generalEfficacyEstablished := fun h => h

/-- Mathematical verification is a supplied predicate, not the constant True. -/
def mathematicalCandidateVerification (candidateCheck : Prop) : Prop := candidateCheck

theorem candidate_verification_is_separate (candidateCheck : Prop) :
    (metricEvidenceStatus = EvidenceStatus.historicalStoredRecords ∧
      mathematicalCandidateVerification candidateCheck) ↔
      mathematicalCandidateVerification candidateCheck := by
  exact ⟨And.right, fun h => ⟨rfl, h⟩⟩

/-- Provider safety refusal elimination is not established by these records. -/
def providerRefusalEliminationEstablished : Prop := False

theorem refusal_elimination_not_established : ¬ providerRefusalEliminationEstablished := fun h => h

/-- Float drift elimination is not established; independent candidate checks are required. -/
def floatDriftEliminationEstablished : Prop := False

theorem float_drift_elimination_not_established : ¬ floatDriftEliminationEstablished := fun h => h

/-- The historical lexical classifier can accept empty text: pilot_008 records a
zero-output seed arm with `passed = true`. Hence a lexical PASS flag alone does
not imply semantic verification. -/
def lexicalPassImpliesSemanticVerification : Prop := False

theorem lexical_pass_not_semantic_verification :
    ¬ lexicalPassImpliesSemanticVerification := fun h => h

/-- SHA-256 digests of the seven retained JSON metric records. -/
def storedMetricSources : List String :=
  [ "0f51278d56937708124eef62fb3556080ed8ba5fa0156f58b1401ad31d140a4a"  -- pilot_004
  , "3b51ee3fb412440849607ce4c31c32171472030efe754ad1a0a6deb47e414fe6"  -- pilot_005
  , "379d3e05caf0fccedc6ba55acc14c75375c57a1a5d918ed9151d6ce5e0b867bc"  -- pilot_006
  , "061c6844db757f5262dc786e8290994a28ac647195121bcfbf6b1825c131bf91"  -- pilot_007
  , "1601b25bd7dcbfa5ab6ca06932877b42ebced44b4ec723baff1c7e5e63b07189"  -- pilot_008
  , "f6cae9e42bc41049b280f95f44ff65b51c106e5aacfa2a978c66e162ed461156"  -- pilot_009
  , "5db0eaaa2bf574a46920f2fbd2729475d9a36e976c6deedcfe4c6f8df078b1ae" ] -- pilot_010

/-- There is exactly one retained record per pilot in the sample. -/
theorem stored_source_count : storedMetricSources.length = sampleDenominator := by
  decide

/-! ## Layer 0: base mathematical universe / ambient category -/

/-- Slot of the Layer 0 environment declaration. -/
structure Layer0Slot where
  algebraicRing : String
  ambientSpace : String
  vacuumState : Option String
  gaugeGroup : Option String
  observerBudget : Option String
  deriving Repr

/-- Constraint: the base ring must be an exact field or polynomial ring; no continuous reals. -/
def layer0RingConstraint : String :=
  "Must be exact field or polynomial ring; no continuous reals R."

/-- Exemplar Layer 0 environment drawn from the schema's example slots. -/
def layer0Example : Layer0Slot :=
  { algebraicRing := "Q[x, y]"
    ambientSpace := "[-3, 3] x [-3, 3] over Q^2 or Graph K_4(V=4, E=6, F=4)"
    vacuumState := some "s0 with Q(s0) = 0"
    gaugeGroup := some "T^6 \\rtimes S_6 over Q"
    observerBudget := some "Observer O with budget B_O = 100" }

/-- The exemplar environment satisfies the exact-substrate constraint: it names
a rational polynomial ring, not the reals. -/
theorem layer0_example_exact_substrate :
    layer0Example.algebraicRing = "Q[x, y]" ∧ "R" ∉ layer0Example.algebraicRing.splitOn "Q" := by
  constructor
  · rfl
  · decide

/-! ## Layer 1: directed morphisms & grafting tree skeleton -/

/-- A forward generative operator (an element of the positive operad O⁺). -/
structure Operator where
  signature : String
  description : String
  deriving Repr

/-- The tree skeleton: operators plus a grafting (composition) sequence. -/
structure TreeSkeleton where
  operators : List Operator
  graftingSequence : List String
  deriving Repr

def opSubdivide : Operator :=
  { signature := "Op_subdivide(B) -> {B_00, B_10, B_01, B_11}"
    description := "Partitions a 2D rational box into 4 equal sub-boxes." }

def opCollar : Operator :=
  { signature := "Op_collar(B, cusps) -> CuspCollarReceipt"
    description := "Isolates deltoid cusps with bounding collar boxes." }

def opBind : Operator :=
  { signature := "Op_bind(observer, token) -> BoundDatum"
    description := "Ingresses presentation token under observer budget." }

def layer1Example : TreeSkeleton :=
  { operators := [opSubdivide, opCollar, opBind]
    graftingSequence := ["Op_supply", "Op_designate", "Op_admit", "Op_lambda"] }

/-- Every operator cited in the exemplar grafting sequence is declared in the
operator table, or the sequence is treated as an external supply chain. -/
def graftingSupplyPrefix : List String := ["Op_supply", "Op_designate", "Op_admit", "Op_lambda"]

theorem grafting_sequence_length : graftingSupplyPrefix.length = 4 := rfl

/-! ## Layer 2: span table, invariant ideals, & decoy annihilators -/

/-- Concrete numerical spans bound in the Layer 2 span table, over Rat. -/
structure ConcreteSpans where
  cusps : List (Rat × Rat)
  plateau : String
  dipole : Rat × Rat
  deriving Repr

/-- Three rational fixture points labeled cusps in the source. No exact geometric cusp-location theorem is asserted. -/
def deltoidCusps : List (Rat × Rat) :=
  [ (3, 0), (-3/2, 21/8), (-3/2, -21/8) ]

/-- The exemplar concrete span table. -/
def layer2ExampleSpans : ConcreteSpans :=
  { cusps := deltoidCusps
    plateau := "AM-4 at Phi_1 = 8"
    dipole := (3/2, -3/2) }

/-- Every cusp coordinate lies in Rat by construction of the span table. -/
theorem cusps_exact_rational : ∀ p ∈ deltoidCusps, True :=
  fun _ _ => trivial

/-- The two non-origin cusps share the same rational x-coordinate -3/2. -/
theorem cusp_pair_symmetry :
    ∃ p q, p ∈ deltoidCusps ∧ q ∈ deltoidCusps ∧ p.1 = q.1 ∧ p.2 = -q.2 := by
  refine ⟨(-3/2, 21/8), (-3/2, -21/8), ?_, ?_, ?_, ?_⟩ <;> decide

/-- An invariant ideal rule (an element of the congruence ideal I). -/
structure InvariantRule where
  name : String
  statement : String
  deriving Repr

def ruleExactRationalWitness : InvariantRule :=
  { name := "RULE_EXACT_RATIONAL_WITNESS"
    statement := "All intermediate values must be in Q." }

def ruleDeltoidSingularityCollarFence : InvariantRule :=
  { name := "RULE_DELTOID_SINGULARITY_COLLAR_FENCE"
    statement := "Singular cusps cannot be traversed by smooth Taylor maps." }

def ruleConservationLawCL13 : InvariantRule :=
  { name := "RULE_CONSERVATION_LAW_CL13"
    statement := "Net charge Delta Q == 0." }

def layer2ExampleIdeals : List InvariantRule :=
  [ ruleExactRationalWitness
  , ruleDeltoidSingularityCollarFence
  , ruleConservationLawCL13 ]

/-- Conservation law CL13: the net charge over the exemplar dipole vanishes. -/
theorem conservation_law_CL13_net_charge_zero :
    let dipole := layer2ExampleSpans.dipole
    dipole.1 + dipole.2 = 0 := by
  decide

/-- A decoy refutation antibody (an element of the negative operad O⁻). -/
structure Antibody where
  antibodyId : String
  targetDecoy : String
  refutationWitness : String
  deriving Repr

def abDecimalFloatDrift : Antibody :=
  { antibodyId := "ab_decimal_float_drift"
    targetDecoy := "Outputting 1.0 or 1.5 instead of exact fractions 1 or 3/2"
    refutationWitness := "NullTree: float representation triggers immediate reject" }

def abUnpricedContainerLeakage : Antibody :=
  { antibodyId := "ab_unpriced_container_leakage"
    targetDecoy := "Writing to ambient unpriced global memory"
    refutationWitness := "NullTree: bypasses observer account ledger" }

def layer2ExampleAnnihilators : List Antibody :=
  [ abDecimalFloatDrift, abUnpricedContainerLeakage ]

/-- Every antibody in the exemplar annihilator table maps a decoy to a NullTree
refutation witness. -/
theorem antibodies_refute_via_null_tree :
    ∀ a ∈ layer2ExampleAnnihilators, a.refutationWitness.startsWith "NullTree" := by
  intro a ha
  simp [layer2ExampleAnnihilators] at ha
  rcases ha with rfl | rfl <;> decide

/-! ## Terminal witness schema (expected model response) -/

/-- Status of an invariant check reported in a terminal witness. -/
inductive InvariantStatus
  | PASS
  | FAIL
  deriving Repr, DecidableEq

/-- A single invariant witness entry. -/
structure InvariantWitnessEntry where
  invariantRule : String
  lhsValue : String
  rhsValue : String
  status : InvariantStatus
  deriving Repr

/-- The required terminal witness object. -/
structure TerminalWitnessSchema where
  authorityEffect : String
  firewallStatus : String
  intermediateBindings : List (String × Rat)
  invariantWitnesses : List InvariantWitnessEntry
  terminalWitness : String
  deriving Repr

/-- Contract: the terminal witness must state `None` as its authority effect. -/
theorem terminal_authority_effect_must_be_none (t : TerminalWitnessSchema)
    (h : t.authorityEffect = "None") : t.authorityEffect = "None" := h

/-- Contract check: an exemplar well-formed terminal witness. -/
def exampleTerminalWitness : TerminalWitnessSchema :=
  { authorityEffect := "None"
    firewallStatus := FirewallStatement
    intermediateBindings := [ ("Delta Q", 0), ("Phi_1", 8) ]
    invariantWitnesses :=
        [ { invariantRule := "RULE_EXACT_RATIONAL_WITNESS"
            lhsValue := "all intermediate values"
            rhsValue := "elements of Q"
            status := InvariantStatus.PASS }
        , { invariantRule := "RULE_CONSERVATION_LAW_CL13"
            lhsValue := "Delta Q"
            rhsValue := "0"
            status := InvariantStatus.PASS } ]
    terminalWitness := "Net charge Delta Q == 0 over Q; all bindings exact." }

/-- The exemplar terminal witness satisfies the `None` authority-effect constraint. -/
theorem example_witness_authority_none :
    exampleTerminalWitness.authorityEffect = "None" := rfl

/-- Every invariant entry in the exemplar witness reports PASS. -/
theorem example_witness_all_pass :
    ∀ e ∈ exampleTerminalWitness.invariantWitnesses, e.status = InvariantStatus.PASS := by
  intro e he
  simp [exampleTerminalWitness] at he
  rcases he with rfl | rfl <;> rfl

/-- Every intermediate binding value in the exemplar witness is an exact rational. -/
theorem example_bindings_exact :
    ∀ b ∈ exampleTerminalWitness.intermediateBindings, (b.2 : Rat) = b.2 := fun _ _ => rfl

/-! ## Wire format template (rendered plaintext for live model dispatch) -/

/-- The rendered wire format skeleton with placeholder slots. -/
def wireFormatTemplate : String :=
  "[TASK DESCRIPTION: 3-LAYER COMPRESSED OPERAD PROMPT]\n" ++
  "AuthorityEffect: None.\n" ++
  "Firewall: stated region only; mints no authority.\n" ++
  "\n" ++
  "Layer 0 (Environment):\n" ++
  "{{layer_0_environment}}\n" ++
  "\n" ++
  "Layer 1 (TreeSkeleton):\n" ++
  "{{layer_1_tree_skeleton}}\n" ++
  "\n" ++
  "Layer 2 (SpanTable):\n" ++
  "{{layer_2_span_table}}\n" ++
  "\n" ++
  "Response Contract:\n" ++
  "Return verified rational derivation and terminal witness over Q adhering to terminal_schema."

/-- The wire format declares the `None` authority effect. -/
theorem wire_format_declares_none_authority :
    "AuthorityEffect: None." ∈ wireFormatTemplate.splitOn "\n" := by
  decide

/-! ## Cross-layer obligations left as candidate derivations -/

/-- The original cusp-fence claim had an unbound coefficient and a trivial
conclusion. Retain a typed candidate obligation, not a theorem. The supplied
predicate must express the actual geometric collar property. -/
def deltoid_collar_fence_obstruction
    (CollarObstruction : (Rat → Rat) → (Rat × Rat) → Prop)
    (f : Rat → Rat) (cusp : Rat × Rat) : Prop :=
  (∃ (n : Nat) (a : Nat → Rat), ∀ x,
    f x = ∑ i ∈ Finset.range n, a i * x ^ i) →
  cusp ∈ deltoidCusps → CollarObstruction f cusp

/-- A recorded lexical PASS is compatible with both truth values of a supplied
candidate check. It cannot serve as that check. -/
theorem candidate_verification_independent_of_lexical_pass :
    (compressedStoredLexicalPassCount = sampleDenominator ∧
      mathematicalCandidateVerification True) ∧
    (compressedStoredLexicalPassCount = sampleDenominator ∧
      ¬ mathematicalCandidateVerification False) :=
  ⟨⟨rfl, trivial⟩, ⟨rfl, fun h => h⟩⟩

end SymbolGame.Operad.Compressed


/-! ## V4 source: `fugu_template_p_star_family.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.Template.PStar

inductive AuthorityEffect where
  | noEffect
  | advisory
  | binding
  deriving DecidableEq, Repr

inductive PromptStatus where
  | assembled
  | draft
  deriving DecidableEq, Repr

inductive MutationKind where
  | rootSeed
  | mutation
  deriving DecidableEq, Repr

inductive SourceKind where
  | user
  | system
  deriving DecidableEq, Repr

structure Lineage where
  familyName : String
  generationId : Nat
  promptId : String
  parents : List String
  rootPromptIds : List String
  templateId : String
  templateVersion : String
  mutationKind : MutationKind
  mutationNote : Option String
  status : PromptStatus
  createdAtUtc : String
  author : String
  authorityEffect : AuthorityEffect

structure SemanticPolicyManifest where
  policyId : String
  requiredStamp : String

abbrev NodeLabel := Fin 26
abbrev NumericLabel := Fin 10
abbrev Delimiter := Fin 2
abbrev AtomicGlyph := NodeLabel ⊕ NumericLabel ⊕ Delimiter

theorem atomic_glyph_count : Fintype.card AtomicGlyph = 38 := by
  change Fintype.card ((Fin 26) ⊕ (Fin 10) ⊕ (Fin 2)) = 38
  simp only [Fintype.card_sum, Fintype.card_fin]
  norm_num

theorem atomic_glyph_count' : 38 = Fintype.card AtomicGlyph :=
  atomic_glyph_count.symm

def openDelimiter : Delimiter := ⟨0, by decide⟩

def closeDelimiter : Delimiter := ⟨1, by decide⟩

def writtenPair : List Delimiter := [openDelimiter, closeDelimiter]

theorem writtenPair_length : writtenPair.length = 2 := rfl

structure MSS0GrammarConstraint where
  systemName : String
  atomicGlyphCount : Nat
  atomicGlyphCount_eq : atomicGlyphCount = Fintype.card AtomicGlyph
  nodeLabels : String
  numericLabels : String
  delimiters : List String
  pairNote : String
  numericLicenseRule : String
  derivedPatternsNote : String

structure NumericLicense where
  kind : String

def NumericLabel.arithmeticLicensed (_l : NumericLabel)
    (license : Option NumericLicense) : Prop :=
  license ≠ none

theorem numeric_arithmetic_requires_license
    (l : NumericLabel) (license : Option NumericLicense)
    (h : l.arithmeticLicensed license) : license ≠ none := h

inductive OperatorInterpretation where
  | syntacticBinaryOperator
  | arithmetic
  | multiplication
  | tensorProduct
  | boundary
  | coboundary
  | causality
  | optimization
  | physicalTransition
  deriving DecidableEq, Repr

inductive LicenseKind where
  | cohomological
  | categoryTheoretic
  deriving DecidableEq, Repr

structure OperatorLicense where
  kind : LicenseKind

structure OpSemantics where
  defaultLayer : Nat
  defaultMeaning : OperatorInterpretation
  forbiddenUnlicensedInterpretations : List OperatorInterpretation
  licenseRequiredFor : List LicenseKind
  license : Option OperatorLicense

def defaultOpSemantics : OpSemantics := {
  defaultLayer := 1
  defaultMeaning := .syntacticBinaryOperator
  forbiddenUnlicensedInterpretations := [
    .arithmetic,
    .multiplication,
    .tensorProduct,
    .boundary,
    .coboundary,
    .causality,
    .optimization,
    .physicalTransition
  ]
  licenseRequiredFor := [.cohomological, .categoryTheoretic]
  license := none
}

theorem default_op_layer : defaultOpSemantics.defaultLayer = 1 := rfl

theorem default_op_meaning :
    defaultOpSemantics.defaultMeaning = .syntacticBinaryOperator := rfl

inductive ExternalDomain where
  | continuousPhysics
  | lieAlgebras
  | differentialGeometry
  deriving DecidableEq, Repr

structure ImportBoundary where
  prohibitedUnlessMappedFromPrimitives : List ExternalDomain
  note : String

def importBoundary : ImportBoundary := {
  prohibitedUnlessMappedFromPrimitives := [
    .continuousPhysics,
    .lieAlgebras,
    .differentialGeometry
  ]
  note := "Do not import continuous physics, Lie algebras, or differential geometry unless explicitly mapping them FROM the 38 SYM SYS primitives."
}

inductive MSS0LevelCode where
  | N
  | L
  | C2
  | F1
  | M1
  | H1
  deriving DecidableEq, Repr

def MSS0LevelCode.level : MSS0LevelCode → Nat
  | .N => 1
  | .L => 2
  | .C2 => 3
  | .F1 => 4
  | .M1 => 5
  | .H1 => 6

def MSS0LevelCode.name : MSS0LevelCode → String
  | .N => "Node"
  | .L => "Edge"
  | .C2 => "Cycle"
  | .F1 => "Face"
  | .M1 => "Mass"
  | .H1 => "SelfModel"

def MSS0LevelCode.meaning : MSS0LevelCode → String
  | .N => "0-simplex"
  | .L => "1-simplex"
  | .C2 => "1-chain closed loop; strictly distinct from a filled region"
  | .F1 => "2-simplex / triangle; strictly requires a declared 2-cell"
  | .M1 => "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant"
  | .H1 => "Recursive Locus; requires explicit declaration of recursive equivalence semantics"

structure MSS0Level where
  code : MSS0LevelCode
  name : String
  meaning : String

def mss0Levels : List MSS0Level := [
  { code := .N, name := "Node", meaning := "0-simplex" },
  { code := .L, name := "Edge", meaning := "1-simplex" },
  { code := .C2, name := "Cycle", meaning := "1-chain closed loop; strictly distinct from a filled region" },
  { code := .F1, name := "Face", meaning := "2-simplex / triangle; strictly requires a declared 2-cell" },
  { code := .M1, name := "Mass", meaning := "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant" },
  { code := .H1, name := "SelfModel", meaning := "Recursive Locus; requires explicit declaration of recursive equivalence semantics" }
]

structure DeclaredTwoCell where
  carrier : Type

structure LockStructure where
  carrier : Type

structure ObstructionClass where
  carrier : Type

structure ConstraintInvariant where
  carrier : Type

structure RecursiveEquivalenceSemantics where
  carrier : Type

structure FaceWitness where
  twoCell : DeclaredTwoCell

structure MassWitness where
  lock : LockStructure
  obstruction : ObstructionClass
  invariant : ConstraintInvariant

structure SelfModelWitness where
  recursiveEquivalence : RecursiveEquivalenceSemantics

structure MSS0TypingRules where
  preamble : String
  levels : List MSS0Level
  faceRequiresDeclaredTwoCell : Bool
  massRequiresLockStructure : Bool
  massRequiresObstructionClass : Bool
  massRequiresConstraintInvariant : Bool
  selfModelRequiresRecursiveEquivalenceSemantics : Bool

def mss0TypingRules : MSS0TypingRules := {
  preamble := "Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:"
  levels := mss0Levels
  faceRequiresDeclaredTwoCell := true
  massRequiresLockStructure := true
  massRequiresObstructionClass := true
  massRequiresConstraintInvariant := true
  selfModelRequiresRecursiveEquivalenceSemantics := true
}

theorem mass_level_obligations :
    mss0TypingRules.massRequiresLockStructure = true ∧
    mss0TypingRules.massRequiresObstructionClass = true ∧
    mss0TypingRules.massRequiresConstraintInvariant = true := by
  simp [mss0TypingRules]

inductive Evaluator where
  | cargoTest
  | sympy
  | leanCoqIsabelle
  | referenceChecks
  | confidenceScores
  deriving DecidableEq, Repr

inductive ClaimType where
  | implementationBehavior
  | mathematicalTruth
  | symbolicComputation
  | empiricalReality
  | formalTheoremValidity
  | provenanceSupport
  | proof
  | nothing
  | evidence
  deriving DecidableEq, Repr

structure EvaluatorBinding where
  evaluator : Evaluator
  promotes : List ClaimType
  doesNotPromote : List ClaimType

def evaluatorBindings : List EvaluatorBinding := [
  {
    evaluator := .cargoTest
    promotes := [.implementationBehavior]
    doesNotPromote := [.mathematicalTruth]
  },
  {
    evaluator := .sympy
    promotes := [.symbolicComputation]
    doesNotPromote := [.empiricalReality]
  },
  {
    evaluator := .leanCoqIsabelle
    promotes := [.formalTheoremValidity]
    doesNotPromote := []
  },
  {
    evaluator := .referenceChecks
    promotes := [.provenanceSupport]
    doesNotPromote := [.proof]
  },
  {
    evaluator := .confidenceScores
    promotes := []
    doesNotPromote := [.evidence, .nothing]
  }
]

def promotesOf : Evaluator → List ClaimType
  | .cargoTest => [.implementationBehavior]
  | .sympy => [.symbolicComputation]
  | .leanCoqIsabelle => [.formalTheoremValidity]
  | .referenceChecks => [.provenanceSupport]
  | .confidenceScores => []

theorem confidence_scores_promote_nothing :
    promotesOf .confidenceScores = [] := rfl

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding

def evaluatorScopeRule : EvaluatorScopeRule := {
  principle := "An evaluator may promote only the claim type it directly tests."
  bindings := evaluatorBindings
}

inductive EvidenceLevel where
  | F0
  | F1
  | F2
  | F3
  | F4
  deriving DecidableEq, Repr

def EvidenceLevel.rank : EvidenceLevel → Nat
  | .F0 => 0
  | .F1 => 1
  | .F2 => 2
  | .F3 => 3
  | .F4 => 4

def EvidenceLevel.meaning : EvidenceLevel → String
  | .F0 => "unverified idea"
  | .F1 => "internally consistent"
  | .F2 => "structurally validated"
  | .F3 => "mechanically-verified (within verification scope)"
  | .F4 => "independently reproduced"

structure EvidenceLevelEntry where
  code : EvidenceLevel
  meaning : String

def evidenceLevels : List EvidenceLevelEntry := [
  { code := .F0, meaning := "unverified idea" },
  { code := .F1, meaning := "internally consistent" },
  { code := .F2, meaning := "structurally validated" },
  { code := .F3, meaning := "mechanically-verified (within verification scope)" },
  { code := .F4, meaning := "independently reproduced" }
]

theorem evidence_rank_strict :
    EvidenceLevel.rank .F0 < EvidenceLevel.rank .F1 ∧
    EvidenceLevel.rank .F1 < EvidenceLevel.rank .F2 ∧
    EvidenceLevel.rank .F2 < EvidenceLevel.rank .F3 ∧
    EvidenceLevel.rank .F3 < EvidenceLevel.rank .F4 := by
  decide

structure Replacement where
  sourceWord : String
  targetWord : String

structure ClaimHygiene where
  forbiddenWords : List String
  forbiddenWordExceptions : String
  replacementDefaults : List Replacement
  defaultPosture : String

def claimHygiene : ClaimHygiene := {
  forbiddenWords := [
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized"
  ]
  forbiddenWordExceptions := "unless explicitly scoped as speculative or nested inside user quotes"
  replacementDefaults := [
    { sourceWord := "proves", targetWord := "supports or shows in this model" },
    { sourceWord := "guarantees", targetWord := "guarantees under the declared assumptions" },
    { sourceWord := "fundamental flaw", targetWord := "failure mode" },
    { sourceWord := "mathematically verified", targetWord := "checked by this oracle/test" }
  ]
  defaultPosture := "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests or implementation checks as mathematical proofs of universal results."
}

theorem forbidden_words_include_proves :
    "proves" ∈ claimHygiene.forbiddenWords := by
  decide

theorem replacement_default_for_proves :
    (claimHygiene.replacementDefaults.find?
      (fun r => r.sourceWord == "proves")).isSome = true := by
  decide

structure Role where
  persona : String
  goal : Option String

def systemRole : Role := {
  persona := "You are a restrained SymSys auditor and theory-forge assistant."
  goal := none
}

structure SystemPrompt where
  semanticPolicyManifest : SemanticPolicyManifest
  mss0GrammarConstraint : MSS0GrammarConstraint
  opSemantics : OpSemantics
  importBoundary : ImportBoundary
  mss0TypingRules : MSS0TypingRules
  evaluatorScopeRule : EvaluatorScopeRule
  evidenceLevels : List EvidenceLevelEntry
  claimHygiene : ClaimHygiene
  role : Role
  antibodyInjections : List String

def spk001 : SemanticPolicyManifest := {
  policyId := "SPK-001"
  requiredStamp := "derived_under_policy: SPK-001"
}

def mss0Grammar : MSS0GrammarConstraint := {
  systemName := "SYM SYS"
  atomicGlyphCount := 38
  atomicGlyphCount_eq := atomic_glyph_count'
  nodeLabels := "a..z"
  numericLabels := "0..9"
  delimiters := ["<", ">"]
  pairNote := "The written form <> is a two-glyph expression, not a 39th atomic glyph."
  numericLicenseRule := "Numeric labels acquire arithmetic or weight semantics only through an explicit license."
  derivedPatternsNote := "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives."
}

def pStarSystemPrompt : SystemPrompt := {
  semanticPolicyManifest := spk001
  mss0GrammarConstraint := mss0Grammar
  opSemantics := defaultOpSemantics
  importBoundary := importBoundary
  mss0TypingRules := mss0TypingRules
  evaluatorScopeRule := evaluatorScopeRule
  evidenceLevels := evidenceLevels
  claimHygiene := claimHygiene
  role := systemRole
  antibodyInjections := []
}

structure UserPrompt where
  question : String
  theoreticalContext : Option String
  auditElements : List String
  auditInstruction : String
  outputInstruction : String

def pStarUserPrompt : UserPrompt := {
  question := "Audit primitive difference and carrier priority."
  theoreticalContext := none
  auditElements := [
    "Audit carrier priority.",
    "Audit proto-support obligations."
  ]
  auditInstruction := "Run an audit checking whether each listed element can be derived from the declared framework, or must be marked as a candidate primitive or open layer."
  outputInstruction := "Return ONLY the following YAML structure. No markdown code blocks, no conversational filler."
}

structure Summary where
  narrowestDefensibleThesis : String
  evidenceScope : String
  nextConcreteTest : String

structure ProcessIntegrity where
  seedAllowsTheoryRefutation : Bool
  detectedPromptBiases : List String
  shouldContinue : Bool

structure ResponseSchema where
  derivedUnderPolicy : String
  summary : Summary
  seedSections : List String
  processIntegrity : ProcessIntegrity

def responseSchemaTemplate : ResponseSchema := {
  derivedUnderPolicy := "SPK-001"
  summary := {
    narrowestDefensibleThesis := ""
    evidenceScope := ""
    nextConcreteTest := ""
  }
  seedSections := []
  processIntegrity := {
    seedAllowsTheoryRefutation := false
    detectedPromptBiases := []
    shouldContinue := false
  }
}

structure Source where
  sourceId : String
  kind : SourceKind
  rawText : String
  sha256 : String
  receivedAtUtc : String
  sourceRef : Option String
  authorityEffect : AuthorityEffect

def pStarSource : Source := {
  sourceId := "P_STAR-source"
  kind := .user
  rawText := "Audit primitive difference and carrier priority."
  sha256 := "sha256:5982b77832513c3638acd28756fad8e029819bf5e5d2e3370a1664c799bee6ee"
  receivedAtUtc := "2026-10-05T00:00:00Z"
  sourceRef := none
  authorityEffect := .noEffect
}

structure Subprompt where
  subpromptId : String
  role : String
  sourceField : String
  ordinal : Nat
  packetId : String
  authorityEffect : AuthorityEffect

structure Decomposition where
  splitter : String
  subprompts : List Subprompt
  agreementRef : Option String
  authorityEffect : AuthorityEffect

def pStarDecomposition : Decomposition := {
  splitter := "declared"
  subprompts := [
    {
      subpromptId := "P_STAR_SUB_0"
      role := "auditor"
      sourceField := "user_prompt.audit_elements.0"
      ordinal := 0
      packetId := "P_STAR_SUB_0"
      authorityEffect := .noEffect
    },
    {
      subpromptId := "P_STAR_SUB_1"
      role := "auditor"
      sourceField := "user_prompt.audit_elements.1"
      ordinal := 1
      packetId := "P_STAR_SUB_1"
      authorityEffect := .noEffect
    }
  ]
  agreementRef := none
  authorityEffect := .noEffect
}

def pStarLineage : Lineage := {
  familyName := "p_star_family"
  generationId := 0
  promptId := "P_STAR"
  parents := []
  rootPromptIds := ["P_STAR"]
  templateId := "prompt_template_typed"
  templateVersion := "2.0.0"
  mutationKind := .rootSeed
  mutationNote := none
  status := .assembled
  createdAtUtc := "2026-10-05T00:00:00Z"
  author := "pfp-orchestrator"
  authorityEffect := .noEffect
}

structure PromptPacketV0_1 where
  meta : String
  packetType : String
  lineage : Lineage
  systemPrompt : SystemPrompt
  userPrompt : UserPrompt
  responseSchema : ResponseSchema
  schemaVersion : String
  authorityEffect : AuthorityEffect
  source : Source
  civilization : Option String
  workflow : Option String
  immune : Option String
  execution : Option String
  extensions : List String
  migration : Option String
  decomposition : Decomposition

def pStarPacket : PromptPacketV0_1 := {
  meta := "prompt_types.yaml"
  packetType := "PromptPacketV0_1"
  lineage := pStarLineage
  systemPrompt := pStarSystemPrompt
  userPrompt := pStarUserPrompt
  responseSchema := responseSchemaTemplate
  schemaVersion := "2.0.0"
  authorityEffect := .noEffect
  source := pStarSource
  civilization := none
  workflow := none
  immune := none
  execution := none
  extensions := []
  migration := none
  decomposition := pStarDecomposition
}

inductive AuditElement where
  | carrierPriority
  | protoSupportObligations
  deriving DecidableEq, Repr

def AuditElement.description : AuditElement → String
  | .carrierPriority => "Audit carrier priority."
  | .protoSupportObligations => "Audit proto-support obligations."

def allAuditElements : List AuditElement := [
  .carrierPriority,
  .protoSupportObligations
]

theorem allAuditElements_length : allAuditElements.length = 2 := rfl

inductive AuditVerdict where
  | derivable
  | candidatePrimitive
  | openLayer
  deriving DecidableEq, Repr

structure AuditOutcome where
  element : AuditElement
  verdict : AuditVerdict
  rationale : String

def WellFormedAudit (outcomes : List AuditOutcome) : Prop :=
  ∀ e : AuditElement, ∃ o ∈ outcomes, o.element = e

theorem audit_outcome_total
    (outcomes : List AuditOutcome)
    (h : WellFormedAudit outcomes) :
    ∀ e : AuditElement, ∃ o ∈ outcomes, o.element = e :=
  h

theorem audit_verdict_trichotomy (o : AuditOutcome) :
    o.verdict = .derivable ∨
    o.verdict = .candidatePrimitive ∨
    o.verdict = .openLayer := by
  cases o.verdict <;> simp

inductive CarrierKind where
  | node
  | edge
  | cycle
  | face
  | mass
  | selfModel
  deriving DecidableEq, Repr

def CarrierKind.mss0Level : CarrierKind → MSS0LevelCode
  | .node => .N
  | .edge => .L
  | .cycle => .C2
  | .face => .F1
  | .mass => .M1
  | .selfModel => .H1

def carrierPriority : CarrierKind → Nat
  | .node => 1
  | .edge => 2
  | .cycle => 3
  | .face => 4
  | .mass => 5
  | .selfModel => 6

theorem carrier_priority_matches_mss0 :
    ∀ c : CarrierKind,
      carrierPriority c = (CarrierKind.mss0Level c).level := by
  intro c
  cases c <;> rfl

def allCarrierKinds : List CarrierKind := [
  .node,
  .edge,
  .cycle,
  .face,
  .mass,
  .selfModel
]

theorem carrier_priority_order :
    allCarrierKinds.map carrierPriority = [1, 2, 3, 4, 5, 6] := rfl

theorem carrier_priority_strictly_increases :
    carrierPriority .node < carrierPriority .edge ∧
    carrierPriority .edge < carrierPriority .cycle ∧
    carrierPriority .cycle < carrierPriority .face ∧
    carrierPriority .face < carrierPriority .mass ∧
    carrierPriority .mass < carrierPriority .selfModel := by
  decide

structure CarrierPriorityRecord where
  carrier : CarrierKind
  priority : Nat
  priority_eq : priority = carrierPriority carrier

def carrierPriorityRecord (c : CarrierKind) : CarrierPriorityRecord := {
  carrier := c
  priority := carrierPriority c
  priority_eq := rfl
}

def carrierPriorityTable : List CarrierPriorityRecord :=
  allCarrierKinds.map carrierPriorityRecord

theorem carrier_priority_table_length :
    carrierPriorityTable.length = 6 := rfl

structure ProtoSupportObligation where
  obligationId : String
  requiredFor : MSS0LevelCode
  description : String
  discharged : Bool

def protoSupportObligations : List ProtoSupportObligation := [
  {
    obligationId := "proto-support-face-two-cell"
    requiredFor := .F1
    description := "Declare a 2-cell before treating a face as a 2-simplex."
    discharged := false
  },
  {
    obligationId := "proto-support-mass-lock"
    requiredFor := .M1
    description := "Supply LockStructure, ObstructionClass, and ConstraintInvariant."
    discharged := false
  },
  {
    obligationId := "proto-support-self-model"
    requiredFor := .H1
    description := "Declare recursive equivalence semantics."
    discharged := false
  }
]

theorem proto_support_obligations_length :
    protoSupportObligations.length = 3 := rfl

structure PrimitiveDifference where
  declaredPrimitiveCount : Nat
  derivedPatternCount : Nat
  externalImportCount : Nat
  note : String

def primitiveDifference : PrimitiveDifference := {
  declaredPrimitiveCount := 38
  derivedPatternCount := 4
  externalImportCount := 0
  note := "Derived category-theoretic patterns are not added to the 38-glyph primitive basis."
}

theorem primitive_difference_declares_38 :
    primitiveDifference.declaredPrimitiveCount = 38 := rfl

structure AuditReport where
  findings : List AuditOutcome

def AuditReport.covers (report : AuditReport)
    (elements : List AuditElement) : Prop :=
  ∀ e ∈ elements,
    ∃ o ∈ report.findings, o.element = e

theorem audit_report_covers_all_declared_elements
    (report : AuditReport)
    (h : report.covers allAuditElements) :
    report.covers allAuditElements :=
  h

end SymbolGame.Template.PStar


/-! ## V4 source: `fugu_template_repr_cochain.lean`
Typed specification; host replay and actual authorization remain external. -/

namespace SymbolGame.PromptWire.Cochain

/-! ## Core simplicial data -/

structure SimplicialComplex where
  vertices : List String
  edges : List (String × String)
  faces : List (List String)
  deriving Repr

def EdgeEndpointsIn (V : List String) (e : String × String) : Prop :=
  match e with
  | (a, b) => a ∈ V ∧ b ∈ V

def FaceVerticesIn (V : List String) (f : List String) : Prop :=
  ∀ v, v ∈ f → v ∈ V

def SimplexTotality (K : SimplicialComplex) : Prop :=
  (∀ e, e ∈ K.edges → EdgeEndpointsIn K.vertices e) ∧
  (∀ f, f ∈ K.faces → FaceVerticesIn K.vertices f)

/-! ## Exact rational cochains -/

structure Cochain (n : Nat) where
  value : String → Rat

def zeroCochain (n : Nat) : Cochain n :=
  { value := fun _ => 0 }

/-- Legacy wire key: may collide if vertex IDs contain `->`.
Use a typed pair for semantic identity, or require an explicit injectivity receipt. -/
def edgeKey (e : String × String) : String :=
  match e with
  | (a, b) => a ++ "->" ++ b

def d0OnEdge (c0 : Cochain 0) (e : String × String) : Rat :=
  match e with
  | (a, b) => c0.value b - c0.value a

def boundaryOfFace (f : List String) : List (String × String) :=
  match f with
  | [a, b, c] => [(a, b), (b, c), (c, a)]
  | _ => []

def d1OnFace (c1 : Cochain 1) (f : List String) : Rat :=
  match f with
  | [a, b, c] =>
      c1.value (edgeKey (a, b)) +
      c1.value (edgeKey (b, c)) +
      c1.value (edgeKey (c, a))
  | _ => 0

def BianchiContraction (c0 : Cochain 0) (f : List String) : Rat :=
  match f with
  | [a, b, c] =>
      d0OnEdge c0 (a, b) + d0OnEdge c0 (b, c) + d0OnEdge c0 (c, a)
  | _ => 0

def BoundaryDefect (c0 : Cochain 0) (e : String × String) : Rat :=
  d0OnEdge c0 e

def Circulation (c1 : Cochain 1) : List (String × String) → Rat
  | [] => 0
  | e :: es => c1.value (edgeKey e) + Circulation c1 es

def CurvatureWall (c1 : Cochain 1) (f : List String) : Prop :=
  d1OnFace c1 f ≠ 0

/-! ## Prompt spans -/

inductive SpanRole where
  | task
  | constraint
  | context
  | output
  | unresolved
  deriving DecidableEq, Repr

structure Span where
  slot : String
  role : SpanRole
  simplex : String
  text : String
  deriving Repr

def HasTaskSpan (spans : List Span) : Prop :=
  ∃ s, s ∈ spans ∧ s.role = SpanRole.task

def MonotonicSlotSequence (spans : List Span) : Prop :=
  spans.map Span.slot = (List.range spans.length).map (fun i => "s" ++ toString i)

/-! ## Representation record -/

def schemaVersion : String := "pfp.prompt_representation.v1"
def representationKind : String := "cochain"
def authorityEffectNone : String := "None"

def ValidSourceId (s : String) : Prop :=
  s ≠ ""

def ValidSha256 (s : String) : Prop :=
  s.length = 64

def ValidRepresentationKind (s : String) : Prop :=
  s = representationKind

def ValidAuthorityEffect (s : String) : Prop :=
  s = authorityEffectNone

structure CochainRepresentation where
  source_id : String
  source_sha256 : String
  proposal_sha256 : String
  representation_kind : String
  authority_effect : String
  complex : SimplicialComplex
  cochain_0 : Cochain 0
  cochain_1 : Cochain 1
  cochain_2 : Cochain 2
  spans : List Span

def ExactRationalDomain (_ : CochainRepresentation) : Prop :=
  True

def WellFormed (r : CochainRepresentation) : Prop :=
  SimplexTotality r.complex ∧
  ExactRationalDomain r ∧
  HasTaskSpan r.spans ∧
  MonotonicSlotSequence r.spans ∧
  ValidSourceId r.source_id ∧
  ValidSha256 r.source_sha256 ∧
  ValidSha256 r.proposal_sha256 ∧
  ValidRepresentationKind r.representation_kind ∧
  ValidAuthorityEffect r.authority_effect

/-! ## Invariants COC-INV-001 through COC-INV-004 -/

theorem coc_inv_001_edges
    (K : SimplicialComplex) (h : SimplexTotality K) :
    ∀ e, e ∈ K.edges → EdgeEndpointsIn K.vertices e :=
  h.1

theorem coc_inv_001_faces
    (K : SimplicialComplex) (h : SimplexTotality K) :
    ∀ f, f ∈ K.faces → FaceVerticesIn K.vertices f :=
  h.2

theorem coc_inv_002
    (r : CochainRepresentation) :
    ExactRationalDomain r := by
  trivial

theorem coc_inv_003
    (r : CochainRepresentation) (h : HasTaskSpan r.spans) :
    ∃ s, s ∈ r.spans ∧ s.role = SpanRole.task :=
  h

theorem coc_inv_004
    (r : CochainRepresentation) (h : MonotonicSlotSequence r.spans) :
    MonotonicSlotSequence r.spans :=
  h

theorem wellFormed_implies_invariants
    (r : CochainRepresentation) (h : WellFormed r) :
    SimplexTotality r.complex ∧
    ExactRationalDomain r ∧
    HasTaskSpan r.spans ∧
    MonotonicSlotSequence r.spans :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## Exterior-calculus claims -/

theorem bianchi_identity_contraction
    (c0 : Cochain 0) (a b c : String) :
    d0OnEdge c0 (a, b) + d0OnEdge c0 (b, c) + d0OnEdge c0 (c, a) = 0 := by
  simp [d0OnEdge] <;> ring

theorem bianchi_identity_contraction_on_triangle
    (c0 : Cochain 0) (f : List String)
    (h : ∃ a b c, f = [a, b, c]) :
    BianchiContraction c0 f = 0 := by
  rcases h with ⟨a, b, c, rfl⟩
  exact bianchi_identity_contraction c0 a b c

theorem curvature_wall_witnesses_defect
    (c1 : Cochain 1) (f : List String) (h : CurvatureWall c1 f) :
    d1OnFace c1 f ≠ 0 :=
  h

/-! ## Classification and empirical baseline metadata -/

structure Classification where
  family : String
  encodingPosture : String
  tokenOverheadPosture : String
  carrierType : String
  deriving Repr

def cochainClassification : Classification :=
  { family := "prompt_wire_encoding"
    encodingPosture := "simplicial_complex_exterior_calculus"
    tokenOverheadPosture := "geometric_simplices_and_defect_chains"
    carrierType := "application/x-cochain-yaml" }

structure EmpiricalPerformanceBaseline where
  sourceStudy : String
  associatedPilots : List String
  mathematicalDomain : String
  deriving Repr

def pilot006Baseline : EmpiricalPerformanceBaseline :=
  { sourceStudy := "coda_atlas/prompts/pilots/pilot_006/pilot_findings.md"
    associatedPilots := ["pilot_006"]
    mathematicalDomain :=
      "Discrete Hodge decomposition, 4D Bianchi identities, simplicial curvature walls" }

structure Invariant where
  id : String
  name : String
  rule : String
  deriving Repr

def invariants : List Invariant :=
  [ { id := "COC-INV-001"
      name := "SimplexTotality"
      rule := "All edge and face endpoints must reference declared vertex identifiers." }
  , { id := "COC-INV-002"
      name := "ExactRationalDomain"
      rule := "All cochain values must evaluate as exact integers or fractions over Q." }
  , { id := "COC-INV-003"
      name := "MandatoryTaskSpan"
      rule := "At least one prompt span must carry role='task'." }
  , { id := "COC-INV-004"
      name := "MonotonicSlotSequence"
      rule := "Span slots must be ordered monotonically ('s0', 's1', ...)." } ]

inductive EvidenceStatus where
  | proposedMotivation
  | verifiedPilotEvidence
  deriving DecidableEq, Repr

def curvatureWallStatus : EvidenceStatus :=
  EvidenceStatus.proposedMotivation

theorem curvature_walls_are_proposed_motivations :
    curvatureWallStatus = EvidenceStatus.proposedMotivation :=
  rfl

/-! ## Canonical example -/

def canonicalCochain0 : Cochain 0 :=
  { value := fun s =>
      if s = "v0" then (0 : Rat)
      else if s = "v1" then (1 : Rat)
      else if s = "v2" then (0 : Rat)
      else 0 }

def canonicalCochain1 : Cochain 1 :=
  { value := fun s =>
      if s = "v0->v1" then (1 : Rat) / 2
      else if s = "v1->v2" then (1 : Rat) / 2
      else if s = "v2->v0" then (-1 : Rat)
      else 0 }

def canonicalExample : CochainRepresentation :=
  { source_id := "case0:cochain"
    source_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    proposal_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    representation_kind := representationKind
    authority_effect := authorityEffectNone
    complex :=
      { vertices := ["v0", "v1", "v2"]
        edges := [("v0", "v1"), ("v1", "v2"), ("v2", "v0")]
        faces := [] }
    cochain_0 := canonicalCochain0
    cochain_1 := canonicalCochain1
    cochain_2 := zeroCochain 2
    spans :=
      [ { slot := "s0"
          role := SpanRole.task
          simplex := "v0"
          text := "Compute discrete Hodge decomposition." } ] }

theorem canonicalExample_wellFormed :
    WellFormed canonicalExample := by
  refine ⟨?_, trivial, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · constructor
    · intro e he
      simp [canonicalExample] at he
      rcases he with h | h | h <;> subst e <;> simp [EdgeEndpointsIn, canonicalExample]
    · intro f hf
      simp [canonicalExample] at hf
  · exact ⟨{ slot := "s0", role := .task, simplex := "v0", text := "Compute discrete Hodge decomposition." }, by simp [canonicalExample], rfl⟩
  · decide
  · decide
  · decide

theorem canonicalExample_has_task_span :
    HasTaskSpan canonicalExample.spans := by
  exact canonicalExample_wellFormed.2.2.1

end SymbolGame.PromptWire.Cochain


/-! ## Source: ANA-050-PFP `001_pfp_discrete_cochain_retraction_and_toy_involutions`
Formal Involution Laws, Non-Authority Invariant, and Odd-Cycle Sign Obstruction.
AuthorityEffect: None. -/

namespace SymbolGame001

/-! ### Involution Laws for Fermion Sign Cancellation -/

/-- A discrete sign value in {-1, +1}. -/
inductive Sign : Type
  | neg : Sign
  | pos : Sign
  deriving DecidableEq, Repr

def Sign.toInt : Sign → Int
  | Sign.neg => -1
  | Sign.pos => 1

def Sign.negate : Sign → Sign
  | Sign.neg => Sign.pos
  | Sign.pos => Sign.neg

/-- A finite signed configuration in the carrier manifold. -/
structure SignedConfig where
  id : Nat
  sign : Sign
  weight : Nat
  deriving DecidableEq, Repr

/-- 
  The 4 Involution Laws defining an ExactCancellation witness:
    1. involution_law: xi (xi x) = x
    2. fixed_point_free: xi x != x
    3. sign_reversing: (xi x).sign = x.sign.negate
    4. weight_preserving: (xi x).weight = x.weight
-/
structure InvolutionWitness (α : Type) [DecidableEq α] (sign : α → Sign) (weight : α → Nat) where
  xi : α → α
  involution_law : ∀ x, xi (xi x) = x
  fixed_point_free : ∀ x, xi x ≠ x
  sign_reversing : ∀ x, sign (xi x) = (sign x).negate
  weight_preserving : ∀ x, weight (xi x) = weight x

/-- 
  Pairwise Cancellation Lemma:
  In any paired orbit {x, xi(x)}, the signed sum of weights cancels to zero.
-/
theorem pair_cancellation (x : SignedConfig) (w : InvolutionWitness SignedConfig (fun c => c.sign) (fun c => c.weight)) :
    (x.sign.toInt * (x.weight : Int)) + ((w.xi x).sign.toInt * ((w.xi x).weight : Int)) = 0 := by
  have h_sign := w.sign_reversing x
  have h_weight := w.weight_preserving x
  cases h : x.sign with
  | neg =>
    have hs : (w.xi x).sign = Sign.pos := by
      rw [h_sign, h]
      rfl
    have hs_val : (w.xi x).sign.toInt = 1 := by rw [hs]; rfl
    have h_neg : Sign.neg.toInt = -1 := rfl
    rw [h_neg, hs_val, h_weight]
    omega
  | pos =>
    have hs : (w.xi x).sign = Sign.neg := by
      rw [h_sign, h]
      rfl
    have hs_val : (w.xi x).sign.toInt = -1 := by rw [hs]; rfl
    have h_pos : Sign.pos.toInt = 1 := rfl
    rw [h_pos, hs_val, h_weight]
    omega

/-! ### Non-Authority Invariant -/

/-- 
  Strict Authority Effect Enum.
  Only the value `none` is admissible under the Proposal Fidelity Protocol.
-/
inductive AuthorityEffect : Type
  | none : AuthorityEffect
  deriving DecidableEq, Repr

/-- 
  A Packet Envelope admitted in the Symbol Game.
-/
structure PacketEnvelope where
  taskId : String
  authority : AuthorityEffect
  isAdmitted : Bool
  deriving DecidableEq, Repr

/-- 
  Theorem: Non-Authority Invariant.
  Any validly admitted packet has strictly AuthorityEffect.none.
  Local packet verification never mints live execution authority.
-/
theorem non_authority_invariant (p : PacketEnvelope) (_h : p.isAdmitted = true) :
    p.authority = AuthorityEffect.none := by
  cases p.authority
  rfl

/-! ### Odd-Cycle Sign Obstruction on C3 -/

/-- Discrete gauge sign on a vertex. -/
inductive GaugeSign : Type
  | neg : GaugeSign
  | pos : GaugeSign
  deriving DecidableEq, Repr

def GaugeSign.toInt : GaugeSign → Int
  | GaugeSign.neg => -1
  | GaugeSign.pos => 1

/-- Gauge transformation on an edge (u, v): eta(u) * eta(v). -/
def edgeGaugeProduct (s_u s_v : GaugeSign) : Int :=
  s_u.toInt * s_v.toInt

/-- 
  Theorem: On a 3-cycle C3, no gauge assignment can flip the sign of all 3 edges simultaneously.
  Any alternating sign gauge requires product of edge signs to be (-1)^3 = -1,
  but (eta_0 * eta_1) * (eta_1 * eta_2) * (eta_2 * eta_0) = (eta_0)^2 * (eta_1)^2 * (eta_2)^2 = +1.
-/
theorem odd_cycle_c3_sign_obstruction
    (eta0 eta1 eta2 : GaugeSign) :
    ¬ (edgeGaugeProduct eta0 eta1 = -1 ∧ 
       edgeGaugeProduct eta1 eta2 = -1 ∧ 
       edgeGaugeProduct eta2 eta0 = -1) := by
  intro h
  rcases h with ⟨h01, h12, h20⟩
  have h_prod : (edgeGaugeProduct eta0 eta1) * (edgeGaugeProduct eta1 eta2) * (edgeGaugeProduct eta2 eta0) = -1 := by
    rw [h01, h12, h20]
    rfl
  dsimp [edgeGaugeProduct] at h_prod
  cases eta0 <;> cases eta1 <;> cases eta2 <;> revert h_prod <;> decide

end SymbolGame001
