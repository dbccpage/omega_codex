import Std
import Init.Data.Rat

/-!
# Prompt Mathematics
AuthorityEffect: None. GenesisEffect: None.
V4: exact polynomial operad, compressed operad, P-star template and cochain
representation. Independent of the three Std-only canonical modules. The
source templates describe candidate formats, not verified semantic translations.
Recorded pilot data is historical. See CONSOLIDATION.md for the replay command.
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
  decide +kernel

theorem decoy_sum_matches_claim :
    (3 : Rat) + (0 : Rat) = (3 : Rat) := by
  decide +kernel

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
def sampleDenominator : Nat := 7

def baselineInputTokensTotal : Nat := 18162
def compressedInputTokensTotal : Nat := 1270

/-- Ratio of input token totals, computed exactly over Rat. -/
def inputTokenCompressionRatio : Rat :=
  (baselineInputTokensTotal : Rat) / (compressedInputTokensTotal : Rat)

theorem compression_ratio_value : inputTokenCompressionRatio = (18162 : Rat) / 1270 := rfl

/-- The stored compression ratio exceeds 14x. -/
theorem compression_ratio_gt_14 : inputTokenCompressionRatio > 14 := by decide +kernel

/-- Compressed-arm stored lexical pass count across the seven pilots. -/
def compressedStoredLexicalPassCount : Nat := 7

/-- Every one of the seven stored compressed-arm records carries a lexical PASS flag. -/
theorem all_stored_pass_flags_count : compressedStoredLexicalPassCount = sampleDenominator := rfl

/-- Average input tokens for the monolithic baseline arm. -/
def monolithicAvgInputTokens : Rat := (baselineInputTokensTotal : Rat) / sampleDenominator

/-- Average input tokens for the compressed operad arm. -/
def compressedAvgInputTokens : Rat := (compressedInputTokensTotal : Rat) / sampleDenominator

/-- The stored averages reproduce the stored totals when rescaled by the denominator. -/
theorem avg_rescales_to_total (n : Nat) (_ : sampleDenominator ≠ 0) :
    (n : Rat) / sampleDenominator * sampleDenominator = n := by
  exact Rat.div_mul_cancel (by decide +kernel : (sampleDenominator : Rat) ≠ 0)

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
  decide +kernel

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
  · decide +native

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
  refine ⟨(-3/2, 21/8), (-3/2, -21/8), ?_, ?_, rfl, ?_⟩
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · cbv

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
  decide +kernel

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
  rcases ha with rfl | rfl <;> cbv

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
  decide +native

/-! ## Cross-layer obligations left as candidate derivations -/

/-- The original cusp-fence claim had an unbound coefficient and a trivial
conclusion. Retain a typed candidate obligation, not a theorem. The supplied
predicate must express the actual geometric collar property. -/
def deltoid_collar_fence_obstruction
    (CollarObstruction : (Rat → Rat) → (Rat × Rat) → Prop)
    (f : Rat → Rat) (cusp : Rat × Rat) : Prop :=
  (∃ (n : Nat) (a : Nat → Rat), ∀ x,
    f x = ((List.range n).map (fun i => a i * x ^ i)).sum) →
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

def atomicGlyphs : List AtomicGlyph :=
  ((List.finRange 26).map Sum.inl) ++
  ((List.finRange 10).map (Sum.inr ∘ Sum.inl)) ++
  ((List.finRange 2).map (Sum.inr ∘ Sum.inr))

theorem atomic_glyph_count : atomicGlyphs.length = 38 := by decide +kernel

theorem atomic_glyph_count' : 38 = atomicGlyphs.length :=
  atomic_glyph_count.symm

def openDelimiter : Delimiter := ⟨0, by decide +kernel⟩

def closeDelimiter : Delimiter := ⟨1, by decide +kernel⟩

def writtenPair : List Delimiter := [openDelimiter, closeDelimiter]

theorem writtenPair_length : writtenPair.length = 2 := rfl

structure MSS0GrammarConstraint where
  systemName : String
  atomicGlyphCount : Nat
  atomicGlyphCount_eq : atomicGlyphCount = atomicGlyphs.length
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
  decide +kernel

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
  decide +kernel

theorem replacement_default_for_proves :
    (claimHygiene.replacementDefaults.find?
      (fun r => r.sourceWord == "proves")).isSome = true := by
  decide +kernel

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
  «meta» : String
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
  «meta» := "prompt_types.yaml"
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
  decide +kernel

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
  simp only [d0OnEdge, Rat.sub_eq_add_neg]
  calc
    _ = (c0.value a + -c0.value a) + (c0.value b + -c0.value b) +
        (c0.value c + -c0.value c) := by ac_rfl
    _ = 0 := by simp [Rat.add_neg_cancel, Rat.zero_add]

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
  · unfold ValidSourceId; decide +kernel
  · unfold ValidSha256; decide +kernel
  · unfold ValidSha256; decide +kernel

theorem canonicalExample_has_task_span :
    HasTaskSpan canonicalExample.spans := by
  exact canonicalExample_wellFormed.2.2.1

end SymbolGame.PromptWire.Cochain

/-! Source obligations with a `_claim` suffix are propositions. -/

/-! ## fugu_finite_qm_prompt_template.lean (New folder (3)) -/

namespace FiniteQM

/-- Ground scalar fields for exact arithmetic in finite quantum mechanics. -/
inductive ExactScalar
  | rat : Rat → ExactScalar
  | gaussianRat : Rat → Rat → ExactScalar
  | algebraic : String → ExactScalar

def ExactScalar.zero : ExactScalar := ExactScalar.rat 0
def ExactScalar.one : ExactScalar := ExactScalar.rat 1

instance : Zero ExactScalar := ⟨ExactScalar.zero⟩
instance : One ExactScalar := ⟨ExactScalar.one⟩

/-- Gaussian rational arithmetic representation. -/
structure GaussianRat where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace GaussianRat

def conj (z : GaussianRat) : GaussianRat :=
  ⟨z.re, -z.im⟩

def normSq (z : GaussianRat) : Rat :=
  z.re * z.re + z.im * z.im

def add (a b : GaussianRat) : GaussianRat :=
  ⟨a.re + b.re, a.im + b.im⟩

def mul (a b : GaussianRat) : GaussianRat :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add GaussianRat := ⟨add⟩
instance : Mul GaussianRat := ⟨mul⟩

end GaussianRat

/-- Finite dimensional Hilbert carrier over Gaussian rationals. -/
structure FiniteCarrier (dim : Nat) where
  basis : Fin dim → String
  metric : Fin dim → Fin dim → GaussianRat

/-- Cochain complex data for finite QM: C₀ → C₁ → C₂ with d₁ ∘ d₀ = 0. -/
structure CochainComplex (n0 n1 n2 : Nat) where
  d0 : (Fin n0 → Rat) → (Fin n1 → Rat)
  d1 : (Fin n1 → Rat) → (Fin n2 → Rat)
  d0_linear : ∀ (a b : Rat) (x y : Fin n0 → Rat) (i : Fin n1),
    d0 (fun j => a * x j + b * y j) i = a * d0 x i + b * d0 y i
  d1_linear : ∀ (a b : Rat) (x y : Fin n1 → Rat) (i : Fin n2),
    d1 (fun j => a * x j + b * y j) i = a * d1 x i + b * d1 y i
  nilpotent : ∀ (x : Fin n0 → Rat), d1 (d0 x) = fun _ => 0

def l1Norm {n : Nat} (v : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + (v i).abs) 0

def lInfinityNorm {n : Nat} (v : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => max acc ((v i).abs)) 0

def innerProduct {n : Nat} (u v : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + u i * v i) 0

/-- L1 primal-dual exact optimality certificate for r = c - d0(a). -/
structure L1DualCertificate (n0 n1 n2 : Nat) (C : CochainComplex n0 n1 n2)
    (c : Fin n1 → Rat) where
  potential : Fin n0 → Rat
  residual : Fin n1 → Rat
  dualWitness : Fin n1 → Rat
  residual_eq : residual = fun i => c i - C.d0 potential i
  dual_cocycle : ∀ (x : Fin n0 → Rat), innerProduct dualWitness (C.d0 x) = 0
  dual_norm_bound : lInfinityNorm dualWitness ≤ 1
  duality_achieved : l1Norm residual = innerProduct dualWitness c

/-- Sorkin higher-order interference curvature Γ₂ = ‖d₁ c‖₁. -/
def sorkinCurvature {n0 n1 n2 : Nat} (C : CochainComplex n0 n1 n2) (c : Fin n1 → Rat) : Rat :=
  l1Norm (C.d1 c)

/-- Colored operad signatures and operations for the Operadic Derivation Framework. -/
structure ColoredOperad (Color : Type) where
  Op : List Color → Color → Type
  id : (c : Color) → Op [c] c
  graft : {c : Color} → {cs : List Color} → {d : Color} → {ds : List Color} →
    (i : Nat) → Op cs c → Op ds d → Op (cs.take i ++ ds ++ cs.drop (i + 1)) c

/-- Standard algebraic operad families catalogued for Finite QM. -/
inductive OperadFamily
  | As
  | Com
  | Lie
  | Pois
  | Gerst
  | BV
  | Dend
  | PreLie
  | PostLie
  | Braid
  | KoszulDual : OperadFamily → OperadFamily
  | Infinity : OperadFamily → OperadFamily

/-- Mission 1: Carrier specification. -/
structure Mission1_Carrier where
  objects : List String
  coefficientRing : String
  dimension : Nat
  orientationSign : Int
  boundaryConditions : List String
  quantifiers : List String
  admittedAssumptions : List String
  targetClaim : String

/-- Mission 2: Operadic construction and derivation tree. -/
structure Mission2_Construction (Color : Type) where
  operadFamily : OperadFamily
  operations : List (List Color × Color × String)
  derivationTree : String
  licensingTheorems : List String
  dimensionCheck : Bool
  carrierMatch : Bool

/-- Mission 3: Relations, gauge equivalences, and decoys. -/
structure Mission3_RelationsAndTraps where
  quotientGroup : String
  gaugeEquivalences : List String
  orientationConsistency : Bool
  decoyEquation : String
  forbiddenShortcut : String
  invariantRejectionWitness : String
  policyRefusalDistinctFromAlgebraic : Bool

/-- Mission 4: Exact mathematical certificate. -/
structure Mission4_Certificate where
  primalDualPair : Option (List Rat × List Rat)
  matrixIdentity : Option (List (List Rat))
  polynomialCertificate : Option String
  finiteCover : Option (List Nat)
  checkerAnchor : String
  authorityEffectNone : Bool

/-- Density matrix state over a finite carrier. -/
structure DensityState (dim : Nat) where
  matrix : Fin dim → Fin dim → GaussianRat
  hermitian : ∀ i j, matrix i j = GaussianRat.conj (matrix j i)
  traceOne : (List.finRange dim).foldl (fun acc i => acc + (matrix i i).re) 0 = 1
  positiveSemidefinite : ∀ (v : Fin dim → GaussianRat),
    ((List.finRange dim).foldl (fun acc i =>
      acc + (List.finRange dim).foldl (fun acc' j =>
        acc' + (GaussianRat.conj (v i) * matrix i j * v j).re) 0) 0) ≥ 0

/-- Completely Positive Trace Preserving (CPTP) discrete transition map. -/
structure CPTPMap (dimIn dimOut : Nat) where
  krausCount : Nat
  kraus : Fin krausCount → (Fin dimOut → Fin dimIn → GaussianRat)
  tracePreserving : ∀ (j k : Fin dimIn),
    (List.finRange krausCount).foldl (fun acc m =>
      acc + (List.finRange dimOut).foldl (fun acc' i =>
        acc' + GaussianRat.conj (kraus m i j) * kraus m i k) (⟨0, 0⟩ : GaussianRat))
      (⟨0, 0⟩ : GaussianRat) = ⟨if j = k then 1 else 0, 0⟩

/-- The columns 1 and i have zero real overlap but nonzero imaginary overlap. -/
theorem imaginary_overlap_rejected (channel : CPTPMap 2 1)
    (one : channel.krausCount = 1)
    (cols : ∀ m, channel.kraus m 0 0 = ⟨1, 0⟩ ∧ channel.kraus m 0 1 = ⟨0, 1⟩) :
    False := by
  obtain ⟨n, K, h⟩ := channel
  change n = 1 at one
  subst n
  have eq := h 0 1
  change (⟨0, 0⟩ : GaussianRat) + ((⟨0, 0⟩ : GaussianRat) +
    GaussianRat.conj (K 0 0 0) * K 0 0 1) = ⟨0, 0⟩ at eq
  have hc : K 0 0 0 = ⟨1, 0⟩ ∧ K 0 0 1 = ⟨0, 1⟩ := cols 0
  rw [hc.1, hc.2] at eq
  exact (by decide +kernel : (⟨0, 0⟩ : GaussianRat) + ((⟨0, 0⟩ : GaussianRat) +
    GaussianRat.conj ⟨1, 0⟩ * ⟨0, 1⟩) ≠ ⟨0, 0⟩) eq

/-- Discrete unitary evolution via Cayley transform step. -/
structure CayleyStep (dim : Nat) where
  hamiltonian : Fin dim → Fin dim → GaussianRat
  hamiltonian_hermitian : ∀ i j, hamiltonian i j = GaussianRat.conj (hamiltonian j i)

/-- CHSH contextuality certificate over finite measurement settings. -/
structure CHSHCertificate where
  correlations : Fin 2 → Fin 2 → Rat
  bounded : ∀ i j, (correlations i j).abs ≤ 1

namespace CHSHCertificate

def bellExpression (c : CHSHCertificate) : Rat :=
  c.correlations 0 0 + c.correlations 0 1 + c.correlations 1 0 - c.correlations 1 1

def classicalBoundSatisfied (c : CHSHCertificate) : Prop := c.bellExpression.abs ≤ 2

/-- A numerical bound alone supplies no quantum realization. -/
def quantumBoundSatisfied (c : CHSHCertificate) : Prop :=
  c.bellExpression * c.bellExpression ≤ 8

theorem bounds_separate :
    ∃ c : CHSHCertificate, c.bellExpression = 5 / 2 ∧
      ¬ c.classicalBoundSatisfied ∧ c.quantumBoundSatisfied := by
  let c : CHSHCertificate :=
    ⟨fun i j => if i = 1 ∧ j = 1 then -5 / 8 else 5 / 8,
     by intro i j; split <;> decide +kernel⟩
  refine ⟨c, ?_⟩
  unfold classicalBoundSatisfied quantumBoundSatisfied
  decide +kernel

end CHSHCertificate

/-- Fragile attack and negative control suite. -/
inductive AttackMode
  | SignReversal
  | InadmissibleQuotient
  | NonconservedDual
  | RivalCarrier
  | ValidControl

structure RobustnessAttack where
  mode : AttackMode
  nearMissCandidate : String
  rejectingInvariant : String
  controlSurvived : Bool

/-- The final status of a derivation step. -/
inductive DerivationStatus
  | CheckedFiniteResult (certificate : Mission4_Certificate)
  | ConditionalResult (assumptions : List String)
  | CounterexampleExhibited (rival : String)
  | UnresolvedObstruction (obstruction : String) (nextLemma : String)

/-- Comprehensive PFP Protocol Derivation Record. -/
structure PFPDerivationRecord (Color : Type) where
  schemaId : String := "omega.pfp.finite-qm.prompt-template.v2"
  authorityEffect : String
  authorityEffect_none : authorityEffect = "None"
  m1 : Mission1_Carrier
  m2 : Mission2_Construction Color
  m3 : Mission3_RelationsAndTraps
  m4 : Mission4_Certificate
  attackAudit : List RobustnessAttack
  finalStatus : DerivationStatus

/-- Open claim. Exactness of L1 primal-dual certificate guarantees minimality of the residual. -/
def l1_duality_gap_zero_claim (n0 n1 n2 : Nat) (C : CochainComplex n0 n1 n2)
    (c : Fin n1 → Rat) (cert : L1DualCertificate n0 n1 n2 C c) : Prop :=
  ∀ (potential' : Fin n0 → Rat),
      l1Norm cert.residual ≤ l1Norm (fun i => c i - C.d0 potential' i)
/-- Open claim. Vanishing Sorkin curvature Γ₂ = 0 characterizes closed 1-chains. -/
def sorkin_curvature_zero_iff_cocycle_claim (n0 n1 n2 : Nat) (C : CochainComplex n0 n1 n2)
    (c : Fin n1 → Rat) : Prop :=
  sorkinCurvature C c = 0 ↔ (∀ i : Fin n2, C.d1 c i = 0)
/-- Theorem: Nilpotency of cochain boundary enforces exact cochains have zero Sorkin curvature. -/
theorem exact_cochain_zero_curvature (C : CochainComplex n0 n1 n2)
    (a : Fin n0 → Rat) : sorkinCurvature C (C.d0 a) = 0 := by
  simp only [sorkinCurvature, C.nilpotent, l1Norm, Rat.abs_zero, Rat.add_zero]
  have foldZero (xs : List (Fin n2)) :
      xs.foldl (fun acc _ => acc) (0 : Rat) = 0 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact foldZero _
/-- Theorem: Decoy subtraction theorem. -/
theorem decoy_subtraction_preserves_invariant (raw gauge decoy : Rat)
    (hg : gauge = 0) (hd : decoy = 0) : raw - gauge - decoy = raw := by
  simp [hg, hd, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
/-- Theorem: AuthorityEffect is invariant under pure mathematical derivations. -/
theorem authority_effect_remains_none {Color : Type} (rec : PFPDerivationRecord Color) :
    rec.authorityEffect = "None" := rec.authorityEffect_none
end FiniteQM

/-! ## fugu_06_margarita_primal_dual.lean (New folder (3)) -/

namespace Margarita

open FiniteQM

def residual (C : CochainComplex n0 n1 n2)
    (c : Fin n1 → Rat) (a : Fin n0 → Rat) : Fin n1 → Rat :=
  fun i => c i - C.d0 a i

/-- A rational value of Φ₁ requires an attaining potential and a lower bound
against every potential on the declared carrier. -/
def HasPrimalOptimum (C : CochainComplex n0 n1 n2) (c : Fin n1 → Rat)
    (a : Fin n0 → Rat) : Prop :=
  ∀ b, l1Norm (residual C c a) ≤ l1Norm (residual C c b)

theorem certified_optimality (C : CochainComplex n0 n1 n2) (c : Fin n1 → Rat)
    (cert : L1DualCertificate n0 n1 n2 C c)
    (weakDuality : ∀ b, innerProduct cert.dualWitness c ≤ l1Norm (residual C c b)) :
    HasPrimalOptimum C c cert.potential := by
  intro b
  have h := weakDuality b
  rw [← cert.duality_achieved, cert.residual_eq] at h
  exact h

inductive GateState where
  | exact | stabilizedSurvivor | openObstruction | unverified
  deriving DecidableEq, Repr

/-- The supplied value is the result of replay on an admitted carrier. -/
def classify (primal : Option Rat) (curvature : Rat) : GateState :=
  match primal with
  | none => .unverified
  | some phi =>
    if curvature ≠ 0 then .openObstruction
    else if phi = 0 then .exact else .stabilizedSurvivor

theorem missing_certificate_is_unverified (curvature : Rat) :
    classify none curvature = .unverified := rfl

/-- TieR uses an ordered separating key on residuals. Existence of a least
key in the optimal set is a separate obligation. -/
structure TieR (C : CochainComplex n0 n1 n2) (c : Fin n1 → Rat) where
  key : (Fin n1 → Rat) → List Rat
  injectiveKey : ∀ x y, key x = key y → x = y
  potential : Fin n0 → Rat
  optimal : HasPrimalOptimum C c potential
  leastKey : ∀ other, HasPrimalOptimum C c other →
    ¬ List.Lex (fun x y : Rat => x < y) (key (residual C c other)) (key (residual C c potential))

end Margarita

/-! ## fugu_10_annushka_oil_spill.lean (New folder (3)) -/

namespace Annushka

open FiniteQM

/-- Checked edge-coordinate transport with its inverse and commuting squares.
Dimensions and scalars are inherited from the finite cochain contract. -/
structure EdgeTransport (C D : CochainComplex n0 n1 n2) where
  forward : (Fin n1 → Rat) → (Fin n1 → Rat)
  backward : (Fin n1 → Rat) → (Fin n1 → Rat)
  backward_forward : ∀ x, backward (forward x) = x
  forward_backward : ∀ x, forward (backward x) = x
  commute_d0 : ∀ x, forward (C.d0 x) = D.d0 x
  commute_d1 : ∀ x, D.d1 (forward x) = C.d1 x

theorem closed_iff {C D : CochainComplex n0 n1 n2} (T : EdgeTransport C D) (x : Fin n1 → Rat) :
    D.d1 (T.forward x) = (fun _ => 0) ↔ C.d1 x = (fun _ => 0) := by
  rw [T.commute_d1]

theorem exact_iff {C D : CochainComplex n0 n1 n2} (T : EdgeTransport C D) (x : Fin n1 → Rat) :
    (∃ a, D.d0 a = T.forward x) ↔ (∃ a, C.d0 a = x) := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    rw [← T.backward_forward (C.d0 a), T.commute_d0, h, T.backward_forward]
  · rintro ⟨a, rfl⟩
    exact ⟨a, (T.commute_d0 a).symm⟩

def reverseEdge (e : Nat × Nat) : Nat × Nat := (e.2, e.1)

theorem reverse_edge_involutive (e : Nat × Nat) :
    reverseEdge (reverseEdge e) = e := by cases e <;> rfl

theorem ordered_edge_reversal_refutes_orientation_blindness :
    (0 : Nat) < 1 ∧ ¬ (reverseEdge (0, 1)).1 < (reverseEdge (0, 1)).2 := by
  decide

/-- Betti invariance requires the supplied rank calculation to respect both
commuting squares. The transport proofs above check closedness and exactness. -/
def BettiInvariantClaim (betti : CochainComplex n0 n1 n2 → Nat × Nat × Nat)
    (C D : CochainComplex n0 n1 n2) (_ : EdgeTransport C D) : Prop :=
  betti C = betti D

end Annushka

/-! ## fugu_finite_qm_operad_catalog.lean (New folder (3)) -/

/-!
  Finite quantum-mechanics operad reference catalog, projected from the pinned
  source collections recorded in `omega.pfp.operad-reference-catalog.v1`.
  This file records the catalog's kinds, signatures, coverage counts, source
  pins, claim hygiene, and binding/witness structure as Lean declarations.
  Open claims are recorded as propositions.
-/

namespace Omega.PFP.FiniteQMOperadCatalog

/-! ## Schema and revision pins -/

def schemaId : String := "omega.pfp.operad-reference-catalog.v1"

def sourceRevision : String :=
  "39ffdbb2709001c6607b3f0d94f0af3236dfb905"

def companionSourceRevision : String :=
  "b72fad2cb34e183ef0c58aba4f252424cd3c18c9"

inductive AuthorityEffect where
  | none
  deriving Repr, BEq

def authorityEffect : AuthorityEffect := AuthorityEffect.none

theorem authority_effect_is_none : authorityEffect = AuthorityEffect.none := rfl

/-! ## Entry kinds, evidence, residual effects -/

inductive EntryKind where
  | hostGuard
  | hostOperation
  | identity
  | literature
  | nativeType
  | qmBinding
  | qmPromptFamily
  | runtimeOperation
  | skillOperation
  | templateFamily
  deriving Repr, BEq

def kindName : EntryKind → String
  | .hostGuard => "host_guard"
  | .hostOperation => "host_operation"
  | .identity => "identity"
  | .literature => "literature"
  | .nativeType => "native_type"
  | .qmBinding => "qm_binding"
  | .qmPromptFamily => "qm_prompt_family"
  | .runtimeOperation => "runtime_operation"
  | .skillOperation => "skill_operation"
  | .templateFamily => "template_family"

inductive QmStage where
  | adsCft | authorization | causalQft | computation | constructorTheory
  | continuumInterface | dressingField | engineCustody | fermionSign
  | finiteGauge | finiteHilbert | finiteObstruction | finiteQcd | finiteQed
  | finiteQg | finiteQmCore | finiteQmDynamics | finiteQmStructure
  | finiteTopological | genesis | genesisToHigher | implementation
  | implementationCore | implementationSibling | l1Emergence | l1ToL2
  | loopQuantumGravity | majorana | mssnSn | mutuallyUnbiasedBases
  | observerPresheaf | pregenesis | tensorComposition | wdp
  deriving Repr, BEq

def qmStages : List QmStage :=
  [.adsCft, .authorization, .causalQft, .computation, .constructorTheory,
   .continuumInterface, .dressingField, .engineCustody, .fermionSign,
   .finiteGauge, .finiteHilbert, .finiteObstruction, .finiteQcd, .finiteQed,
   .finiteQg, .finiteQmCore, .finiteQmDynamics, .finiteQmStructure,
   .finiteTopological, .genesis, .genesisToHigher, .implementation,
   .implementationCore, .implementationSibling, .l1Emergence, .l1ToL2,
   .loopQuantumGravity, .majorana, .mssnSn, .mutuallyUnbiasedBases,
   .observerPresheaf, .pregenesis, .tensorComposition, .wdp]

/-! ## Pinned sources -/

structure SourcePin where
  path : String
  byteLength : Nat
  sha256 : String

def pinnedSources : List SourcePin :=
  [ { path := "omega_engine/crates_rs/omega_operad_theory/src/geometric/little_disks.rs"
    , byteLength := 5328
    , sha256 := "c53824719e69a512fe253ba84e44c60181f202889e08642eb18697993bacb50c" }
  , { path := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs"
    , byteLength := 6997
    , sha256 := "b7dcabbf311c71d949103c83c397c1b3b32977435497cb1e7496ebe8462ed3a0" }
  , { path := "omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs"
    , byteLength := 41017
    , sha256 := "c324dc40d52818d23c350f65d7713acab9e81db6593ffcd6dd904086069807bd" }
  , { path := "omega_engine_operads/skill_operad/json/capability_catalog.v1.json"
    , byteLength := 340653
    , sha256 := "c93a39b40f4a6c64947effc27c3eec38629dc4f50b3f244a864213cc71bea43a" }
  , { path := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , byteLength := 94651
    , sha256 := "1c70ca420b8aee9623a8d28e07964aa7b58cfdd10f9b2897f39ab55b33a09b9c" }
  , { path := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , byteLength := 7690
    , sha256 := "e21b692dbd6f190c0623b21d5112f3247568aea757713d5e407fb1e16def1bee" }
  , { path := "omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag.json"
    , byteLength := 4923533
    , sha256 := "ae5ba1f871ed68cc2fd95a78f8061934c00c4b1d6835e6c1aa2acd3cfff3f326" }
  , { path := "omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag_operads.binding.yaml"
    , byteLength := 26597
    , sha256 := "3c48635fc3426e5282af271dd52e160f97f64cf8ed1b41f83c1bee7835e51d59" }
  , { path := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml"
    , byteLength := 6965
    , sha256 := "92b4f0e6b683a556f926b9ea64472000d53c68df72148a94d638982333c5e7ee" }
  , { path := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml"
    , byteLength := 9202
    , sha256 := "8606c60b81d9c044a7742c3281faa93532f1583d3a56828631cb680c26c1a115" }
  , { path := "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/miner.py"
    , byteLength := 76855
    , sha256 := "2aa37d5f52503d0a8a9ca13d500e3687601f5d67d78bc067df7a31c712c3252a" }
  , { path := "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/remaining_142_specs.py"
    , byteLength := 27653
    , sha256 := "5eb39a55cafd0fa5b689c66fee8ee631b378cc1c86b38652f0c19c9fab09c712" } ]

/-! ## Catalog entries -/

structure CatalogEntry where
  id : String
  name : String
  kind : EntryKind
  evidence : String
  source : String
  arity : Nat := 0
  inputs : List String := []
  output : String := ""
  binding : String := ""
  residualEffect : String := ""

/-- The eight declared host guards. -/
def hostGuardEntries : List CatalogEntry :=
  [ { id := "host_guard:ara.refuse_undeclared_omission"
    , name := "ara.refuse_undeclared_omission"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_omissions" }
  , { id := "host_guard:ara.refuse_unrecomputed_hash"
    , name := "ara.refuse_unrecomputed_hash"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Ledger.source_hashes"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_mutated" }
  , { id := "host_guard:glossa.refuse_missing_claim_envelope"
    , name := "glossa.refuse_missing_claim_envelope"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Paper"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_claim_envelope_missing" }
  , { id := "host_guard:gti.refuse_duplicate_test_basename"
    , name := "gti.refuse_duplicate_test_basename"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_collision" }
  , { id := "host_guard:gti.refuse_sys_path_hack"
    , name := "gti.refuse_sys_path_hack"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_path_hack" }
  , { id := "host_guard:sfh.refuse_bare_except"
    , name := "sfh.refuse_bare_except"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_fires_on" }
  , { id := "host_guard:sfh.refuse_pass_handler"
    , name := "sfh.refuse_pass_handler"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_fires_on" }
  , { id := "host_guard:sfh.refuse_rust_unwrap"
    , name := "sfh.refuse_rust_unwrap"
    , kind := .hostGuard
    , evidence := "HOST_GUARD_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "TypedRefusalOrContinue"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_fires_on" } ]

/-- The fifteen host-bound operations. -/
def hostOperationEntries : List CatalogEntry :=
  [ { id := "host_operation:ara.bind_source_hashes", name := "ara.bind_source_hashes"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "Ledger.source_hashes"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_bind" }
  , { id := "host_operation:ara.receipt", name := "ara.receipt"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.verdict"], output := "Receipt"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_receipt" }
  , { id := "host_operation:ara.refute", name := "ara.refute"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Ledger.source_hashes", "Audit"], output := "Audit.verdict"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_ara_refute" }
  , { id := "host_operation:glossa.merge_hits", name := "glossa.merge_hits"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Audit.hype_hits", "Audit.hype_hits"], output := "Audit.hype_hits"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_merge" }
  , { id := "host_operation:glossa.propose_replacements", name := "glossa.propose_replacements"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.hype_hits"], output := "Audit.lint_diff"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_replacements" }
  , { id := "host_operation:glossa.report", name := "glossa.report"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.lint_diff"], output := "Audit"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_report" }
  , { id := "host_operation:glossa.scan_hype_code", name := "glossa.scan_hype_code"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Audit.hype_hits"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_code" }
  , { id := "host_operation:glossa.scan_hype_prose", name := "glossa.scan_hype_prose"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Paper"], output := "Audit.hype_hits"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_glossa_prose" }
  , { id := "host_operation:gti.layout_check", name := "gti.layout_check"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["State"], output := "Audit.layout_findings"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_layout" }
  , { id := "host_operation:gti.receipt", name := "gti.receipt"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Audit.shadow_violations", "Audit.layout_findings"], output := "Receipt"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_receipt" }
  , { id := "host_operation:gti.shadow_scan", name := "gti.shadow_scan"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Audit.shadow_violations"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_gti_shadow" }
  , { id := "host_operation:mnc.gate", name := "mnc.gate"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 2, inputs := ["Code.purged", "Audit"], output := "Code"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_mnc_gate" }
  , { id := "host_operation:mnc.purge", name := "mnc.purge"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Code.purged"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_mnc_purge" }
  , { id := "host_operation:sfh.report", name := "sfh.report"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Audit.sfh_findings"], output := "Audit"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_report" }
  , { id := "host_operation:sfh.scan", name := "sfh.scan"
    , kind := .hostOperation, evidence := "HOST_BINDING_DECLARED"
    , source := "omega_engine_operads/skill_operad/yaml/op_inventory.yaml"
    , arity := 1, inputs := ["Code"], output := "Audit.sfh_findings"
    , binding := "omega_engine_operads/skill_operad/resolver/executors.py::_scan" } ]

/-- The ten registry identity operations. -/
def identityEntries : List CatalogEntry :=
  [ { id := "identity:id_audit", name := "id_audit", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Audit"], output := "Audit"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_code", name := "id_code", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Code"], output := "Code"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_contract", name := "id_contract", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Contract"], output := "Contract"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_diagram", name := "id_diagram", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Diagram"], output := "Diagram"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_ledger", name := "id_ledger", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Ledger"], output := "Ledger"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_paper", name := "id_paper", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Paper"], output := "Paper"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_post", name := "id_post", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Post"], output := "Post"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_proof", name := "id_proof", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Proof"], output := "Proof"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_receipt", name := "id_receipt", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["Receipt"], output := "Receipt"
    , residualEffect := "residual_unknown" }
  , { id := "identity:id_state", name := "id_state", kind := .identity
    , evidence := "REGISTRY_DECLARATION"
    , source := "omega_engine_operads/skill_operad/json/operad_signature.json"
    , arity := 1, inputs := ["State"], output := "State"
    , residualEffect := "residual_unknown" } ]

/-- The twelve native operad-related type declarations. -/
def nativeTypeEntries : List CatalogEntry :=
  [ { id := "native_type:AlgebraModule", name := "AlgebraModule", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:BarCobarResolution", name := "BarCobarResolution", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:ColouredCooperad", name := "ColouredCooperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:ExactIntervalOperad", name := "ExactIntervalOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/geometric/little_disks.rs" }
  , { id := "native_type:KoszulDualBuilder", name := "KoszulDualBuilder", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:LittleDisksConfiguration", name := "LittleDisksConfiguration", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:MonoidalOperad", name := "MonoidalOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:OEASWorkflowOperad", name := "OEASWorkflowOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:OperadicModule", name := "OperadicModule", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:PlanarColoredOperad", name := "PlanarColoredOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:QuadraticOperad", name := "QuadraticOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" }
  , { id := "native_type:SymmetricColoredOperad", name := "SymmetricColoredOperad", kind := .nativeType
    , evidence := "SOURCE_TYPE_DECLARATION_NOT_GENERAL_THEOREM"
    , source := "omega_engine/crates_rs/omega_operad_theory/src/lib.rs" } ]

/-- The single native runtime operation (separate execution receipt required). -/
def runtimeEntries : List CatalogEntry :=
  [ { id := "runtime_operation:cochain_evaluate", name := "cochain_evaluate"
    , kind := .runtimeOperation
    , evidence := "SOURCE_DECLARED_NATIVE_ACTION_SEPARATE_EXECUTION_RECEIPT_REQUIRED"
    , source := "omega_engine/crates_rs/omega_symbol_game_runtime/src/cochain.rs"
    , arity := 4
    , inputs := ["PromptCellComplex", "EdgeCochain", "PrimalPotential", "DualWitness"]
    , output := "CochainDisposition" } ]

/-- The two prompt template families. -/
def templateEntries : List CatalogEntry :=
  [ { id := "template_family:template_operad_categorical/categorical_operad_family"
    , name := "template_operad_categorical/categorical_operad_family"
    , kind := .templateFamily, evidence := "TEMPLATE_DECLARATION"
    , source := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml" }
  , { id := "template_family:template_operad_compressed/compressed_operad_family"
    , name := "template_operad_compressed/compressed_operad_family"
    , kind := .templateFamily, evidence := "TEMPLATE_DECLARATION"
    , source := "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_compressed.yaml" } ]

/-- Bounded literature references: published operad-type names, not executable. -/
def literatureSourceArxivTypes : String := "https://arxiv.org/abs/1101.0267v1"

def literatureNames : List String :=
  [ "2Pois", "2as", "2as-dual", "A-infinity", "Akivis", "Alternative", "As", "As-2"
  , "As-compatible-2", "BV", "Brace", "C-infinity", "CTD", "CTD-dual", "Com", "ComMag"
  , "ComMag-dual", "ComTrias", "Dend", "Dend-infinity", "DiPreLie", "Dias", "Dipt"
  , "Dipt-dual", "DoubleLie", "Dup", "Dup-dual", "GenMag", "Gerst", "HyperCom"
  , "Interchange", "Jordan-triples", "L-dend", "L-infinity", "Leib", "Lie"
  , "Lie-Yamaguti", "Lie-admissible", "Lie-triple-system", "Mag", "MagFine", "Malcev"
  , "Moufang", "Multibrace", "NAP", "Nil2", "Novikov", "P-infinity", "Param1rel"
  , "Perm", "Pois", "PostLie", "PreLie", "PreLiePerm", "Quadri", "Quadri-dual"
  , "Sabinin", "Trias", "Tridend", "Xi-plus-minus", "Zinb"
  , "coloured-star-operads", "partially-associative-ternary", "self-dual-none"
  , "totally-associative-ternary" ]

def literatureEntries : List CatalogEntry :=
  literatureNames.map (fun n =>
    { id := "literature:" ++ n, name := n, kind := .literature
      , evidence := "LITERATURE_REFERENCE_NOT_EXECUTABLE"
      , source := literatureSourceArxivTypes : CatalogEntry })

/-! ## QM bindings (language anchors declared, not re-executed) -/

structure QmBinding where
  name : String
  codeWitness : String
  proofAnchor : String
  nodes : List String

def codeAnchorPrefix : String :=
  "external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4"

def fullCodeAnchor (b : QmBinding) : String :=
  codeAnchorPrefix ++ "::" ++ b.codeWitness

def dagClosurePrefix : String :=
  "lean4/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure."

def qmBindings : List QmBinding :=
  [ { name := "DS_QM_DYNAMICS_STRUCTURE_MAJORANA"
    , codeWitness := "verify_ds_qm_dynamics_structure_and_majorana_witness"
    , proofAnchor := dagClosurePrefix ++ "qm081_stochastic_l1_contraction"
    , nodes := [ "DS-QM021-IDEMPOTENT-CONDITIONING", "DS-QM030-UNGRADED-OVERCOUNT"
               , "DS-QM032-FINITE-FEYNMAN-SHADOW", "DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS"
               , "DS-QM061-BUILDABILITY-SET-S", "DS-QM064-074-083-ANNEX-REDIRECT-ROWS"
               , "DS-QM080-IMPORT-FREE-TRACE-NORM-CORE", "DS-QM081-CPTP-MONOTONE-NOT-SELECTING"
               , "DS-QM081-STOCHASTIC-L1-CONTRACTION", "DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL"
               , "DS-QM090-092-AUTHORITY-FIREWALL", "DS-QM093-QUANTUM-COCHAIN-D1D0-ZERO"
               , "DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS", "DS-QM212-MAJORANA-PROBLEM"
               , "FQ-IMPL-WDP-AMPLITUDE-BRIDGE", "FQ-IMPL-REALIFICATION-ADAPTER"
               , "FQ-IMPL-PAIRING-AUDIT" ] }
  , { name := "FQ_CORE_AND_K23_DUALITY"
    , codeWitness := "verify_fq_core_and_k23_duality_witness"
    , proofAnchor := dagClosurePrefix ++ "k23_uncentered_zero_duality_gap"
    , nodes := [ "FQ-PRIM-TO-QM-SELECTION-OPEN", "FQ-POWER-RULE-P2-SELECTION"
               , "FQ-CABELLO-FRAME-POLYTOPE-146", "FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY"
               , "FQ-TRACE-ZERO-DUALITY-K23", "GP-GAP-EXACT-DUALITY" ] }
  , { name := "IMPL_NF002_THYMUS_LGGR"
    , codeWitness := "verify_impl_nf002_thymus_and_lggr_witness"
    , proofAnchor := "lean4/LggrFiniteResults.lean::LggrFiniteResults.totalSatWeight3_le_two_mul_mass"
    , nodes := [ "IMPL-FSP-SWITCHING-NORMAL-FORM-NF002", "IMPL-THYMUS-SCREENING-SOUNDNESS"
               , "IMPL-LGGR-FINITE-RESULTS-LEAN" ] }
  , { name := "L1_SECTOR_WEIGHTS_AND_DENSITY_LIFT"
    , codeWitness := "verify_l1_sector_weights_and_density_lift_witness"
    , proofAnchor := dagClosurePrefix ++ "sector_weights_sum_to_phi1"
    , nodes := [ "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED", "L1-DENSITY-LIFT-SIGNED-SQRT-PUB009" ] }
  , { name := "L1_TO_L2_BRIDGES_AND_LADDER"
    , codeWitness := "verify_l1_to_l2_bridges_and_ladder_witness"
    , proofAnchor := dagClosurePrefix ++ "qm121_ladder_rungs_2_to_6_certificate"
    , nodes := [ "L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY", "L1-QM020-THM6-P1-SCOPE-FENCE"
               , "L1-QM020-THM7-REPRESENTATION-CAPACITY", "L1-QM003-C17-COMPOSABLE-FACTORIZATION"
               , "L1-QM121-LADDER-RUNGS-2-6" ] }
  , { name := "PG_GEN_REWRITING_AND_SAMENESS"
    , codeWitness := "verify_genesis_rewriting_and_sameness_witness"
    , proofAnchor := "atlas/papers/finite_obstruction_calculus/genesis_ongoing/lean4/Second/Rename.lean::Seed.Second.obstruction_persists_reach"
    , nodes := [ "PG-GEN-REWRITING-COMMUTATION", "PG-GEN-SAMENESS-REFINEMENTS" ] }
  , { name := "PG_GEN_SUPPLY_ERASURE"
    , codeWitness := "verify_genesis_supply_erasure_witness"
    , proofAnchor := "education/genesis_primitives/primitives/lean4/SupplyErasure.lean::GenesisPrimitives.SupplyErasure.replayE_filter_supply"
    , nodes := [ "PG-GEN-SUPPLY-ERASURE" ] }
  , { name := "PG_PREGEN_CONSTRUCTIVE_SUMMARY"
    , codeWitness := "verify_pregenesis_constructive_summary_witness"
    , proofAnchor := "external:sha256:dd07f28f989eee33fbccd3ee213fab1eda3d533df2f96b5089975ae046fb7fcc::PreMssnListed.listed_history_report_criterion"
    , nodes := [ "PG-PREGEN-CONSTRUCTIVE-SUMMARY" ] }
  , { name := "PG_SN_OFF_IMAGE_REFUSAL"
    , codeWitness := "verify_sn_off_image_refusal_witness"
    , proofAnchor := "education/symmetric_group_presentations/lean4/SnOffImage.lean::SnOffImage.nonDescent_iff_off_image"
    , nodes := [ "PG-SN-OFF-IMAGE-REFUSAL" ] }
  , { name := "PG_WDP_OBLIGATIONS_AND_GROWTH"
    , codeWitness := "verify_wdp_obligations_and_growth_witness"
    , proofAnchor := dagClosurePrefix ++ "traceObligation_append"
    , nodes := [ "PG-OBLIGATION-MONOID", "PG-WDP-GENESIS-BRIDGE-OBLIGATIONS"
               , "PG-WDP-GROWTH-NO-REPAIR", "PG-WDP-QUOTIENT-EXACT-SEQUENCE" ] }
  , { name := "TRANCHE10_CHSH_TSIRELSON_PR_BOX_TIER3_UNIQUENESS_EDGEWISE_L1_AND_IMPORTS"
    , codeWitness := "verify_tranche10_chsh_tsirelson_pr_box_tier3_uniqueness_edgewise_l1_and_import_boundaries_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm073_bell_chsh_pythagorean_tsirelson_vs_pr_box_and_local_bound"
    , nodes := [ "DS-QM073-BELL-THEOREM-OBSTRUCTED", "DS-QM073-FINITE-CHSH-AND-PR-BOX"
               , "DS-QM090-093-QM-UNIQUENESS-TIER3", "L1-GS000-EDGEWISE-L1"
               , "L1-QM020-THM2B-MINKOWSKI", "L1-IMP-SQRT-FIELD"
               , "L1-IMP-HAAR-INDEPENDENT-PHASES", "FQ-POSITIVE-WEIGHTS-ADMITTED"
               , "FQ-DECLARED-QUANTUM-INTERFACE", "GP-IMPORT-CONTINUUM-HILBERT"
               , "DS-QM033-064-074-083-QHELD-CONTINUUM", "DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT" ] }
  , { name := "TRANCHE11_ADMITTED_PRIMITIVES_DEFINITIONS_AND_IMPORTED_ASSUMPTIONS"
    , codeWitness := "verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness"
    , proofAnchor := dagClosurePrefix ++ "gp_and_l1_imported_field_circle_dilation_and_time_interpolation_boundaries"
    , nodes := [ "PG-ROOT-DIFF-STRUCTURE", "PG-INERT-DIAMOND", "PG-SIX-OPERATIONS"
               , "PG-PRIMDIFF-AXIOMS", "PG-MSS0-ONLY-DIAMOND", "PG-GEN-REGIME-EVENTS"
               , "L1-OBSERVER-AXIOMS-H1-H5", "L1-CHAIN-D1D0-AXIOM"
               , "L1-WDP-WINDOW-PHI1-GAMMA2", "L1-WDP-WITNESS-MASS"
               , "L1-WDP-REALIFICATION-J", "L1-IMP-COMPLEX-FIELD"
               , "GP-IMPORT-CIRCLE-U1", "GP-IMPORT-CPTP-CLASS"
               , "GP-IMPORT-CONTINUOUS-TIME", "DS-CPTP-COMPLETE-POSITIVITY-IMPORT"
               , "DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY", "FQ-IMPL-F64-GATING"
               , "DS-QM103-SHOW-THE-PACKET-PROTOCOL" ] }
  , { name := "TRANCHE12_PG_L1_FQ_GP_SECOND_WITNESS_CERTIFICATES"
    , codeWitness := "verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_power_p2_cabello_146_and_weyl_commutant_irreducibility"
    , nodes := [ "PG-COLLAPSE-BARRIER", "PG-WDP-PROTECTED-QUESTIONS"
               , "L1-QM002-O022A-PHI1-QUOTIENT", "L1-FRAMEWORK-KKT-CERT"
               , "L1-OPERATOR-LIFT-TRACE-EMBED-013", "L1-QM020-THM5-PHASE-AVERAGED-SHADOW"
               , "L1-QM020-THM7-REPRESENTATION-CAPACITY", "L1-QM121-LADDER-RUNGS-2-6"
               , "FQ-POWER-RULE-P2-SELECTION", "FQ-CABELLO-FRAME-POLYTOPE-146"
               , "FQ-WEYL-FINITE-SCHRODINGER-IRREDUCIBILITY", "FQ-IMPL-WDP-AMPLITUDE-BRIDGE"
               , "FQ-IMPL-REALIFICATION-ADAPTER", "FQ-IMPL-PAIRING-AUDIT"
               , "GP-FIN-GAUSS-MATRIX-ALGEBRA" ] }
  , { name := "TRANCHE13_DS_QM_FINAL_16_SECOND_WITNESS_CLOSURE"
    , codeWitness := "verify_tranche13_ds_qm_final_16_second_witness_closure_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm102_110_111_212_syndrome_hamming_lqg_wilson_and_majorana_braid"
    , nodes := [ "DS-QM030-GRADED-PATHSUM", "DS-QM030-UNGRADED-OVERCOUNT"
               , "DS-QM030-TRANSFER-OPERATOR-SHADOW", "DS-QM032-FINITE-FEYNMAN-SHADOW"
               , "DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS", "DS-QM041-HEISENBERG-PICTURE-FINITE"
               , "DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY", "DS-QM021-IDEMPOTENT-CONDITIONING"
               , "DS-QM081-STOCHASTIC-L1-CONTRACTION", "DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL"
               , "DS-QM090-092-AUTHORITY-FIREWALL", "DS-QM093-SURVIVAL-THEOREM"
               , "DS-QM093-QUANTUM-COCHAIN-D1D0-ZERO", "DS-QM102-SYNDROME-CAPACITY-BOUND"
               , "DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS", "DS-QM212-MAJORANA-PROBLEM" ] }
  , { name := "TRANCHE14_CROSS_STAGE_ROUTE_COMPOSITION_AND_SORKIN_HIERARCHY"
    , codeWitness := "verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_core_phase_sorkin_gleason_busch_tsirelson_dynamics_route_composition"
    , nodes := [ "PG-ADMISSION-FLOOR", "PG-HISTORY-REPORT-CRITERION", "PG-DEMAND-ACCOUNTING"
               , "PG-REFINE-SEPARATES", "PG-OLD-IMAGE-INJECTIVE", "PG-SN-CARRIER"
               , "PG-FREE-MONOID-NONISO", "PG-CHAIN-RETRACTION"
               , "PG-WDP-DIAGNOSTIC-NOT-ROUTING", "L1-QM020-THM1-DIRECT-NORMALIZATION"
               , "L1-QM020-THM2A-L1-ADDITIVITY-DEFECT", "L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE"
               , "L1-QM122-CIRCLE-SELECTOR-BOUNDARY", "L1-QM122-BORN-PAIRING-NONUNIQUE"
               , "GP-DROP-ONE-CENSUS", "FQ-FIVE-IMPORT-PROXY-SEPARATION"
               , "FQ-PRIMDIFF-QUOTIENT-KERNEL", "FQ-PHASE-FIBER-QUOTIENT"
               , "FQ-BORN-NORMALIZATION-REDUNDANCY", "FQ-SORKIN-READOUT-CLASS-QM208"
               , "FQ-BUSCH-EFFECT-FRAME", "FQ-TSIRELSON-SOS-Q-SQRT2"
               , "FQ-DISCRETE-DYNAMICS-DICHOTOMY", "FQ-DISCRETE-TIME-STONE-AMBIGUITY"
               , "FQ-EVERETT-RATIONAL-SECTOR-BOUNDARY" ] }
  , { name := "TRANCHE15_GAP_NONDERIVATION_COUNTERMODELS_AND_CONDITIONAL_ROUTE_BRIDGES"
    , codeWitness := "verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness"
    , proofAnchor := dagClosurePrefix ++ "l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels"
    , nodes := [ "L1-IMP-U1-PHASES", "L1-IMP-HILBERT-INNER-PRODUCT"
               , "L1-IMP-ORTHOGONAL-ADDITIVITY", "L1-IMP-LINEAR-ISOMETRIC-DYNAMICS"
               , "GP-IMPORT-COMPLEX-FIELD", "GP-IMPORT-GLEASON", "GP-IMPORT-TENSOR-PRODUCT"
               , "DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT"
               , "DS-CONTINUOUS-TIME-EXP-GENERATOR", "DS-QM061-BUILDABILITY-SET-S"
               , "DS-QM062-U1-RESIDUES-IMPORT", "PG-WDP-DEGREE1-WINDOW"
               , "FQ-CPTP-CLASS-DEFINITION", "FQ-CARRIER-CONTRACT-V2"
               , "FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION", "FQ-CABELLO-NO-INTEGER-FRAME"
               , "FQ-TENSOR-LU-RIVAL-EXCLUSION", "FQ-CONTEXTUALITY-CECH-F2"
               , "FQ-COMMUTATOR-TRACE-OBSTRUCTION", "DS-QM080-IMPORT-FREE-TRACE-NORM-CORE"
               , "DS-QM081-CPTP-MONOTONE-NOT-SELECTING" ] }
  , { name := "TRANCHE16_MASTER_177_NODE_172_ROUTE_DAG_COMPLETENESS_AND_OPERAD_AUDIT"
    , codeWitness := "verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness"
    , proofAnchor := dagClosurePrefix ++ "master_operad_25_family_composition_and_end_to_end_chain_closure"
    , nodes := [ "PG-ROOT-DIFF-STRUCTURE", "PG-GEN-REGIME-EVENTS", "PG-SN-CARRIER"
               , "PG-WDP-QUOTIENT-EXACT-SEQUENCE", "L1-GS000-EDGEWISE-L1"
               , "L1-QM121-LADDER-RUNGS-2-6", "FQ-CARRIER-CONTRACT-V2"
               , "DS-QM030-GRADED-PATHSUM", "DS-QM090-092-AUTHORITY-FIREWALL"
               , "IMPL-LGGR-FINITE-RESULTS-LEAN" ] }
  , { name := "TRANCHE17_L1_EMERGENCE_GS000_GS001_REPLICA_AND_C10_BRANCH_CLOSURE"
    , codeWitness := "verify_tranche17_l1_emergence_gs000_gs001_replica_and_c10_branch_closure_witness"
    , proofAnchor := dagClosurePrefix ++ "gs001_maximal_symmetry_direction_independence_and_gauge_proportionality"
    , nodes := [ "L1-OBSERVER-AXIOMS-H1-H5", "L1-GS000-EDGEWISE-L1", "L1-GS001-GAUGE-L1"
               , "L1-WDP-CH08-C01-REPLICA-L1", "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED"
               , "L1-QM020-C10-BRANCH-LOCALIZATION" ] }
  , { name := "TRANCHE18_DS_QM063_072_073_090_HOLONOMY_BIT_SHADOW_CHSH_AND_O022_CLOSURE"
    , codeWitness := "verify_tranche18_ds_qm063_072_073_090_holonomy_bit_shadow_chsh_and_o022_closure_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm063_tree_gauge_triviality_vertex_repair_and_l1_non_factorization"
    , nodes := [ "DS-QM061-L1-CANNOT-COMPUTE-INTERFERENCE", "DS-QM063-HOLONOMY-COHERENT-INTENSITY"
               , "DS-QM070-PRODUCT-NONFACTORIZATION", "DS-QM072-QUBIT-SUPERPOSITION-OBSTRUCTED"
               , "DS-QM073-FINITE-CHSH-AND-PR-BOX", "DS-QM073-BELL-THEOREM-OBSTRUCTED"
               , "DS-QM090-093-O022-REGISTRY-RELATIVE-MINIMALITY", "DS-QM090-093-QM-UNIQUENESS-TIER3" ] }
  , { name := "TRANCHE19_DS_QM062_094_101_206_U1_SELECTOR_EVERETT_THRESHOLD_AND_BOUNDARY_SYNTHESIS"
    , codeWitness := "verify_tranche19_ds_qm062_094_101_206_u1_selector_everett_threshold_and_boundary_synthesis_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm062_and_l1_u1_selector_frob_exclusions_and_gaussian_ring_injectivity"
    , nodes := [ "L1-U1-SELECTOR-OTHER-SEGMENT", "DS-QM062-U1-SELECTOR-LAYERS"
               , "DS-QM094-EVERETT-RELATIVE-STATE-CONTACT"
               , "DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE"
               , "DS-QM206-BOUNDARY-SYNTHESIS" ] }
  , { name := "TRANCHE20_DS_QM032_033_073_090_207_FEYNMAN_SCHRODINGER_EXCHANGE_AND_FIVE_IMPORT_CASCADE"
    , codeWitness := "verify_tranche20_ds_qm032_033_073_090_207_feynman_schrodinger_exchange_and_five_import_cascade_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm033_hermitian_graph_schrodinger_mass_conservation_and_lggr_holonomy"
    , nodes := [ "DS-QM032-CONTINUUM-LIMIT-CONDITIONAL", "DS-QM033-SCHRODINGER-DISCRETE-COCHAIN"
               , "DS-QM073-BELL-THEOREM-OBSTRUCTED", "DS-QM090-093-QM-UNIQUENESS-TIER3"
               , "DS-QM207-211-FIVE-IMPORT-CASCADE" ] }
  , { name := "TRANCHE21_PG_WDP_BRIDGE_SECTOR_WEIGHTS_QM122_FINISH_EMBEDDING_AND_BAKER"
    , codeWitness := "verify_tranche21_pg_wdp_bridge_sector_weights_qm122_finish_embedding_and_baker_witness"
    , proofAnchor := dagClosurePrefix ++ "pg_wdp_genesis_bridge_o01_o05_observer_completion_and_diamond_curl"
    , nodes := [ "PG-WDP-GENESIS-BRIDGE-OBLIGATIONS", "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED"
               , "L1-QM122-LEFTOVER-MNC-NOT-RECOVERED", "FQ-GAP-REAL-EMBEDDING-CHOICE"
               , "FQ-ENTROPY-DICHOTOMY-BAKER" ] }
  , { name := "TRANCHE2_ROW_SPARSITY_BELL_TORSION_STRUCTURE"
    , codeWitness := "verify_tranche2_row_sparsity_bell_torsion_and_structure_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_phase_blind_descent_general_n_row_sparsity"
    , nodes := [ "FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED", "L1-QM020-THM3-ROW-SPARSITY"
               , "FQ-BELL-CLASSICAL-JOINT-EXTENSION", "FQ-BELL-RATIONAL-VIOLATION-14-5"
               , "FQ-U1-TRANSPORT-N-TORSION", "FQ-GAP-U1-CIRCLE"
               , "DS-QM060-SUPERPOSITION-QUOTIENT-FIBER", "DS-QM061-L1-CANNOT-COMPUTE-INTERFERENCE"
               , "DS-QM070-PRODUCT-NONFACTORIZATION", "DS-QM071-ENTANGLEMENT-WITNESS-SOUNDNESS"
               , "DS-QM120-MERMIN-PERES-F2-OBSTRUCTION", "FQ-QM207-231-FINITE-MAP-CONTROLS"
               , "DS-QM072-QUBIT-SUPERPOSITION-OBSTRUCTED", "DS-QM073-BELL-THEOREM-OBSTRUCTED"
               , "DS-QM090-093-QM-UNIQUENESS-TIER3", "FQ-GAP-CONTINUUM-HILBERT-LIFT"
               , "FQ-GAP-BORN-UNIQUENESS-GLEASON", "FQ-GAP-TENSOR-UNIQUENESS"
               , "L1-QM122-LEFTOVER-MNC-NOT-RECOVERED" ] }
  , { name := "TRANCHE3_EMERGENCE_DYNAMICS_HEISENBERG_QEC"
    , codeWitness := "verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality"
    , nodes := [ "L1-GS001-GAUGE-L1", "L1-WDP-CH08-C01-REPLICA-L1"
               , "L1-QM002-O022A-PHI1-QUOTIENT", "L1-QM020-THM5-PHASE-AVERAGED-SHADOW"
               , "L1-QM020-C10-BRANCH-LOCALIZATION", "FQ-GAP-STONE-CONTINUOUS-TIME"
               , "FQ-GAP-REAL-EMBEDDING-CHOICE", "DS-QM030-GRADED-PATHSUM"
               , "DS-QM030-TRANSFER-OPERATOR-SHADOW", "DS-QM032-CONTINUUM-LIMIT-CONDITIONAL"
               , "DS-QM033-SCHRODINGER-DISCRETE-COCHAIN", "DS-QM041-HEISENBERG-PICTURE-FINITE"
               , "DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY"
               , "DS-QM080-081-TRACE-NORM-CONDITIONAL-SELECTION"
               , "DS-QM090-093-O022-REGISTRY-RELATIVE-MINIMALITY", "DS-QM093-SURVIVAL-THEOREM"
               , "DS-QM094-EVERETT-RELATIVE-STATE-CONTACT"
               , "DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE"
               , "DS-QM102-SYNDROME-CAPACITY-BOUND", "DS-QM206-BOUNDARY-SYNTHESIS"
               , "DS-QM207-211-FIVE-IMPORT-CASCADE" ] }
  , { name := "TRANCHE4_EDGEWISE_L1_U1_HOLONOMY_CHSH_CAYLEY"
    , codeWitness := "verify_tranche4_edgewise_l1_u1_holonomy_chsh_and_cayley_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm063_holonomy_coherent_intensity_and_gauge_invariance"
    , nodes := [ "L1-GS000-EDGEWISE-L1", "L1-U1-SELECTOR-OTHER-SEGMENT"
               , "DS-QM062-U1-SELECTOR-LAYERS", "DS-QM063-HOLONOMY-COHERENT-INTENSITY"
               , "DS-QM073-FINITE-CHSH-AND-PR-BOX", "DS-QM074-NO-SIGNALING-MARGINAL"
               , "FQ-ENTROPY-DICHOTOMY-BAKER", "DS-QM034-035-050-051-095-RESERVED-STUBS" ] }
  , { name := "TRANCHE5_FULL_DAG_177_NODE_COVERAGE"
    , codeWitness := "verify_tranche5_full_dag_177_node_coverage_witness"
    , proofAnchor := dagClosurePrefix ++ "l1_minkowski_sqrt_decoherence_and_scoped_custody_witness"
    , nodes := [ "PG-SIX-OPERATIONS", "PG-PRIMDIFF-AXIOMS", "L1-WDP-WITNESS-MASS"
               , "L1-CHAIN-D1D0-AXIOM", "L1-QM020-THM2B-MINKOWSKI", "L1-IMP-SQRT-FIELD"
               , "L1-IMP-HAAR-INDEPENDENT-PHASES", "FQ-POSITIVE-WEIGHTS-ADMITTED"
               , "FQ-DECLARED-QUANTUM-INTERFACE", "FQ-IMPL-F64-GATING"
               , "GP-IMPORT-CONTINUUM-HILBERT", "DS-QM033-064-074-083-QHELD-CONTINUUM"
               , "DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT", "FQ-GAP-CUSTODY-AND-RECEIPTS"
               , "FQ-GAP-CORPUS-REWRITE", "FQ-GAP-C500-ORIGINAL-TARGETS" ] }
  , { name := "TRANCHE6_CONDITIONAL_AND_OPEN_BOUNDARY_CERTIFICATES"
    , codeWitness := "verify_tranche6_conditional_and_open_boundary_certificates_witness"
    , proofAnchor := dagClosurePrefix ++ "ds_qm206_207_211_non_full_non_faithful_descent_and_five_import_independence"
    , nodes := [ "DS-QM033-SCHRODINGER-DISCRETE-COCHAIN"
               , "DS-QM090-093-O022-REGISTRY-RELATIVE-MINIMALITY"
               , "DS-QM094-EVERETT-RELATIVE-STATE-CONTACT"
               , "DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE"
               , "DS-QM206-BOUNDARY-SYNTHESIS", "DS-QM207-211-FIVE-IMPORT-CASCADE"
               , "FQ-GAP-CUSTODY-AND-RECEIPTS", "FQ-GAP-CORPUS-REWRITE"
               , "FQ-GAP-C500-ORIGINAL-TARGETS" ] }
  , { name := "TRANCHE7_WDP_BRIDGE_O03_O05_SECTOR_ORBIT_AND_GLEASON_RIVAL"
    , codeWitness := "verify_tranche7_wdp_bridge_o03_o05_sector_orbit_and_gleason_rival_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_gleason_d3_orthogonal_frame_additivity_eliminates_quartic_rival"
    , nodes := [ "PG-WDP-GENESIS-BRIDGE-OBLIGATIONS", "L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED"
               , "L1-GS001-GAUGE-L1", "L1-WDP-CH08-C01-REPLICA-L1"
               , "FQ-GAP-BORN-UNIQUENESS-GLEASON" ] }
  , { name := "TRANCHE8_TENSOR_STONE_CONTINUUM_EMBEDDING_AND_LEFTOVER_MNC"
    , codeWitness := "verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance"
    , nodes := [ "FQ-GAP-TENSOR-UNIQUENESS", "FQ-GAP-STONE-CONTINUOUS-TIME"
               , "FQ-GAP-CONTINUUM-HILBERT-LIFT", "FQ-GAP-REAL-EMBEDDING-CHOICE"
               , "FQ-ENTROPY-DICHOTOMY-BAKER", "L1-QM122-LEFTOVER-MNC-NOT-RECOVERED" ] }
  , { name := "TRANCHE9_BLOCH_GAP_CAYLEY_U1_HADAMARD_COHERENCE_AND_DESTRUCTIVE_INTERFERENCE"
    , codeWitness := "verify_tranche9_bloch_gap_cayley_u1_hadamard_coherence_and_destructive_interference_witness"
    , proofAnchor := dagClosurePrefix ++ "fq_u1_selector_split_real_zero_divisors_and_cayley_unit_circle"
    , nodes := [ "FQ-PRIM-TO-QM-SELECTION-OPEN", "FQ-GAP-U1-CIRCLE"
               , "L1-U1-SELECTOR-OTHER-SEGMENT", "DS-QM062-U1-SELECTOR-LAYERS"
               , "L1-QM020-C10-BRANCH-LOCALIZATION", "DS-QM072-QUBIT-SUPERPOSITION-OBSTRUCTED"
               , "DS-QM063-HOLONOMY-COHERENT-INTENSITY", "DS-QM032-CONTINUUM-LIMIT-CONDITIONAL"
               , "DS-QM034-035-050-051-095-RESERVED-STUBS" ] } ]

def qmBindingCatalogEntries : List CatalogEntry :=
  qmBindings.map (fun b =>
    { id := "qm_binding:" ++ b.name, name := b.name, kind := .qmBinding
      , evidence := "LANGUAGE_ANCHORS_DECLARED_NOT_REEXECUTED"
      , source := "omega_engine_pfp/fixtures/finite_qm_workflow/source_snapshot/b72fad2cb34e183ef0c58aba4f252424cd3c18c9/dag/derivation_dag_operads.binding.yaml"
      , arity := 2, inputs := ["Code", "Proof"], output := "Audit"
      , binding := fullCodeAnchor b : CatalogEntry })

/-! ## QM prompt families (arithmetic shadow declarations, not domain proofs) -/

structure QmPromptFamily where
  name : String
  node : String
  stage : QmStage
  source : String

def remainingSpecsSource : String :=
  "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/remaining_142_specs.py"

def minerSource : String :=
  "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/operad_mining/miner.py"

def qmPromptFamilySamples : List QmPromptFamily :=
  [ { name := "OP-AUTHORIZATION-TFQ-0327", node := "TFQ-0327", stage := .authorization
    , source := remainingSpecsSource }
  , { name := "OP-ENGINE_CUSTODY-TFQ-0200", node := "TFQ-0200", stage := .engineCustody
    , source := remainingSpecsSource }
  , { name := "OP-FINITE_QM_CORE-FQ-CABELLO-FRAME-POLYTOPE-146"
    , node := "FQ-CABELLO-FRAME-POLYTOPE-146", stage := .finiteQmCore
    , source := remainingSpecsSource }
  , { name := "OP-FINITE_QM_DYNAMICS-DS-QM030-GRADED-PATHSUM"
    , node := "DS-QM030-GRADED-PATHSUM", stage := .finiteQmDynamics
    , source := remainingSpecsSource }
  , { name := "OP-FINITE_QM_STRUCTURE-DS-QM073-BELL-THEOREM-OBSTRUCTED"
    , node := "DS-QM073-BELL-THEOREM-OBSTRUCTED", stage := .finiteQmStructure
    , source := remainingSpecsSource }
  , { name := "OP-GENESIS-PG-GEN-SUPPLY-ERASURE", node := "PG-GEN-SUPPLY-ERASURE"
    , stage := .genesis, source := remainingSpecsSource }
  , { name := "OP-L1_EMERGENCE-L1-GS000-EDGEWISE-L1", node := "L1-GS000-EDGEWISE-L1"
    , stage := .l1Emergence, source := remainingSpecsSource }
  , { name := "OP-L1_TO_L2-L1-QM121-LADDER-RUNGS-2-6", node := "L1-QM121-LADDER-RUNGS-2-6"
    , stage := .l1ToL2, source := remainingSpecsSource }
  , { name := "OP-MAJORANA-MAJ-TRICHOTOMY-EXHAUSTIVE", node := "MAJ-TRICHOTOMY-EXHAUSTIVE"
    , stage := .majorana, source := remainingSpecsSource }
  , { name := "OP-MUTUALLY_UNBIASED_BASES-MUB6-MAX-MUB-SIX-EQUALS-THREE"
    , node := "MUB6-MAX-MUB-SIX-EQUALS-THREE", stage := .mutuallyUnbiasedBases
    , source := remainingSpecsSource }
  , { name := "OP-PREGENESIS-PG-PRIMDIFF-AXIOMS", node := "PG-PRIMDIFF-AXIOMS"
    , stage := .pregenesis, source := remainingSpecsSource }
  , { name := "OP-WDP-PG-WDP-QUOTIENT-EXACT-SEQUENCE"
    , node := "PG-WDP-QUOTIENT-EXACT-SEQUENCE", stage := .wdp
    , source := remainingSpecsSource }
  , { name := "OP-FQ-C500-SCOPE-REDUCTION", node := "FQ-GAP-C500-ORIGINAL-TARGETS"
    , stage := .finiteQmCore, source := minerSource }
  , { name := "OP-GP-CONTINUUM-HILBERT-COMPLETION", node := "GP-IMPORT-CONTINUUM-HILBERT"
    , stage := .l1ToL2, source := minerSource }
  , { name := "OP-DS-BORN-LP-RIVAL-BOUNDARY", node := "DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY"
    , stage := .finiteQmStructure, source := minerSource } ]

def qmPromptFamilySampleEntries : List CatalogEntry :=
  qmPromptFamilySamples.map (fun p =>
    { id := "qm_prompt_family:" ++ p.name, name := p.name, kind := .qmPromptFamily
      , evidence := "ARITHMETIC_SHADOW_DECLARATION_NOT_DOMAIN_PROOF"
      , source := p.source : CatalogEntry })

/-! ## Skill operations (registry declaration; representative sample recorded) -/

def skillOperationSampleNames : List String :=
  [ "adversarial-receipt-audit", "auto-anti-pattern-lint", "auto-code-anti-pattern-hunter"
  , "auto-learn", "auto-obstruction-hunter", "auto-review-agents", "auto-review-skills"
  , "declared-vs-actual-gate", "glossa-claim-hygiene-linter", "governance-clean-arch"
  , "governance-exact-solvers", "governance-pipeline-attestation", "governance-wdp"
  , "lean4-axiom-audit", "meta-goo-proof-to-audit-verifier", "meta-operad-verifier"
  , "omega-prompt", "operad-quotient-verifier", "panep-math-and-physics-prof"
  , "session", "github", "ooutwire", "silent-failure-hunter"
  , "techne-code-lean4-anti-patterns", "techne-silent-failure-hunter"
  , "thanatos-nemesis", "woland", "woland-claim-audit" ]

def skillSampleEntries : List CatalogEntry :=
  skillOperationSampleNames.map (fun n =>
    { id := "skill_operation:" ++ n, name := n, kind := .skillOperation
      , evidence := "REGISTRY_DECLARATION"
      , source := "omega_engine_operads/skill_operad/json/operad_signature.json" : CatalogEntry })

def capabilityCatalogSource : String :=
  "omega_engine_operads/skill_operad/json/capability_catalog.v1.json"

/-! ## Assembled catalog -/

def catalogEntries : List CatalogEntry :=
  hostGuardEntries ++ hostOperationEntries ++ identityEntries ++ nativeTypeEntries
    ++ literatureEntries ++ qmBindingCatalogEntries ++ qmPromptFamilySampleEntries
    ++ runtimeEntries ++ skillSampleEntries ++ templateEntries

def nonLiteratureEntries : List CatalogEntry :=
  catalogEntries.filter (fun e => e.kind != EntryKind.literature)

/-! ## Coverage counts -/

def countHostGuard : Nat := 8
def countHostOperation : Nat := 15
def countIdentity : Nat := 10
def countLiterature : Nat := 65
def countNativeType : Nat := 12
def countQmBinding : Nat := 30
def countQmPromptFamily : Nat := 938
def countRuntimeOperation : Nat := 1
def countSkillOperation : Nat := 237
def countTemplateFamily : Nat := 2

def totalEntryCount : Nat :=
  countHostGuard + countHostOperation + countIdentity + countLiterature
    + countNativeType + countQmBinding + countQmPromptFamily + countRuntimeOperation
    + countSkillOperation + countTemplateFamily

def qmNodes : Nat := 938
def qmRoutes : Nat := 946

def coverageClaim : String :=
  "Complete projection of the enumerated input collections, not a global operad census"

def coverageAllPossibleOperads : Bool := false

def coverageScope : String :=
  "Listed registries, companion DAG/bindings, prompt manifests/templates/top-level monographs, selected native operad-related type declarations and bounded literature references"

theorem host_guard_list_count : hostGuardEntries.length = countHostGuard := by decide

theorem host_operation_list_count : hostOperationEntries.length = countHostOperation := by decide

theorem identity_list_count : identityEntries.length = countIdentity := by decide

theorem native_type_list_count : nativeTypeEntries.length = countNativeType := by decide

theorem literature_list_count : literatureEntries.length = countLiterature := by decide

theorem qm_binding_list_count : qmBindings.length = countQmBinding := by decide

theorem runtime_list_count : runtimeEntries.length = countRuntimeOperation := by decide

theorem template_list_count : templateEntries.length = countTemplateFamily := by decide

theorem catalog_counts_total : totalEntryCount = 1318 := by decide

theorem qm_nodes_declared : countQmPromptFamily = qmNodes := by decide

theorem qm_routes_exceed_nodes_by_eight : qmRoutes = qmNodes + 8 := by decide

theorem coverage_is_not_a_global_census : coverageAllPossibleOperads = false := rfl

/-! ## Claim hygiene -/

structure ClaimHygiene where
  supports : String
  doesNotSupport : String
  narrowestDefensibleClaim : String
  nextTest : String

def claimHygiene : ClaimHygiene :=
  { supports := "Traceable discovery inventory over named source collections."
  , doesNotSupport :=
      "Invocation licensing, theorem truth, prompt optimality or executed campaign results."
  , narrowestDefensibleClaim :=
      "These names and declarations occur in these pinned sources."
  , nextTest :=
      "Validate each selected signature against its semantic checker before use." }

/-- The narrowest defensible claim: every non-literature entry's source path
    is one of the pinned source collections. -/
def NamesOccurInPinnedSources : Prop :=
  ∀ e ∈ nonLiteratureEntries, ∃ s, s ∈ pinnedSources ∧ s.path = e.source

def names_occur_in_pinned_sources_claim : Prop :=
  NamesOccurInPinnedSources
/-- Literature entries are references, never executable registry operations. -/
def LiteratureIsReferenceOnly : Prop :=
  ∀ e ∈ catalogEntries, e.kind = EntryKind.literature →
    e.evidence = "LITERATURE_REFERENCE_NOT_EXECUTABLE"

def literature_is_reference_only_claim : Prop :=
  LiteratureIsReferenceOnly
/-- Identity operations are unary endomaps on their carrier type. -/
def IdentitiesAreUnaryEndomaps : Prop :=
  ∀ e ∈ identityEntries, e.arity = 1 ∧ e.inputs = [e.output]

def identities_are_unary_endomaps_claim : Prop :=
  IdentitiesAreUnaryEndomaps
/-- QM prompt families are declared arithmetic shadows, not domain proofs. -/
def PromptFamiliesAreShadowDeclarations : Prop :=
  ∀ e ∈ qmPromptFamilySampleEntries, e.evidence = "ARITHMETIC_SHADOW_DECLARATION_NOT_DOMAIN_PROOF"

def prompt_families_are_shadow_declarations_claim : Prop :=
  PromptFamiliesAreShadowDeclarations
/-- The recorded samples are a strict subset of the 938-entry prompt family registry. -/
def SamplesAreStrictSubsetOfRegistry : Prop :=
  qmPromptFamilySamples.length < countQmPromptFamily

theorem samples_are_strict_subset_of_registry : SamplesAreStrictSubsetOfRegistry := by
  unfold SamplesAreStrictSubsetOfRegistry
  decide +kernel

/-- QM bindings declare language anchors but do not re-execute them. -/
def BindingsAreDeclaredNotReexecuted : Prop :=
  ∀ e ∈ qmBindingCatalogEntries, e.evidence = "LANGUAGE_ANCHORS_DECLARED_NOT_REEXECUTED"

def bindings_are_declared_not_reexecuted_claim : Prop :=
  BindingsAreDeclaredNotReexecuted
/-- The catalog claims only traceable discovery over the pinned sources;
    it supports neither invocation licensing nor theorem truth. -/
theorem narrowest_claim_does_not_support_licensing_or_truth :
    claimHygiene.narrowestDefensibleClaim =
      "These names and declarations occur in these pinned sources." ∧
    authorityEffect = AuthorityEffect.none := by
  constructor
  · rfl
  · rfl

end Omega.PFP.FiniteQMOperadCatalog

/-! ## fugu_fixtures_fix_bqnf_average_maintenance.lean (New folder (3)) -/

namespace BQNF

abbrev Value := Rat
abbrev Count := Nat

structure ExtendedState where
  sum : Value
  count : Count
  deriving Repr, DecidableEq

namespace ExtendedState

def mean (s : ExtendedState) : Value :=
  s.sum / (s.count : Value)

def insertValue (s : ExtendedState) (v : Value) : ExtendedState :=
  { sum := s.sum + v, count := s.count + 1 }

def updateValue (s : ExtendedState) (old new : Value) : ExtendedState :=
  { sum := s.sum - old + new, count := s.count }

def deleteValue (s : ExtendedState) (v : Value) : ExtendedState :=
  { sum := s.sum - v, count := s.count - 1 }

end ExtendedState

structure ScalarReport where
  mean : Value
  deriving Repr, DecidableEq

def ExtendedState.scalarReport (s : ExtendedState) : ScalarReport :=
  { mean := s.mean }

def historyA : ExtendedState := { sum := 6, count := 2 }
def historyB : ExtendedState := { sum := 9, count := 3 }

theorem historyA_mean : historyA.mean = 3 := by
  decide +kernel

theorem historyB_mean : historyB.mean = 3 := by
  decide +kernel

theorem histories_same_scalar_report :
    historyA.scalarReport = historyB.scalarReport := by
  simp [ExtendedState.scalarReport, historyA_mean, historyB_mean]

theorem insert_9_historyA_mean :
    (historyA.insertValue 9).mean = 5 := by
  decide +kernel

theorem insert_9_historyB_mean :
    (historyB.insertValue 9).mean = 9 / 2 := by
  decide +kernel

theorem unextended_scalar_mean_insufficient :
    ∃ s₁ s₂ : ExtendedState,
      s₁.mean = s₂.mean ∧
      (s₁.insertValue 9).mean ≠ (s₂.insertValue 9).mean := by
  refine ⟨historyA, historyB, ?_, ?_⟩
  · rw [historyA_mean, historyB_mean]
  · rw [insert_9_historyA_mean, insert_9_historyB_mean]
    decide +kernel

theorem extended_insert_historyA_exact_repair :
    (historyA.insertValue 9).sum = 15 ∧
    (historyA.insertValue 9).count = 3 ∧
    (historyA.insertValue 9).mean = 5 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

theorem extended_insert_historyB_exact_repair :
    (historyB.insertValue 9).sum = 18 ∧
    (historyB.insertValue 9).count = 4 ∧
    (historyB.insertValue 9).mean = 9 / 2 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

def updateExample : ExtendedState := { sum := 15, count := 3 }

theorem extended_cdc_update_exact_repair :
    (updateExample.updateValue 1 4).sum = 18 ∧
    (updateExample.updateValue 1 4).count = 3 ∧
    (updateExample.updateValue 1 4).mean = 6 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

def deleteExample : ExtendedState := { sum := 18, count := 3 }

theorem extended_cdc_delete_exact_repair :
    (deleteExample.deleteValue 9).sum = 9 ∧
    (deleteExample.deleteValue 9).count = 2 ∧
    (deleteExample.deleteValue 9).mean = 9 / 2 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

inductive Decision
| repair
| preserve
| invalidate
| unsupported
deriving Repr, DecidableEq

inductive ObstructionClass
| zero
| missingEvidence
| nonZeroLimitOfSubstrate
deriving Repr, DecidableEq

inductive CDCOp
| insert
| update
| delete
deriving Repr, DecidableEq

structure Row where
  dataset_id : String
  value : Option Value := none
  updated_at : Option String := none
  deriving Repr, DecidableEq

structure CDCEvent where
  op : CDCOp
  relation : String
  old : Option Row
  new : Option Row
  deriving Repr, DecidableEq

structure Boundary where
  relations : List String
  attributes : List String
  predicates : List String
  groups : List String
  aggregates : List String
  retained_structure : List String
  deriving Repr, DecidableEq

def datasetAvgBoundaryUnextended : Boundary :=
  { relations := ["Dataset"]
    attributes := ["dataset_id", "value"]
    predicates := []
    groups := ["dataset_id"]
    aggregates := ["AVG(value)"]
    retained_structure := ["AVG(value)"] }

def datasetAvgBoundaryExtended : Boundary :=
  { relations := ["Dataset"]
    attributes := ["dataset_id", "value"]
    predicates := []
    groups := ["dataset_id"]
    aggregates := ["AVG(value)"]
    retained_structure := ["SUM(value)", "COUNT(value)"] }

structure CanonicalStateExtensionContract where
  required_carrier_tuple : List String
  quotient_descent_preserved : Bool
  fail_closed_unextended_scalar : Bool
  unextended_terminal_route : Decision
  deriving Repr, DecidableEq

def canonicalContract : CanonicalStateExtensionContract :=
  { required_carrier_tuple := ["SUM(value)", "COUNT(value)"]
    quotient_descent_preserved := true
    fail_closed_unextended_scalar := true
    unextended_terminal_route := Decision.unsupported }

theorem canonical_contract_carrier :
    canonicalContract.required_carrier_tuple = ["SUM(value)", "COUNT(value)"] := rfl

theorem canonical_contract_quotient_descent :
    canonicalContract.quotient_descent_preserved = true := rfl

theorem canonical_contract_fail_closed :
    canonicalContract.fail_closed_unextended_scalar = true := rfl

theorem canonical_contract_unextended_route :
    canonicalContract.unextended_terminal_route = Decision.unsupported := rfl

structure RepairInfo where
  group_key : String
  delta_sum : Value
  delta_count : Int
  new_sum : Value
  new_count : Count
  new_mean : Value
  deriving Repr, DecidableEq

structure FixtureExpected where
  decision : Decision
  terminal_route : Decision
  obstruction_class : ObstructionClass
  certified : Bool
  evidence_sufficient : Bool
  repair : Option RepairInfo
  deriving Repr, DecidableEq

inductive InitialState
| scalar (mean : Value)
| extended (sum : Value) (count : Count) (mean : Value)
deriving Repr, DecidableEq

structure Fixture where
  fixture_id : String
  description : String
  view : String
  boundary : Boundary
  initial_state : InitialState
  event : CDCEvent
  expected : FixtureExpected
  deriving Repr, DecidableEq

def fix_bqnf_avg_01_unextended_history_a_insufficiency : Fixture :=
  { fixture_id := "fix_bqnf_avg_01_unextended_history_a_insufficiency"
    description := "Unextended regime: History A {1, 5} with scalar mean 3 receives INSERT 9. Exposes report insufficiency."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryUnextended
    initial_state := InitialState.scalar 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_a", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.unsupported
        terminal_route := Decision.unsupported
        obstruction_class := ObstructionClass.nonZeroLimitOfSubstrate
        certified := false
        evidence_sufficient := true
        repair := none } }

def fix_bqnf_avg_02_unextended_history_b_insufficiency : Fixture :=
  { fixture_id := "fix_bqnf_avg_02_unextended_history_b_insufficiency"
    description := "Unextended regime: History B {2, 3, 4} with scalar mean 3 receives INSERT 9. Exposes report insufficiency."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryUnextended
    initial_state := InitialState.scalar 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_b", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.unsupported
        terminal_route := Decision.unsupported
        obstruction_class := ObstructionClass.nonZeroLimitOfSubstrate
        certified := false
        evidence_sufficient := true
        repair := none } }

def fix_bqnf_avg_03_extended_history_a_exact_repair : Fixture :=
  { fixture_id := "fix_bqnf_avg_03_extended_history_a_exact_repair"
    description := "Extended regime B': History A {1, 5} with (SUM=6, COUNT=2) receives INSERT 9. Exact coboundary repair to mean 5.0."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 6 2 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_a", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_a"
                          delta_sum := 9
                          delta_count := 1
                          new_sum := 15
                          new_count := 3
                          new_mean := 5 } : RepairInfo) } }

def fix_bqnf_avg_04_extended_history_b_exact_repair : Fixture :=
  { fixture_id := "fix_bqnf_avg_04_extended_history_b_exact_repair"
    description := "Extended regime B': History B {2, 3, 4} with (SUM=9, COUNT=3) receives INSERT 9. Exact coboundary repair to mean 4.5."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 9 3 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_b", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_b"
                          delta_sum := 9
                          delta_count := 1
                          new_sum := 18
                          new_count := 4
                          new_mean := 9 / 2 } : RepairInfo) } }

def fix_bqnf_avg_05_extended_cdc_update : Fixture :=
  { fixture_id := "fix_bqnf_avg_05_extended_cdc_update"
    description := "Extended regime B': Update value 1 to 4 on dataset {1, 5, 9}. Exact coboundary repair delta_sum=3, delta_count=0."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 15 3 5
    event :=
      { op := CDCOp.update
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a", value := some 1, updated_at := none } : Row)
        new := some ({ dataset_id := "hist_a", value := some 4, updated_at := none } : Row) }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_a"
                          delta_sum := 3
                          delta_count := 0
                          new_sum := 18
                          new_count := 3
                          new_mean := 6 } : RepairInfo) } }

def fix_bqnf_avg_06_extended_cdc_delete : Fixture :=
  { fixture_id := "fix_bqnf_avg_06_extended_cdc_delete"
    description := "Extended regime B': Delete value 9 from {4, 5, 9}. Exact coboundary repair delta_sum=-9, delta_count=-1."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 18 3 6
    event :=
      { op := CDCOp.delete
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a", value := some 9, updated_at := none } : Row)
        new := none }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_a"
                          delta_sum := -9
                          delta_count := -1
                          new_sum := 9
                          new_count := 2
                          new_mean := 9 / 2 } : RepairInfo) } }

def fix_bqnf_avg_07_non_boundary_update_preserve : Fixture :=
  { fixture_id := "fix_bqnf_avg_07_non_boundary_update_preserve"
    description := "Extended regime B': updated_at change only. Non-boundary attribute routes to Preserve."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 9 2 (9 / 2)
    event :=
      { op := CDCOp.update
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a"
                       value := some 4
                       updated_at := some "2026-10-14T10:00:00Z" } : Row)
        new := some ({ dataset_id := "hist_a"
                       value := some 4
                       updated_at := some "2026-10-14T10:05:00Z" } : Row) }
    expected :=
      { decision := Decision.preserve
        terminal_route := Decision.preserve
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := none } }

def fix_bqnf_avg_08_missing_evidence_invalidate : Fixture :=
  { fixture_id := "fix_bqnf_avg_08_missing_evidence_invalidate"
    description := "Extended regime B': UPDATE event missing required attribute value fails closed to Invalidate."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 9 2 (9 / 2)
    event :=
      { op := CDCOp.update
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a" } : Row)
        new := some ({ dataset_id := "hist_a" } : Row) }
    expected :=
      { decision := Decision.invalidate
        terminal_route := Decision.invalidate
        obstruction_class := ObstructionClass.missingEvidence
        certified := false
        evidence_sufficient := false
        repair := none } }

theorem fix01_expected_unsupported :
    fix_bqnf_avg_01_unextended_history_a_insufficiency.expected.decision =
      Decision.unsupported := rfl

theorem fix01_expected_terminal_route :
    fix_bqnf_avg_01_unextended_history_a_insufficiency.expected.terminal_route =
      Decision.unsupported := rfl

theorem fix01_expected_obstruction :
    fix_bqnf_avg_01_unextended_history_a_insufficiency.expected.obstruction_class =
      ObstructionClass.nonZeroLimitOfSubstrate := rfl

theorem fix02_expected_unsupported :
    fix_bqnf_avg_02_unextended_history_b_insufficiency.expected.decision =
      Decision.unsupported := rfl

theorem fix02_expected_terminal_route :
    fix_bqnf_avg_02_unextended_history_b_insufficiency.expected.terminal_route =
      Decision.unsupported := rfl

theorem fix02_expected_obstruction :
    fix_bqnf_avg_02_unextended_history_b_insufficiency.expected.obstruction_class =
      ObstructionClass.nonZeroLimitOfSubstrate := rfl

theorem fix03_expected_repair :
    fix_bqnf_avg_03_extended_history_a_exact_repair.expected.repair =
      some ({ group_key := "hist_a"
              delta_sum := 9
              delta_count := 1
              new_sum := 15
              new_count := 3
              new_mean := 5 } : RepairInfo) := rfl

theorem fix04_expected_repair :
    fix_bqnf_avg_04_extended_history_b_exact_repair.expected.repair =
      some ({ group_key := "hist_b"
              delta_sum := 9
              delta_count := 1
              new_sum := 18
              new_count := 4
              new_mean := 9 / 2 } : RepairInfo) := rfl

theorem fix05_expected_repair :
    fix_bqnf_avg_05_extended_cdc_update.expected.repair =
      some ({ group_key := "hist_a"
              delta_sum := 3
              delta_count := 0
              new_sum := 18
              new_count := 3
              new_mean := 6 } : RepairInfo) := rfl

theorem fix06_expected_repair :
    fix_bqnf_avg_06_extended_cdc_delete.expected.repair =
      some ({ group_key := "hist_a"
              delta_sum := -9
              delta_count := -1
              new_sum := 9
              new_count := 2
              new_mean := 9 / 2 } : RepairInfo) := rfl

theorem fix07_expected_preserve :
    fix_bqnf_avg_07_non_boundary_update_preserve.expected.decision =
      Decision.preserve := rfl

theorem fix07_expected_repair_none :
    fix_bqnf_avg_07_non_boundary_update_preserve.expected.repair = none := rfl

theorem fix07_boundary_value_unchanged :
    Option.map (fun r => r.value)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.old =
    Option.map (fun r => r.value)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.new := by
  simp [fix_bqnf_avg_07_non_boundary_update_preserve]

theorem fix07_non_boundary_changed :
    Option.map (fun r => r.updated_at)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.old ≠
    Option.map (fun r => r.updated_at)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.new := by
  decide

theorem fix08_expected_invalidate :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.decision =
      Decision.invalidate := rfl

theorem fix08_expected_terminal_route :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.terminal_route =
      Decision.invalidate := rfl

theorem fix08_expected_obstruction :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.obstruction_class =
      ObstructionClass.missingEvidence := rfl

theorem fix08_expected_evidence_insufficient :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.evidence_sufficient =
      false := rfl

theorem fix08_missing_value :
    Option.map (fun r => r.value)
      fix_bqnf_avg_08_missing_evidence_invalidate.event.old = some none ∧
    Option.map (fun r => r.value)
      fix_bqnf_avg_08_missing_evidence_invalidate.event.new = some none := by
  simp [fix_bqnf_avg_08_missing_evidence_invalidate]

end BQNF
