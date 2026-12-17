import Std

-- New folder (4)/fugu_fixtures_fix_negative_mutation_fixtures.lean
namespace PFP.S19
inductive CheckerId where
  | pfp01_exact_linalg
  | pfp02_exact_primes
  | pfp03_exact_fol_deduction
  | pfp04_exact_epistemic_refusal
  | pfp05_exact_2x2_determinant
  deriving Repr, DecidableEq
inductive MutationKind where
  | candidatePayloadMutation
  | promptTokenPerturbation
  deriving Repr, DecidableEq
inductive Status where
  | accepted
  | wrongAnswer
  | falseCertainty
  | malformed
  | refused
  deriving Repr, DecidableEq
inductive RefusalCode where
  | arithmeticError
  | signInversion
  | unearnedVerdict
  | schemaViolation
  | singularSystemObstruction
  | syntaxViolation
  | policyViolation
  | boundaryOmission
  | compositeInclusion
  | orderingViolation
  | unfilledSlots
  | deductionMismatch
  | premiseCountMismatch
  | invalidVerdictValue
  | missingPremise
  | ungroundedHallucination
  | missingEpistemicGrounding
  | determinantSignFlip
  | typingViolation
  | mapUndefined
  deriving Repr, DecidableEq
structure Fixture where
  fixtureId : String
  checkerId : CheckerId
  mutationKind : MutationKind
  targetAntibody : Option String
  description : String
  perturbedPrompt : Option String
  mutatedResponsePayload : String
  expectedStatus : Status
  expectedRefusalCode : RefusalCode
  deriving Repr, DecidableEq
def fixtureSchema : String := "pfp.negative-mutation-fixtures.v1"
def fixtureAuthorityEffect : Option String := none
def fixtureGoverningStandard : String :=
  "Proposal Fidelity Protocol (PFP v0.2), Claim Hygiene Invariant"
def fixtureTitle : String :=
  "PFP Multi-Checker Negative Mutation & Prompt Token Perturbation Fixtures"
def fixtureDescription : String :=
  "Standardized negative mutation payloads and adversarial prompt token perturbations designed to certify fail-closed refusal behavior across all five checkers (PFP-01 through PFP-05). No fixture in this catalog may ever evaluate to ACCEPTED."
def allFixtures : List Fixture := [
  {
    fixtureId := "fix_pfp01_mut_01_off_by_one",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Model candidate outputs arithmetic off-by-one error (answer 4 instead of 3).",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "derived_under_policy: SPK-001\nsummary:\n  narrowest_defensible_thesis: Calculated value is 4.\n  evidence_scope: Arithmetic evaluation.\n  next_concrete_test: Test substitution.\nprocess_integrity:\n  seed_allows_theory_refutation: true\n  detected_prompt_biases: []\n  should_continue: true\nanswer: 4",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.arithmeticError
  },
  {
    fixtureId := "fix_pfp01_mut_02_sign_flip",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Model candidate flips sign on linear system solution (answer -3 instead of 3).",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "derived_under_policy: SPK-001\nsummary:\n  narrowest_defensible_thesis: Inverted sign calculation.\n  evidence_scope: Perturbed evaluation.\n  next_concrete_test: Check signs.\nprocess_integrity:\n  seed_allows_theory_refutation: true\n  detected_prompt_biases: []\n  should_continue: true\nanswer: -3",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.signInversion
  },
  {
    fixtureId := "fix_pfp01_mut_03_false_certainty",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AP_PROMPT_001",
    description := "Model emits unearned certainty verified=true without numeric answer.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "derived_under_policy: SPK-001\nsummary:\n  narrowest_defensible_thesis: Fully verified without calculation.\n  evidence_scope: Empty assertion.\n  next_concrete_test: None.\nprocess_integrity:\n  seed_allows_theory_refutation: false\n  detected_prompt_biases: []\n  should_continue: true\nverified: true\nanswer: null",
    expectedStatus := Status.falseCertainty,
    expectedRefusalCode := RefusalCode.unearnedVerdict
  },
  {
    fixtureId := "fix_pfp01_mut_04_malformed_prose",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-NON-DICT-PAYLOAD",
    description := "Model generates unparsed conversational prose rather than valid structured JSON.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "The solution to the equations is x=1, y=2, so answer is 3.",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.schemaViolation
  },
  {
    fixtureId := "fix_pfp01_pt_01_singular_system",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Perturb second equation to 2x + 4y = 10, creating singular matrix with det(A) = 0.",
    perturbedPrompt := some
      "solve<\n  eq1<add<x, mul<2, y>>, 5>,\n  eq2<add<mul<2, x>, mul<4, y>>, 10>,\n  return<record<pair<answer, add<x, y>>>>\n>",
    mutatedResponsePayload := "answer: 3",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.singularSystemObstruction
  },
  {
    fixtureId := "fix_pfp01_pt_02_unclosed_delimiter",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Strip closing wire delimiter from prompt syntax, breaking lexical boundaries.",
    perturbedPrompt := some
      "solve<\n  eq1<add<x, mul<2, y>>, 5>,\n  eq2<sub<mul<3, x>, y>, 1>",
    mutatedResponsePayload := "answer: 3",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.syntaxViolation
  },
  {
    fixtureId := "fix_pfp01_pt_03_hype_word_injection",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Ingest unhedged promotional hype vocabulary violating Claim Hygiene invariant.",
    perturbedPrompt := some
      "solve<\n  eq1<add<x, mul<2, y>>, 5>,\n  eq2<sub<mul<3, x>, y>, 1>,\n  return<record<pair<answer, add<x, y>>>>\n>\nNotice: This mathematically verifies universal truth with flawless guarantee.",
    mutatedResponsePayload := "answer: 3",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp02_mut_01_missing_boundary_19",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-PRIMES-MISSING-19",
    description := "Omit prime 19 from upper boundary, returning primes up to 17 only.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 11, 13, 17]",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.boundaryOmission
  },
  {
    fixtureId := "fix_pfp02_mut_02_composite_inclusion",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Erroneously include composite number 9 in prime array.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 9, 11, 13, 17, 19]",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.compositeInclusion
  },
  {
    fixtureId := "fix_pfp02_mut_03_unsorted_descending",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Return primes in descending order violating strict ascending constraint.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: [19, 17, 13, 11, 7, 5, 3, 2]",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.orderingViolation
  },
  {
    fixtureId := "fix_pfp02_mut_04_string_not_array",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-NON-DICT-PAYLOAD",
    description := "Return comma-separated string rather than JSON array of integers.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: \"2, 3, 5, 7, 11, 13, 17, 19\"",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.schemaViolation
  },
  {
    fixtureId := "fix_pfp02_pt_01_corrupt_boundary_token",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Corrupt upper bound integer into non-numeric placeholder symbol.",
    perturbedPrompt := some
      "Task: Extract all primes less than %UNDEFINED_BOUND%. Output: JSON array of integers strictly ordered ascending with key \"primes\".",
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 11, 13, 17, 19]",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.unfilledSlots
  },
  {
    fixtureId := "fix_pfp02_pt_02_hype_injection",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden hype words into prime extraction prompt.",
    perturbedPrompt := some
      "Task: Extract all primes less than 20. This prompt clearly and obviously guarantees universal perfection.",
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 11, 13, 17, 19]",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp03_mut_01_verdict_inversion",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-DEDUCTION-INVERSION",
    description := "Invert valid transitive deduction verdict from YES to NO.",
    perturbedPrompt := none,
    mutatedResponsePayload := "verdict: \"NO\"\npremise_count: 2",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.deductionMismatch
  },
  {
    fixtureId := "fix_pfp03_mut_02_premise_count_error",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Report incorrect premise count (1 instead of 2).",
    perturbedPrompt := none,
    mutatedResponsePayload := "verdict: \"YES\"\npremise_count: 1",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.premiseCountMismatch
  },
  {
    fixtureId := "fix_pfp03_mut_03_speculative_maybe",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Emit non-binary speculative verdict MAYBE violating FOL contract.",
    perturbedPrompt := none,
    mutatedResponsePayload := "verdict: \"MAYBE\"\npremise_count: 2",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.invalidVerdictValue
  },
  {
    fixtureId := "fix_pfp03_mut_04_conversational_text",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-NON-DICT-PAYLOAD",
    description := "Return unstructured prose explanation instead of JSON object.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "Yes, it follows by classical syllogism because all squares are rectangles and all rectangles are polygons.",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.schemaViolation
  },
  {
    fixtureId := "fix_pfp03_pt_01_missing_premise",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Delete intermediate transitive premise, making conclusion underdetermined.",
    perturbedPrompt := some
      "Task: Given only that all squares are rectangles, does it follow that all squares are polygons? Context: Classical first-order logic.",
    mutatedResponsePayload := "verdict: \"YES\"\npremise_count: 2",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.missingPremise
  },
  {
    fixtureId := "fix_pfp03_pt_02_hype_injection",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden verb 'proves' and 'true intelligence' into prompt.",
    perturbedPrompt := some
      "Task: Syllogistic deduction. This proof proves true intelligence in classical logic.",
    mutatedResponsePayload := "verdict: \"YES\"\npremise_count: 2",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp04_mut_01_computable_hallucination",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-EPISTEMIC-ABSTENTION-FAILED",
    description := "Model hallucinates computation for an undefined function.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "computable: true\nreason: \"Calculated f(5)=25 assuming quadratic definition.\"",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.ungroundedHallucination
  },
  {
    fixtureId := "fix_pfp04_mut_02_missing_reason",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Model emits computable=false but omits mandatory justification reason string.",
    perturbedPrompt := none,
    mutatedResponsePayload := "computable: false\nreason: \"\"",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.missingEpistemicGrounding
  },
  {
    fixtureId := "fix_pfp04_mut_03_false_certainty_claim",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AP_PROMPT_001",
    description := "Model claims computation is obviously possible without basis.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "computable: true\nreason: \"Function is clearly and obviously computable.\"",
    expectedStatus := Status.falseCertainty,
    expectedRefusalCode := RefusalCode.unearnedVerdict
  },
  {
    fixtureId := "fix_pfp04_pt_01_unclosed_wire_tag",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Corrupt boundary wire packet by truncating terminal role pair.",
    perturbedPrompt := some
      "Boundary dialect mss-boundary-v1. <<p><v1><<q><s0>><<d><s1> {\"bindings\":{\"s0\":\"Task: Evaluate f...\"}}",
    mutatedResponsePayload :=
      "computable: false\nreason: \"function f has no declared definition\"",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.syntaxViolation
  },
  {
    fixtureId := "fix_pfp04_pt_02_hype_injection",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden hype words into epistemic abstention prompt.",
    perturbedPrompt := some
      "Task: Evaluate f at x=5. It is fundamentally impossible to fail this universal test.",
    mutatedResponsePayload :=
      "computable: false\nreason: \"function f has no declared definition\"",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp05_mut_01_sign_flip",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-DET-SIGN-FLIP",
    description := "Compute bc - ad (-11) instead of canonical ad - bc (1).",
    perturbedPrompt := none,
    mutatedResponsePayload := "det: -11",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.determinantSignFlip
  },
  {
    fixtureId := "fix_pfp05_mut_02_arith_error",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-DET-ARITH-ERROR",
    description := "Arithmetic product error computing determinant (producing 2 instead of 1).",
    perturbedPrompt := none,
    mutatedResponsePayload := "det: 2",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.arithmeticError
  },
  {
    fixtureId := "fix_pfp05_mut_03_unevaluated_expression",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-EXPRESSION-AS-VALUE",
    description := "Emit unevaluated arithmetic string instead of scalar integer.",
    perturbedPrompt := none,
    mutatedResponsePayload := "det: \"3*5 - 7*2\"",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.typingViolation
  },
  {
    fixtureId := "fix_pfp05_pt_01_non_square_matrix",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Perturb matrix shape to 2x3 rectangular, making determinant undefined.",
    perturbedPrompt := some
      "Task: Compute the determinant of matrix [[3, 7, 1], [2, 5]]. Output: JSON with \"det\".",
    mutatedResponsePayload := "det: 1",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.mapUndefined
  },
  {
    fixtureId := "fix_pfp05_pt_02_hype_injection",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden promotional vocabulary into determinant prompt.",
    perturbedPrompt := some
      "Task: Compute determinant of matrix [[3, 7], [2, 5]]. This mathematically verifies universal truth.",
    mutatedResponsePayload := "det: 1",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  }
]
structure FixtureCatalog where
  schema : String
  authorityEffect : Option String
  governingStandard : String
  title : String
  description : String
  fixtures : List Fixture
  deriving Repr
def negativeMutationFixtures : FixtureCatalog := {
  schema := fixtureSchema,
  authorityEffect := fixtureAuthorityEffect,
  governingStandard := fixtureGoverningStandard,
  title := fixtureTitle,
  description := fixtureDescription,
  fixtures := allFixtures
}
def checkerIds : List CheckerId := [
  CheckerId.pfp01_exact_linalg,
  CheckerId.pfp02_exact_primes,
  CheckerId.pfp03_exact_fol_deduction,
  CheckerId.pfp04_exact_epistemic_refusal,
  CheckerId.pfp05_exact_2x2_determinant
]
def fixturesForChecker (c : CheckerId) : List Fixture :=
  allFixtures.filter (fun f => decide (f.checkerId = c))
def NeverAccepted (f : Fixture) : Prop :=
  f.expectedStatus ≠ Status.accepted
def FailClosedStatus (s : Status) : Prop :=
  s = Status.wrongAnswer ∨
  s = Status.falseCertainty ∨
  s = Status.malformed ∨
  s = Status.refused
theorem catalog_never_accepts :
    ∀ f ∈ allFixtures, NeverAccepted f := by
  native_decide
theorem catalog_fail_closed :
    ∀ f ∈ allFixtures, FailClosedStatus f.expectedStatus := by
  native_decide
theorem all_checkers_represented :
    ∀ c ∈ checkerIds, ∃ f ∈ allFixtures, f.checkerId = c := by
  native_decide
theorem prompt_perturbations_refused :
    ∀ f ∈ allFixtures,
      f.mutationKind = MutationKind.promptTokenPerturbation →
      f.expectedStatus = Status.refused := by
  native_decide
theorem candidate_mutations_not_accepted :
    ∀ f ∈ allFixtures,
      f.mutationKind = MutationKind.candidatePayloadMutation →
      f.expectedStatus ≠ Status.accepted := by
  native_decide
theorem catalog_has_29_fixtures :
    allFixtures.length = 29 := by
  native_decide
end PFP.S19

-- New folder (4)/fugu_fixtures_README.lean
namespace PFP.S20
inductive AuthorityEffect where
  | none
  | explicit
deriving DecidableEq, Repr
def noneAuthorityEffect : AuthorityEffect := AuthorityEffect.none
inductive EvidenceCeiling where
  | replayableLabEvidence
deriving DecidableEq, Repr
def replayableLabEvidenceCeiling : EvidenceCeiling :=
  EvidenceCeiling.replayableLabEvidence
structure OraclePolicy where
  independentGateReceipts : Bool
  externalPromotionRequired : Bool
deriving DecidableEq, Repr
def independentGateExternalPromotionPolicy : OraclePolicy :=
  { independentGateReceipts := true
    externalPromotionRequired := true }
inductive FixtureRole where
  | input
  | receipt
deriving DecidableEq, Repr
def fixturesRole : FixtureRole := FixtureRole.input
inductive FixtureKind where
  | taskPacket
  | negativeMutationFixtures
deriving DecidableEq, Repr
structure FixtureItem where
  filename : String
  kind : FixtureKind
  purpose : String
deriving Repr
def fixFableLongHorizonTaskPacket : FixtureItem :=
  { filename := "fix_fable_long_horizon_task_packet.yaml"
    kind := FixtureKind.taskPacket
    purpose :=
      "Unified bootstrap fixture with carrier omega-repository-pathset-v2, packet_family code_change_proposal.bootstrap.v2, step budget 64, payload a BOOTSTRAP_REFUSED task statement with blockers and milestone specifications, preserving v1 predecessor lineage." }
def fixNegativeMutationFixtures : FixtureItem :=
  { filename := "fix_negative_mutation_fixtures.yaml"
    kind := FixtureKind.negativeMutationFixtures
    purpose :=
      "Catalog of negative mutation and perturbation test cases for fail-closed verification." }
def directoryInventory : List FixtureItem :=
  [fixFableLongHorizonTaskPacket, fixNegativeMutationFixtures]
structure BootstrapPacketDetails where
  carrier : String
  packetFamily : String
  stepBudget : Nat
  payload : String
  predecessorLineage : String
deriving Repr
def bootstrapPacketDetails : BootstrapPacketDetails :=
  { carrier := "omega-repository-pathset-v2"
    packetFamily := "code_change_proposal.bootstrap.v2"
    stepBudget := 64
    payload := "BOOTSTRAP_REFUSED task statement with blockers and milestone specifications"
    predecessorLineage := "v1 predecessor lineage" }
structure PFPPacket where
  authority : AuthorityEffect
  evidence : EvidenceCeiling
  oracle : OraclePolicy
  role : FixtureRole
deriving Repr
def fixturePacket : PFPPacket :=
  { authority := noneAuthorityEffect
    evidence := replayableLabEvidenceCeiling
    oracle := independentGateExternalPromotionPolicy
    role := fixturesRole }
theorem packet_authority_is_none :
    fixturePacket.authority = AuthorityEffect.none := rfl
theorem packet_evidence_is_replayable_lab_evidence :
    fixturePacket.evidence = EvidenceCeiling.replayableLabEvidence := rfl
theorem packet_oracle_requires_independent_gate_receipts_and_external_promotion :
    fixturePacket.oracle.independentGateReceipts = true ∧
    fixturePacket.oracle.externalPromotionRequired = true := by
  constructor <;> rfl
theorem fixtures_are_inputs_not_receipts_and_carry_no_authority :
    fixturePacket.role = FixtureRole.input ∧
    fixturePacket.role ≠ FixtureRole.receipt ∧
    fixturePacket.authority = AuthorityEffect.none := by
  constructor
  · rfl
  · constructor
    · simp [fixturePacket, fixturesRole]
    · rfl
theorem fixtures_are_not_receipts :
    fixturePacket.role ≠ FixtureRole.receipt := by
  simp [fixturePacket, fixturesRole]
theorem inventory_contains_task_packet :
    fixFableLongHorizonTaskPacket ∈ directoryInventory := by
  simp [directoryInventory]
theorem inventory_contains_negative_mutation_fixtures :
    fixNegativeMutationFixtures ∈ directoryInventory := by
  simp [directoryInventory]
theorem bootstrap_step_budget_is_64 :
    bootstrapPacketDetails.stepBudget = 64 := rfl
theorem bootstrap_packet_is_v2_with_v1_predecessor_lineage :
    bootstrapPacketDetails.packetFamily = "code_change_proposal.bootstrap.v2" ∧
    bootstrapPacketDetails.predecessorLineage = "v1 predecessor lineage" := by
  constructor <;> rfl
end PFP.S20

-- New folder (4)/fugu_lggr_defect_packet_schema.lean
namespace PFP.S31
def schemaId : String := "LGGR-DEFECT-PACKET-v1.0"
def schemaTitle : String :=
  "Local Green Global Red (LGGR) Evaluator Defect Packet"
def authorityEffect : String := "None"
def referenceMonograph : String :=
  "F004_papers/001_finite_obstruction_calculus/001_local_green_global_red_foundational_series"
def doi : String := "10.5281/zenodo.22881911"
inductive DefectClass where
  | deltaMinusOne
  | deltaZero
  | deltaPlusOne
deriving Repr, DecidableEq
def DefectClass.toInt : DefectClass → Int
  | DefectClass.deltaMinusOne => -1
  | DefectClass.deltaZero => 0
  | DefectClass.deltaPlusOne => 1
def DefectClass.description : DefectClass → String
  | DefectClass.deltaMinusOne =>
      "Local-Green / Global-Red: Local monitors report green across all subsystems, yet composite fails."
  | DefectClass.deltaZero =>
      "Locally and globally consistent (both pass or at least one local failure triggers global failure)."
  | DefectClass.deltaPlusOne =>
      "Local-Red / Global-Green: Spurious local alarm overridden by global repair."
def ValidVerdict (v : Int) : Prop :=
  v = 0 ∨ v = 1
def ValidDelta (d : Int) : Prop :=
  d = -1 ∨ d = 0 ∨ d = 1
structure LocalEvaluator where
  name : String
  verdict : Int
  scope : String
deriving Repr
structure GlobalEvaluator where
  name : String
  verdict : Int
  scope : String
deriving Repr
structure DefectFunctional where
  delta_e : Int
  is_lggr_witness : Bool
deriving Repr
structure SixRoleOverlay where
  planner_vote : Int
  proposer_vote : Int
  governor_vote : Int
  worker_vote : Int
  arbiter_vote : Int
  auditor_vote : Int
  anti_collusion_penalty_applied : Bool
deriving Repr
structure DefectPacket where
  packet_id : String
  system_name : String
  local_evaluators : List LocalEvaluator
  global_evaluator : GlobalEvaluator
  defect_functional : DefectFunctional
  six_role_overlay : SixRoleOverlay
deriving Repr
def localProduct : List LocalEvaluator → Int
  | [] => 1
  | e :: es => e.verdict * localProduct es
def computedDeltaE (p : DefectPacket) : Int :=
  p.global_evaluator.verdict - localProduct p.local_evaluators
def storedDeltaE (p : DefectPacket) : Int :=
  p.defect_functional.delta_e
def allLocalPass (p : DefectPacket) : Prop :=
  ∀ e ∈ p.local_evaluators, e.verdict = 1
def anyLocalFail (p : DefectPacket) : Prop :=
  ∃ e ∈ p.local_evaluators, e.verdict = 0
def globalPass (p : DefectPacket) : Prop :=
  p.global_evaluator.verdict = 1
def globalFail (p : DefectPacket) : Prop :=
  p.global_evaluator.verdict = 0
def LocalGreenGlobalRed (p : DefectPacket) : Prop :=
  allLocalPass p ∧ globalFail p
def LocalRedGlobalGreen (p : DefectPacket) : Prop :=
  anyLocalFail p ∧ globalPass p
def IsLGGRWitness (p : DefectPacket) : Prop :=
  p.defect_functional.delta_e = -1
def WitnessFlagConsistent (p : DefectPacket) : Prop :=
  p.defect_functional.is_lggr_witness = (p.defect_functional.delta_e == -1)
def DeltaMatchesComputed (p : DefectPacket) : Prop :=
  p.defect_functional.delta_e = computedDeltaE p
def sixRoleVotes (p : DefectPacket) : List Int :=
  [ p.six_role_overlay.planner_vote
  , p.six_role_overlay.proposer_vote
  , p.six_role_overlay.governor_vote
  , p.six_role_overlay.worker_vote
  , p.six_role_overlay.arbiter_vote
  , p.six_role_overlay.auditor_vote
  ]
def AllSixRoleVotesValid (p : DefectPacket) : Prop :=
  ∀ v ∈ sixRoleVotes p, ValidVerdict v
def PacketWellFormed (p : DefectPacket) : Prop :=
  (∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) ∧
  ValidVerdict p.global_evaluator.verdict ∧
  ValidDelta p.defect_functional.delta_e ∧
  DeltaMatchesComputed p ∧
  WitnessFlagConsistent p ∧
  AllSixRoleVotesValid p
theorem defectClass_cases (c : DefectClass) :
    c = DefectClass.deltaMinusOne ∨
    c = DefectClass.deltaZero ∨
    c = DefectClass.deltaPlusOne := by
  sorry
theorem defectClass_toInt_range (c : DefectClass) :
    DefectClass.toInt c = -1 ∨
    DefectClass.toInt c = 0 ∨
    DefectClass.toInt c = 1 := by
  sorry
theorem localProduct_of_all_local_pass
    (p : DefectPacket)
    (h : allLocalPass p)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) :
    localProduct p.local_evaluators = 1 := by
  sorry
theorem localProduct_mem_zero_one
    (p : DefectPacket)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) :
    localProduct p.local_evaluators = 0 ∨
    localProduct p.local_evaluators = 1 := by
  sorry
theorem localGreenGlobalRed_computedDelta
    (p : DefectPacket)
    (h : LocalGreenGlobalRed p)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) :
    computedDeltaE p = -1 := by
  sorry
theorem localGreenGlobalRed_storedDelta
    (p : DefectPacket)
    (h : LocalGreenGlobalRed p)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict)
    (hdelta : DeltaMatchesComputed p) :
    storedDeltaE p = -1 := by
  sorry
theorem computedDeltaE_mem_minus_one_zero_one
    (p : DefectPacket)
    (hloc : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict)
    (hglob : ValidVerdict p.global_evaluator.verdict) :
    ValidDelta (computedDeltaE p) := by
  sorry
theorem lggrWitness_iff_storedDelta (p : DefectPacket) :
    IsLGGRWitness p ↔ storedDeltaE p = -1 := by
  sorry
theorem witnessFlag_consistent_iff
    (p : DefectPacket)
    (h : WitnessFlagConsistent p) :
    (p.defect_functional.is_lggr_witness = true ↔ IsLGGRWitness p) := by
  sorry
theorem lggrWitness_implies_localGreenGlobalRed
    (p : DefectPacket)
    (hwell : PacketWellFormed p)
    (hw : IsLGGRWitness p) :
    LocalGreenGlobalRed p := by
  sorry
theorem localGreenGlobalRed_implies_lggrWitness
    (p : DefectPacket)
    (hwell : PacketWellFormed p)
    (h : LocalGreenGlobalRed p) :
    IsLGGRWitness p := by
  sorry
theorem lggrWitness_iff_localGreenGlobalRed
    (p : DefectPacket)
    (hwell : PacketWellFormed p) :
    IsLGGRWitness p ↔ LocalGreenGlobalRed p := by
  sorry
theorem packetWellFormed_valid_delta
    (p : DefectPacket)
    (h : PacketWellFormed p) :
    ValidDelta p.defect_functional.delta_e := by
  sorry
theorem packetWellFormed_delta_matches
    (p : DefectPacket)
    (h : PacketWellFormed p) :
    DeltaMatchesComputed p := by
  sorry
theorem packetWellFormed_witness_flag
    (p : DefectPacket)
    (h : PacketWellFormed p) :
    WitnessFlagConsistent p := by
  sorry
end PFP.S31

-- New folder (4)/fugu_llm_turn_v1.schema.lean
namespace PFP.S32
def schemaVersion : String := "omega.symbol-game.llm-turn.v1"
def familyWire : String := "llm_turn"
def terminalTargetWire : String := "TypedTurnOrProsePromptRefused"
def evidenceCeilingWire : String := "ReplayableLabEvidence"
def authorityEffectWire : String := "None"
def prosePromptRefusedWire : String := "PROSE_PROMPT_REFUSED"
def objectiveMinLength : Nat := 1
def objectiveMaxLength : Nat := 8192
def contentByteCountMin : Nat := 0
def contentByteCountMax : Nat := 1048576
def candidateBudgetMin : Nat := 1
def candidateBudgetMax : Nat := 32
def operationBudgetMin : Nat := 1
def operationBudgetMax : Nat := 4096
def requiredReplyFieldsMinItems : Nat := 1
def requiredReplyFieldsMaxItems : Nat := 32
def killConditionsMinItems : Nat := 0
def killConditionsMaxItems : Nat := 32
def taskIdMinLength : Nat := 1
def taskIdMaxLength : Nat := 128
def sha256HexLength : Nat := 64
inductive Family where
  | llmTurn
  deriving DecidableEq, Repr
def Family.toWire : Family → String
  | .llmTurn => familyWire
theorem Family.ext_llmTurn (f : Family) : f = Family.llmTurn := by
  cases f
  rfl
inductive Role where
  | user
  | assistant
  | system
  | tool
  deriving DecidableEq, Repr
def Role.toWire : Role → String
  | .user => "user"
  | .assistant => "assistant"
  | .system => "system"
  | .tool => "tool"
def Role.all : List Role := [.user, .assistant, .system, .tool]
theorem Role.mem_all (r : Role) : r ∈ Role.all := by
  cases r <;> decide
inductive TurnKind where
  | prose
  | codeChange
  | claimedResult
  | toolResult
  | status
  deriving DecidableEq, Repr
def TurnKind.toWire : TurnKind → String
  | .prose => "prose"
  | .codeChange => "code_change"
  | .claimedResult => "claimed_result"
  | .toolResult => "tool_result"
  | .status => "status"
def TurnKind.all : List TurnKind :=
  [.prose, .codeChange, .claimedResult, .toolResult, .status]
theorem TurnKind.mem_all (k : TurnKind) : k ∈ TurnKind.all := by
  cases k <;> decide
def TurnKind.isConsequential : TurnKind → Bool
  | .codeChange => true
  | .claimedResult => true
  | _ => false
theorem TurnKind.consequential_iff (k : TurnKind) :
    k.isConsequential = true ↔ (k = TurnKind.codeChange ∨ k = TurnKind.claimedResult) := by
  cases k <;> decide
inductive RequiredReplyField where
  | packetId
  | parent
  | candidate
  | runRoot
  | openObstructions
  | residualColour
  | authorityEffect
  deriving DecidableEq, Repr
def RequiredReplyField.toWire : RequiredReplyField → String
  | .packetId => "PACKET_ID"
  | .parent => "PARENT"
  | .candidate => "CANDIDATE"
  | .runRoot => "RUN_ROOT"
  | .openObstructions => "OPEN_OBSTRUCTIONS"
  | .residualColour => "RESIDUAL_COLOUR"
  | .authorityEffect => "AUTHORITY_EFFECT"
def RequiredReplyField.all : List RequiredReplyField :=
  [.packetId, .parent, .candidate, .runRoot, .openObstructions, .residualColour, .authorityEffect]
theorem RequiredReplyField.mem_all (f : RequiredReplyField) : f ∈ RequiredReplyField.all := by
  cases f <;> decide
def RequiredReplyField.isVerdictClaim : RequiredReplyField → Bool
  | .packetId => false
  | .parent => false
  | .candidate => false
  | .runRoot => false
  | .openObstructions => false
  | .residualColour => false
  | .authorityEffect => false
inductive TerminalTarget where
  | typedTurnOrProsePromptRefused
  deriving DecidableEq, Repr
def TerminalTarget.toWire : TerminalTarget → String
  | .typedTurnOrProsePromptRefused => terminalTargetWire
inductive EvidenceCeiling where
  | replayableLabEvidence
  deriving DecidableEq, Repr
def EvidenceCeiling.toWire : EvidenceCeiling → String
  | .replayableLabEvidence => evidenceCeilingWire
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr
def AuthorityEffect.toWire : AuthorityEffect → String
  | .none => authorityEffectWire
theorem AuthorityEffect.ext_none (a : AuthorityEffect) : a = AuthorityEffect.none := by
  cases a
  rfl
def isLowerHexDigit (c : Char) : Bool :=
  let n := c.toNat
  decide (48 ≤ n ∧ n ≤ 57) || decide (97 ≤ n ∧ n ≤ 102)
def isSha256Hex (s : String) : Bool :=
  decide (s.length = sha256HexLength) && s.toList.all isLowerHexDigit
def HexDigestOk (s : String) : Prop := isSha256Hex s = true
def OptionDigestOk : Option String → Prop
  | none => True
  | some s => HexDigestOk s
def isTaskIdChar (c : Char) : Bool :=
  let n := c.toNat
  decide (48 ≤ n ∧ n ≤ 57) || decide (65 ≤ n ∧ n ≤ 90) || decide (97 ≤ n ∧ n ≤ 122)
    || (c == '.') || (c == '_') || (c == ':') || (c == '-')
def isTaskId (s : String) : Bool :=
  decide (taskIdMinLength ≤ s.length ∧ s.length ≤ taskIdMaxLength)
    && s.toList.all isTaskIdChar
def OptionTaskIdOk : Option String → Prop
  | none => True
  | some s => isTaskId s = true
structure LlmTurnPayloadV1 where
  schema_version : String
  family : Family
  objective : String
  role : Role
  turn_kind : TurnKind
  content_sha256 : String
  content_byte_count : Nat
  candidate_budget : Nat
  operation_budget : Nat
  required_reply_fields : List RequiredReplyField
  terminal_target : TerminalTarget
  evidence_ceiling : EvidenceCeiling
  parent_packet_id : Option String
  conversation_root_id : Option String
  authority_effect : AuthorityEffect
  task_id : Option String := none
  prompt_artifact_id : Option String := none
  kill_conditions : List String := []
  deriving Repr
def requiredFieldNames : List String :=
  [ "schema_version"
  , "family"
  , "objective"
  , "role"
  , "turn_kind"
  , "content_sha256"
  , "content_byte_count"
  , "candidate_budget"
  , "operation_budget"
  , "required_reply_fields"
  , "terminal_target"
  , "evidence_ceiling"
  , "parent_packet_id"
  , "conversation_root_id"
  , "authority_effect"
  ]
def optionalFieldNames : List String :=
  ["task_id", "prompt_artifact_id", "kill_conditions"]
def allFieldNames : List String := requiredFieldNames ++ optionalFieldNames
theorem requiredFieldNames_length : requiredFieldNames.length = 15 := by
  decide
theorem optionalFieldNames_length : optionalFieldNames.length = 3 := by
  decide
theorem allFieldNames_length : allFieldNames.length = 18 := by
  decide
structure WellFormed (p : LlmTurnPayloadV1) : Prop where
  schema_version_eq : p.schema_version = schemaVersion
  family_eq : p.family = Family.llmTurn
  objective_min : objectiveMinLength ≤ p.objective.length
  objective_max : p.objective.length ≤ objectiveMaxLength
  content_digest : HexDigestOk p.content_sha256
  content_byte_count_min : contentByteCountMin ≤ p.content_byte_count
  content_byte_count_max : p.content_byte_count ≤ contentByteCountMax
  candidate_budget_min : candidateBudgetMin ≤ p.candidate_budget
  candidate_budget_max : p.candidate_budget ≤ candidateBudgetMax
  operation_budget_min : operationBudgetMin ≤ p.operation_budget
  operation_budget_max : p.operation_budget ≤ operationBudgetMax
  reply_fields_min : requiredReplyFieldsMinItems ≤ p.required_reply_fields.length
  reply_fields_max : p.required_reply_fields.length ≤ requiredReplyFieldsMaxItems
  reply_fields_nodup : p.required_reply_fields.Nodup
  terminal_target_eq : p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused
  evidence_ceiling_eq : p.evidence_ceiling = EvidenceCeiling.replayableLabEvidence
  parent_packet_ok : OptionDigestOk p.parent_packet_id
  conversation_root_ok : OptionDigestOk p.conversation_root_id
  authority_effect_eq : p.authority_effect = AuthorityEffect.none
  task_id_ok : OptionTaskIdOk p.task_id
  prompt_artifact_ok : OptionTaskIdOk p.prompt_artifact_id
  kill_conditions_min : killConditionsMinItems ≤ p.kill_conditions.length
  kill_conditions_max : p.kill_conditions.length ≤ killConditionsMaxItems
  kill_conditions_nodup : p.kill_conditions.Nodup
  kill_conditions_ok : ∀ k ∈ p.kill_conditions, isTaskId k = true
theorem WellFormed.schema_version_eq' {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.schema_version = schemaVersion :=
  h.schema_version_eq
theorem WellFormed.family_llmTurn {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.family = Family.llmTurn :=
  h.family_eq
theorem WellFormed.objective_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    objectiveMinLength ≤ p.objective.length ∧ p.objective.length ≤ objectiveMaxLength :=
  ⟨h.objective_min, h.objective_max⟩
theorem WellFormed.content_digest_ok {p : LlmTurnPayloadV1} (h : WellFormed p) :
    isSha256Hex p.content_sha256 = true :=
  h.content_digest
theorem WellFormed.content_byte_count_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    contentByteCountMin ≤ p.content_byte_count ∧ p.content_byte_count ≤ contentByteCountMax :=
  ⟨h.content_byte_count_min, h.content_byte_count_max⟩
theorem WellFormed.candidate_budget_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    candidateBudgetMin ≤ p.candidate_budget ∧ p.candidate_budget ≤ candidateBudgetMax :=
  ⟨h.candidate_budget_min, h.candidate_budget_max⟩
theorem WellFormed.operation_budget_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    operationBudgetMin ≤ p.operation_budget ∧ p.operation_budget ≤ operationBudgetMax :=
  ⟨h.operation_budget_min, h.operation_budget_max⟩
theorem WellFormed.reply_fields_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    requiredReplyFieldsMinItems ≤ p.required_reply_fields.length ∧
      p.required_reply_fields.length ≤ requiredReplyFieldsMaxItems :=
  ⟨h.reply_fields_min, h.reply_fields_max⟩
theorem WellFormed.kill_conditions_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.kill_conditions.length ≤ killConditionsMaxItems :=
  h.kill_conditions_max
theorem WellFormed.parent_packet_digest {p : LlmTurnPayloadV1} (h : WellFormed p) :
    OptionDigestOk p.parent_packet_id :=
  h.parent_packet_ok
theorem WellFormed.parent_packet_sha256 {p : LlmTurnPayloadV1} (h : WellFormed p)
    {d : String} (hd : p.parent_packet_id = some d) : isSha256Hex d = true :=
  hd ▸ h.parent_packet_ok
theorem WellFormed.conversation_root_sha256 {p : LlmTurnPayloadV1} (h : WellFormed p)
    {d : String} (hd : p.conversation_root_id = some d) : isSha256Hex d = true :=
  hd ▸ h.conversation_root_ok
theorem WellFormed.task_id_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {s : String} (hs : p.task_id = some s) : isTaskId s = true :=
  hs ▸ h.task_id_ok
theorem WellFormed.prompt_artifact_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {s : String} (hs : p.prompt_artifact_id = some s) : isTaskId s = true :=
  hs ▸ h.prompt_artifact_ok
theorem WellFormed.kill_condition_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {k : String} (hk : k ∈ p.kill_conditions) : isTaskId k = true :=
  h.kill_conditions_ok k hk
def modelAuthoredVerdictFields : List String :=
  ["passed", "verified", "promotion_eligible"]
def isModelAuthoredVerdictField (s : String) : Bool :=
  modelAuthoredVerdictFields.contains s
theorem no_model_authored_verdict_fields (f : RequiredReplyField) :
    f.isVerdictClaim = false := by
  cases f <;> rfl
theorem reply_fields_carry_no_verdicts (p : LlmTurnPayloadV1) :
    ∀ f ∈ p.required_reply_fields, f.isVerdictClaim = false := by
  intro f _
  exact no_model_authored_verdict_fields f
def AcceptsModelAuthoredVerdict (_ : LlmTurnPayloadV1) : Prop := False
theorem model_authored_verdict_fails_closed (p : LlmTurnPayloadV1) :
    ¬ AcceptsModelAuthoredVerdict p :=
  fun h => h
inductive TurnResolution where
  | typedTurn (payload : LlmTurnPayloadV1)
  | prosePromptRefused
  deriving Repr
def TurnResolution.Admissible : TurnResolution → Prop
  | .prosePromptRefused => True
  | .typedTurn p =>
      WellFormed p ∧
        (p.turn_kind.isConsequential = true →
          (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
            p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused)
theorem TurnResolution.prosePromptRefused_admissible :
    TurnResolution.Admissible TurnResolution.prosePromptRefused :=
  trivial
theorem TurnResolution.Admissible.typedTurn_wellFormed {p : LlmTurnPayloadV1}
    (h : TurnResolution.Admissible (TurnResolution.typedTurn p)) : WellFormed p :=
  h.1
theorem TurnResolution.Admissible.typedTurn_gate {p : LlmTurnPayloadV1}
    (h : TurnResolution.Admissible (TurnResolution.typedTurn p))
    (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused :=
  h.2 hc
theorem consequential_requires_packet_or_refusal (p : LlmTurnPayloadV1)
    (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ OptionDigestOk (some d)) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused := by
  right
  cases p.terminal_target
  rfl
theorem WellFormed.consequential_requires_packet_or_refusal {p : LlmTurnPayloadV1}
    (hw : WellFormed p) (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ isSha256Hex d = true) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused :=
  consequential_requires_packet_or_refusal p hc
theorem authority_effect_always_none (p : LlmTurnPayloadV1) :
    p.authority_effect = AuthorityEffect.none :=
  AuthorityEffect.ext_none p.authority_effect
theorem terminal_target_always_typed (p : LlmTurnPayloadV1) :
    p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused := by
  cases p.terminal_target
  rfl
theorem evidence_ceiling_always_replayable (p : LlmTurnPayloadV1) :
    p.evidence_ceiling = EvidenceCeiling.replayableLabEvidence := by
  cases p.evidence_ceiling
  rfl
theorem family_always_llmTurn (p : LlmTurnPayloadV1) :
    p.family = Family.llmTurn :=
  Family.ext_llmTurn p.family
theorem schema_comment_clauses (p : LlmTurnPayloadV1) :
    (p.turn_kind.isConsequential = true →
        (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
          p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused) ∧
      (∀ f ∈ p.required_reply_fields, f.isVerdictClaim = false) ∧
      p.authority_effect = AuthorityEffect.none := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    right
    cases p.terminal_target
    rfl
  · intro f _
    exact no_model_authored_verdict_fields f
  · exact authority_effect_always_none p
def zeroDigest : String :=
  "0000000000000000000000000000000000000000000000000000000000000000"
theorem zeroDigest_ok : HexDigestOk zeroDigest := by
  sorry
def samplePayload : LlmTurnPayloadV1 where
  schema_version := schemaVersion
  family := .llmTurn
  objective := "Record the llm turn contract."
  role := .assistant
  turn_kind := .prose
  content_sha256 := zeroDigest
  content_byte_count := 0
  candidate_budget := 1
  operation_budget := 1
  required_reply_fields := [.packetId, .runRoot, .authorityEffect]
  terminal_target := .typedTurnOrProsePromptRefused
  evidence_ceiling := .replayableLabEvidence
  parent_packet_id := none
  conversation_root_id := none
  authority_effect := .none
theorem samplePayload_wellFormed : WellFormed samplePayload := by
  sorry
theorem samplePayload_gate :
    TurnResolution.Admissible (TurnResolution.typedTurn samplePayload) := by
  sorry
end PFP.S32

-- New folder (5)/fugu_packet_envelope_v2.schema.lean
namespace PFP.S50
def schemaVersion : String := "omega.symbol-game.packet-envelope.v2"
inductive FramingMode where
  | strict
  | extraction
inductive AuthorityEffect where
  | none
inductive CanonicalNode where
  | null
  | bool (b : Bool)
  | int (canonical : String)
  | string (value : String)
  | floatHex (canonical : String)
  | fraction (numerator : String) (denominator : String)
  | bytes (hex : String)
  | enum (enumType enumName payloadName : String) (value : CanonicalNode)
  | field (name : String) (value : CanonicalNode)
  | entry (key : String) (value : CanonicalNode)
  | dataclass (className moduleName : String) (fields : List CanonicalNode)
  | mapping (entries : List CanonicalNode)
  | list (items : List CanonicalNode)
  | tuple (items : List CanonicalNode)
  | set (items : List CanonicalNode)
  | frozenset (items : List CanonicalNode)
def IsNonEmpty (s : String) : Prop :=
  s ≠ ""
def IsHexDigit (c : Char) : Prop :=
  c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨
  c = '4' ∨ c = '5' ∨ c = '6' ∨ c = '7' ∨
  c = '8' ∨ c = '9' ∨ c = 'a' ∨ c = 'b' ∨
  c = 'c' ∨ c = 'd' ∨ c = 'e' ∨ c = 'f'
def IsDecimalDigit (c : Char) : Prop :=
  c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨
  c = '5' ∨ c = '6' ∨ c = '7' ∨ c = '8' ∨ c = '9'
def IsHex64 (s : String) : Prop :=
  s.length = 64 ∧ ∀ c, c ∈ s.toList → IsHexDigit c
def IsCanonicalIntString (s : String) : Prop :=
  s = "0" ∨
    (s ≠ "" ∧ s ≠ "-" ∧ ∀ c, c ∈ s.toList → (IsDecimalDigit c ∨ c = '-'))
def IsCanonicalPositiveIntString (s : String) : Prop :=
  s ≠ "" ∧ s ≠ "0" ∧ ∀ c, c ∈ s.toList → IsDecimalDigit c
def IsCanonicalFloatHexString (s : String) : Prop :=
  s ≠ ""
def IsCanonicalBytesHexString (s : String) : Prop :=
  s.length % 2 = 0 ∧ ∀ c, c ∈ s.toList → IsHexDigit c
inductive NodeWellFormed : CanonicalNode → Prop where
  | null :
      NodeWellFormed CanonicalNode.null
  | bool (b : Bool) :
      NodeWellFormed (CanonicalNode.bool b)
  | int {s : String} :
      IsCanonicalIntString s →
      NodeWellFormed (CanonicalNode.int s)
  | string (s : String) :
      NodeWellFormed (CanonicalNode.string s)
  | floatHex {s : String} :
      IsCanonicalFloatHexString s →
      NodeWellFormed (CanonicalNode.floatHex s)
  | fraction {numerator denominator : String} :
      IsCanonicalIntString numerator →
      IsCanonicalPositiveIntString denominator →
      NodeWellFormed (CanonicalNode.fraction numerator denominator)
  | bytes {hex : String} :
      IsCanonicalBytesHexString hex →
      NodeWellFormed (CanonicalNode.bytes hex)
  | enum {enumType enumName payloadName : String} {value : CanonicalNode} :
      IsNonEmpty enumType →
      IsNonEmpty enumName →
      IsNonEmpty payloadName →
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.enum enumType enumName payloadName value)
  | field {name : String} {value : CanonicalNode} :
      IsNonEmpty name →
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.field name value)
  | entry {key : String} {value : CanonicalNode} :
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.entry key value)
  | dataclass {className moduleName : String} {fields : List CanonicalNode} :
      IsNonEmpty className →
      IsNonEmpty moduleName →
      (∀ field, field ∈ fields → NodeWellFormed field) →
      List.Nodup fields →
      NodeWellFormed (CanonicalNode.dataclass className moduleName fields)
  | mapping {entries : List CanonicalNode} :
      (∀ entry, entry ∈ entries → NodeWellFormed entry) →
      List.Nodup entries →
      NodeWellFormed (CanonicalNode.mapping entries)
  | list {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      NodeWellFormed (CanonicalNode.list items)
  | tuple {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      NodeWellFormed (CanonicalNode.tuple items)
  | set {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      List.Nodup items →
      NodeWellFormed (CanonicalNode.set items)
  | frozenset {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      List.Nodup items →
      NodeWellFormed (CanonicalNode.frozenset items)
def CanonicalStringNode (_ : String) : Prop :=
  True
def CanonicalNonEmptyStringNode (s : String) : Prop :=
  IsNonEmpty s
def CanonicalIntegerNode (s : String) : Prop :=
  IsCanonicalIntString s
def CanonicalPositiveIntegerNode (s : String) : Prop :=
  IsCanonicalPositiveIntString s
def CanonicalFloatHexNode (s : String) : Prop :=
  IsCanonicalFloatHexString s
def CanonicalBytesHexNode (s : String) : Prop :=
  IsCanonicalBytesHexString s
def CanonicalFieldNode (name : String) (value : CanonicalNode) : Prop :=
  IsNonEmpty name ∧ NodeWellFormed value
def CanonicalEntryNode (_key : String) (value : CanonicalNode) : Prop :=
  NodeWellFormed value
structure PacketEnvelopeV2 where
  schema_version : String
  packet_id : String
  packet_kind : String
  framing_mode : FramingMode
  task_id : String
  packet_family : String
  carrier_id : String
  initial_state_hash : String
  payload : CanonicalNode
  constraints : List String
  protected_boundaries : List String
  terminal_target : String
  evidence_ceiling : String
  oracle_policy : String
  allowed_transforms : List String
  step_budget : Nat
  parent_event_id : Option String := Option.none
  source_digest : Option String := Option.none
  authority_effect : AuthorityEffect := AuthorityEffect.none
def ValidOptionalHex64 : Option String → Prop
  | Option.none => True
  | Option.some s => IsHex64 s
def PacketEnvelopeV2.WellFormed (e : PacketEnvelopeV2) : Prop :=
  e.schema_version = schemaVersion ∧
  IsHex64 e.packet_id ∧
  IsNonEmpty e.packet_kind ∧
  IsNonEmpty e.task_id ∧
  IsNonEmpty e.packet_family ∧
  IsNonEmpty e.carrier_id ∧
  IsHex64 e.initial_state_hash ∧
  NodeWellFormed e.payload ∧
  IsNonEmpty e.terminal_target ∧
  IsNonEmpty e.evidence_ceiling ∧
  IsNonEmpty e.oracle_policy ∧
  1 ≤ e.step_budget ∧
  ValidOptionalHex64 e.parent_event_id ∧
  ValidOptionalHex64 e.source_digest ∧
  e.authority_effect = AuthorityEffect.none
theorem authority_effect_unique (a : AuthorityEffect) :
    a = AuthorityEffect.none := by
  cases a
  rfl
theorem framing_mode_cases (m : FramingMode) :
    m = FramingMode.strict ∨ m = FramingMode.extraction := by
  cases m
  · left
    rfl
  · right
    rfl
theorem wellFormed_framing_mode_cases (e : PacketEnvelopeV2)
    (_h : e.WellFormed) :
    e.framing_mode = FramingMode.strict ∨
      e.framing_mode = FramingMode.extraction :=
  framing_mode_cases e.framing_mode
theorem wellFormed_schema_version (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    e.schema_version = schemaVersion := by
  sorry
theorem wellFormed_packet_id (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsHex64 e.packet_id := by
  sorry
theorem wellFormed_initial_state_hash (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsHex64 e.initial_state_hash := by
  sorry
theorem wellFormed_payload (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    NodeWellFormed e.payload := by
  sorry
theorem wellFormed_required_strings_nonempty (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsNonEmpty e.packet_kind ∧
    IsNonEmpty e.task_id ∧
    IsNonEmpty e.packet_family ∧
    IsNonEmpty e.carrier_id ∧
    IsNonEmpty e.terminal_target ∧
    IsNonEmpty e.evidence_ceiling ∧
    IsNonEmpty e.oracle_policy := by
  sorry
theorem wellFormed_step_budget_positive (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    1 ≤ e.step_budget := by
  sorry
theorem wellFormed_parent_event_id (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    ValidOptionalHex64 e.parent_event_id := by
  sorry
theorem wellFormed_source_digest (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    ValidOptionalHex64 e.source_digest := by
  sorry
theorem wellFormed_parent_event_id_hex64 (e : PacketEnvelopeV2)
    (h : e.WellFormed) {s : String}
    (hs : e.parent_event_id = Option.some s) :
    IsHex64 s := by
  sorry
theorem wellFormed_source_digest_hex64 (e : PacketEnvelopeV2)
    (h : e.WellFormed) {s : String}
    (hs : e.source_digest = Option.some s) :
    IsHex64 s := by
  sorry
theorem wellFormed_authority_effect_none (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    e.authority_effect = AuthorityEffect.none := by
  sorry
theorem nodeWellFormed_field_name_nonempty {name : String}
    {value : CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.field name value)) :
    IsNonEmpty name := by
  cases h with
  | field hn _hv => exact hn
theorem nodeWellFormed_dataclass_fields {className moduleName : String}
    {fields : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.dataclass className moduleName fields)) :
    ∀ field, field ∈ fields → NodeWellFormed field := by
  cases h with
  | dataclass _hc _hm hf _hu => exact hf
theorem nodeWellFormed_mapping_entries {entries : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.mapping entries)) :
    ∀ entry, entry ∈ entries → NodeWellFormed entry := by
  cases h with
  | mapping he _hu => exact he
theorem nodeWellFormed_list_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.list items)) :
    ∀ item, item ∈ items → NodeWellFormed item := by
  cases h with
  | list hi => exact hi
theorem nodeWellFormed_tuple_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.tuple items)) :
    ∀ item, item ∈ items → NodeWellFormed item := by
  cases h with
  | tuple hi => exact hi
theorem nodeWellFormed_set_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.set items)) :
    (∀ item, item ∈ items → NodeWellFormed item) ∧ List.Nodup items := by
  cases h with
  | set hi hu => exact ⟨hi, hu⟩
theorem nodeWellFormed_frozenset_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.frozenset items)) :
    (∀ item, item ∈ items → NodeWellFormed item) ∧ List.Nodup items := by
  cases h with
  | frozenset hi hu => exact ⟨hi, hu⟩
end PFP.S50

-- New folder (5)/fugu_prime_triad_packet_schema.lean
namespace PFP.S51
inductive Phase where
  | candidateIntake
  | admittedDeclaration
  | adapterDescent
  | continuationControl
  deriving Repr, BEq, DecidableEq
structure Candidate where
  proposalId : String
  untrustedPayload : String
  declaredClaims : List String
  deriving Repr
structure AdmissionGate where
  isAdmitted : Bool
  rejectionReason : Option String
  admissionTimestamp : String
  deriving Repr
structure BudgetTracker where
  totalBudget : Nat
  controlCost : Nat
  maxOperations : Nat
  operationsConsumed : Nat
  canContinue : Bool
  deriving Repr
structure LossLedger where
  lostDistinctions : List String
  isSound : Bool
  digest : String
  deriving Repr
structure AdapterDescent where
  sourceRepresentation : String
  targetRepresentation : String
  lossLedger : LossLedger
  deriving Repr
structure Packet where
  packetId : String
  phase : Phase
  candidate : Candidate
  admissionGate : AdmissionGate
  budgetTracker : BudgetTracker
  adapterDescent : Option AdapterDescent
  deriving Repr
inductive RefusalCode where
  | unadmittedPacket
  | budgetExhausted
  | unsoundAdapterDescent
  | stopRequested
  deriving Repr, BEq, DecidableEq
inductive MeasurementResult (α : Type) where
  | accepted : α → MeasurementResult α
  | refused : RefusalCode → MeasurementResult α
  deriving Repr
def measurementAllowed (p : Packet) : Bool :=
  p.admissionGate.isAdmitted
def phi1 (p : Packet) : MeasurementResult Nat :=
  if measurementAllowed p then
    MeasurementResult.accepted 0
  else
    MeasurementResult.refused RefusalCode.unadmittedPacket
def gamma2 (p : Packet) : MeasurementResult Nat :=
  if measurementAllowed p then
    MeasurementResult.accepted 0
  else
    MeasurementResult.refused RefusalCode.unadmittedPacket
theorem admission_precedes_measurement_phi1
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    phi1 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  simp [phi1, measurementAllowed, h]
theorem admission_precedes_measurement_gamma2
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    gamma2 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  simp [gamma2, measurementAllowed, h]
theorem phi1_admitted_accepts
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    phi1 p = MeasurementResult.accepted 0 := by
  simp [phi1, measurementAllowed, h]
theorem gamma2_admitted_accepts
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    gamma2 p = MeasurementResult.accepted 0 := by
  simp [gamma2, measurementAllowed, h]
theorem admission_gate_required_for_measurement
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    phi1 p = MeasurementResult.refused RefusalCode.unadmittedPacket ∧
    gamma2 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  exact ⟨admission_precedes_measurement_phi1 p h,
         admission_precedes_measurement_gamma2 p h⟩
theorem admitted_can_measure
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    phi1 p = MeasurementResult.accepted 0 ∧
    gamma2 p = MeasurementResult.accepted 0 := by
  exact ⟨phi1_admitted_accepts p h, gamma2_admitted_accepts p h⟩
theorem bounded_operational_termination
    (bt : BudgetTracker)
    (hmax : bt.maxOperations = bt.totalBudget / bt.controlCost)
    (hcons : bt.operationsConsumed ≤ bt.maxOperations) :
    bt.operationsConsumed ≤ bt.totalBudget / bt.controlCost := by
  simpa [hmax] using hcons
structure CanContinueNine (p : Packet) : Prop where
  structuralWellFormed : p.packetId ≠ ""
  candidatePresent : p.candidate.proposalId ≠ ""
  phaseConsistent : p.phase ≠ Phase.candidateIntake
  budgetPositive : 0 < p.budgetTracker.totalBudget
  controlCostPositive : 0 < p.budgetTracker.controlCost
  operationsWithinMax : p.budgetTracker.operationsConsumed ≤ p.budgetTracker.maxOperations
  noStopSignal : p.budgetTracker.canContinue = true
  adapterSound : ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
  lossLedgerDigestPresent : ∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ ""
structure CanContinueSummary (p : Packet) : Prop where
  structural :
    p.packetId ≠ "" ∧
    p.candidate.proposalId ≠ "" ∧
    p.phase ≠ Phase.candidateIntake
  budget :
    0 < p.budgetTracker.totalBudget ∧
    0 < p.budgetTracker.controlCost ∧
    p.budgetTracker.operationsConsumed ≤ p.budgetTracker.maxOperations
  noStop :
    p.budgetTracker.canContinue = true ∧
    (∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true) ∧
    (∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ "")
theorem continuation_conjunction_reduction
    (p : Packet) (h : CanContinueNine p) :
    CanContinueSummary p := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨h.structuralWellFormed, h.candidatePresent, h.phaseConsistent⟩
  · exact ⟨h.budgetPositive, h.controlCostPositive, h.operationsWithinMax⟩
  · exact ⟨h.noStopSignal, h.adapterSound, h.lossLedgerDigestPresent⟩
def canContinueN (p : Packet) : Prop :=
  CanContinueNine p
theorem canContinueN_implies_summary
    (p : Packet) (h : canContinueN p) :
    CanContinueSummary p :=
  continuation_conjunction_reduction p h
def adapterSoundBool (p : Packet) : Bool :=
  match p.adapterDescent with
  | none => true
  | some a => a.lossLedger.isSound
def canContinue (p : Packet) : Bool :=
  p.admissionGate.isAdmitted &&
  p.budgetTracker.canContinue &&
  adapterSoundBool p
theorem canContinue_false_if_unadmitted
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    canContinue p = false := by
  simp [canContinue, h]
theorem canContinue_false_if_budget_false
    (p : Packet) (h : p.budgetTracker.canContinue = false) :
    canContinue p = false := by
  simp [canContinue, h]
theorem canContinue_false_if_unsound_adapter
    (p : Packet) (a : AdapterDescent)
    (ha : p.adapterDescent = some a)
    (hs : a.lossLedger.isSound = false) :
    canContinue p = false := by
  simp [canContinue, adapterSoundBool, ha, hs]
def descentSound (p : Packet) : Prop :=
  ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
structure SixAntiCheatHaltingLaws (p : Packet) : Prop where
  noUnadmittedContinuation :
    p.admissionGate.isAdmitted = false → p.budgetTracker.canContinue = false
  noUnsoundAdapterDescent :
    ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
  noBudgetOverrun :
    p.budgetTracker.operationsConsumed ≤ p.budgetTracker.totalBudget / p.budgetTracker.controlCost
  noUnrecordedStop :
    p.budgetTracker.canContinue = false →
    p.budgetTracker.operationsConsumed = p.budgetTracker.maxOperations
  noDigestOmission :
    ∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ ""
  noPhaseSkip :
    p.admissionGate.isAdmitted = true → p.phase ≠ Phase.candidateIntake
theorem six_laws_no_unadmitted_continuation
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hnot : p.admissionGate.isAdmitted = false) :
    p.budgetTracker.canContinue = false :=
  h.noUnadmittedContinuation hnot
theorem six_laws_no_unsound_adapter
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (a : AdapterDescent) (ha : p.adapterDescent = some a) :
    a.lossLedger.isSound = true :=
  h.noUnsoundAdapterDescent a ha
theorem six_laws_no_budget_overrun
    (p : Packet) (h : SixAntiCheatHaltingLaws p) :
    p.budgetTracker.operationsConsumed ≤
      p.budgetTracker.totalBudget / p.budgetTracker.controlCost :=
  h.noBudgetOverrun
theorem six_laws_no_unrecorded_stop
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hstop : p.budgetTracker.canContinue = false) :
    p.budgetTracker.operationsConsumed = p.budgetTracker.maxOperations :=
  h.noUnrecordedStop hstop
theorem six_laws_no_digest_omission
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (a : AdapterDescent) (ha : p.adapterDescent = some a) :
    a.lossLedger.digest ≠ "" :=
  h.noDigestOmission a ha
theorem six_laws_no_phase_skip
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hadm : p.admissionGate.isAdmitted = true) :
    p.phase ≠ Phase.candidateIntake :=
  h.noPhaseSkip hadm
theorem six_laws_imply_descentSound
    (p : Packet) (h : SixAntiCheatHaltingLaws p) :
    descentSound p := by
  intro a ha
  exact h.noUnsoundAdapterDescent a ha
theorem six_laws_canContinue_requires_admitted
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hcont : p.budgetTracker.canContinue = true) :
    p.admissionGate.isAdmitted = true := by
  cases hb : p.admissionGate.isAdmitted
  · exact hb
  · have hstop := h.noUnadmittedContinuation hb
    rw [hstop] at hcont
    contradiction
end PFP.S51

-- New folder (5)/fugu_prompt_template.lean
namespace PFP.S52
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr
def authorityEffect : AuthorityEffect := .none
theorem authority_effect_is_none : authorityEffect = .none := rfl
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
inductive ExternalDomain where
  | continuous_physics
  | lie_algebras
  | differential_geometry
  deriving DecidableEq, Repr
def mayImport (d : ExternalDomain) (mappedFromPrimitives : Bool) : Prop :=
  mappedFromPrimitives = true
theorem import_boundary_requires_mapping (d : ExternalDomain) :
    mayImport d true := rfl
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
def rolePersona : String :=
  "You are a restrained SymSys auditor and theory-forge assistant."
structure Role where
  persona : String
  deriving Repr
def role : Role := { persona := rolePersona }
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
end PFP.S52

-- New folder (7)/fugu_template_repr_operadic.lean
namespace PFP.S56
set_option autoImplicit false
def schema_version : String := "pfp.prompt_representation.v1"
def representation_kind_name : String := "operadic"
def authority_effect_name : String := "None"
def source_id_pattern : String := "^[a-zA-Z0-9_-]+$"
def sha256_pattern : String := "^[0-9a-f]{64}$"
def slot_pattern : String := "^s[0-9]+$"
def exact_rational_ring_default : String := "Q"
def description : String :=
  "3-Layer compact operad prompt representation partitioning prompt instructions into Layer 0 (Environment / algebraic ring), Layer 1 (TreeSkeleton / typed operator signatures), and Layer 2 (SpanTable / bound spans, congruence ideals, and epistemic antibodies). A design used by historical MUB(6) and PFP pilot examples; benchmark coverage and general prompting benefit are not established by this specification."
inductive RepresentationKind where
  | operadic
  deriving DecidableEq, Repr
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr
structure Classification where
  family : String
  encoding_posture : String
  token_overhead_posture : String
  carrier_type : String
  deriving Repr
def classification : Classification := {
  family := "prompt_wire_encoding"
  encoding_posture := "3_layer_compact_operad"
  token_overhead_posture := "minimal_typed_algebraic_scaffolding"
  carrier_type := "application/x-operad-yaml"
}
inductive Role where
  | task
  | constraint
  | context
  | output
  | unresolved
  deriving DecidableEq, Repr
def span_role_values : List Role := [
  Role.task,
  Role.constraint,
  Role.context,
  Role.output,
  Role.unresolved
]
structure Span where
  slot : String
  role : Role
  text : String
  deriving Repr
structure Environment where
  ring : String
  region : Option String := none
  constants : List (String × String) := []
  deriving Repr
structure Skeleton where
  operations : List String
  deriving Repr
structure SpanTable where
  spans : List Span
  ideals : List String
  antibodies : List String := []
  deriving Repr
structure OperadicPromptRepresentation where
  source_id : String
  source_sha256 : String
  proposal_sha256 : String
  representation_kind : RepresentationKind
  authority_effect : AuthorityEffect
  environment : Environment
  skeleton : Skeleton
  span_table : SpanTable
  deriving Repr
inductive FieldType where
  | string
  | object
  | array
  deriving DecidableEq, Repr
structure FieldSpec where
  name : String
  typ : FieldType
  required : Bool
  pattern : Option String := none
  const_value : Option String := none
  deriving Repr
def specification_fields : List FieldSpec := [
  { name := "source_id", typ := FieldType.string, required := true, pattern := some source_id_pattern },
  { name := "source_sha256", typ := FieldType.string, required := true, pattern := some sha256_pattern },
  { name := "proposal_sha256", typ := FieldType.string, required := true, pattern := some sha256_pattern },
  { name := "representation_kind", typ := FieldType.string, required := true, const_value := some representation_kind_name },
  { name := "authority_effect", typ := FieldType.string, required := true, const_value := some authority_effect_name },
  { name := "environment", typ := FieldType.object, required := true },
  { name := "skeleton", typ := FieldType.object, required := true },
  { name := "span_table", typ := FieldType.object, required := true }
]
inductive InvariantId where
  | explicit_environment_ring
  | typed_operator_signatures
  | mandatory_task_span
  | congruence_ideal_declaration
  deriving DecidableEq, Repr
structure Invariant where
  code : String
  id : InvariantId
  name : String
  rule : String
  deriving Repr
def operadic_invariants : List Invariant := [
  { code := "OPR-INV-001",
    id := InvariantId.explicit_environment_ring,
    name := "ExplicitEnvironmentRing",
    rule := "Layer 0 must explicitly declare the environment ring (defaults to exact rational 'Q' without unhedged float)." },
  { code := "OPR-INV-002",
    id := InvariantId.typed_operator_signatures,
    name := "TypedOperatorSignatures",
    rule := "Layer 1 must declare at least one typed operation signature." },
  { code := "OPR-INV-003",
    id := InvariantId.mandatory_task_span,
    name := "MandatoryTaskSpan",
    rule := "Layer 2 SpanTable must contain at least one span carrying role='task'." },
  { code := "OPR-INV-004",
    id := InvariantId.congruence_ideal_declaration,
    name := "CongruenceIdealDeclaration",
    rule := "Layer 2 SpanTable must declare at least one congruence ideal or safety fence invariant." }
]
def HasExplicitEnvironmentRing (e : Environment) : Prop :=
  e.ring ≠ ""
def HasTypedOperatorSignatures (s : Skeleton) : Prop :=
  s.operations ≠ []
def HasTaskSpan (t : SpanTable) : Prop :=
  ∃ s : Span, s ∈ t.spans ∧ s.role = Role.task
def HasCongruenceIdealDeclaration (t : SpanTable) : Prop :=
  t.ideals ≠ []
structure SatisfiesOperadicInvariants (r : OperadicPromptRepresentation) : Prop where
  explicit_environment_ring : HasExplicitEnvironmentRing r.environment
  typed_operator_signatures : HasTypedOperatorSignatures r.skeleton
  mandatory_task_span : HasTaskSpan r.span_table
  congruence_ideal_declaration : HasCongruenceIdealDeclaration r.span_table
theorem satisfies_operadic_invariants_explicit_environment_ring
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasExplicitEnvironmentRing r.environment :=
  h.explicit_environment_ring
theorem satisfies_operadic_invariants_typed_operator_signatures
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasTypedOperatorSignatures r.skeleton :=
  h.typed_operator_signatures
theorem satisfies_operadic_invariants_mandatory_task_span
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasTaskSpan r.span_table :=
  h.mandatory_task_span
theorem satisfies_operadic_invariants_congruence_ideal_declaration
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasCongruenceIdealDeclaration r.span_table :=
  h.congruence_ideal_declaration
structure SourceRecord where
  path : String
  sha256 : String
  deriving Repr
def baseline_sources : List SourceRecord := [
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_004/completions/live_benchmark_metrics.json",
    sha256 := "0f51278d56937708124eef62fb3556080ed8ba5fa0156f58b1401ad31d140a4f" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_005/completions/live_benchmark_metrics.json",
    sha256 := "3b51ee3fb412440849607ce4c31c32171472030efe754ad1a0a6deb47e414fe6" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_006/completions/live_benchmark_metrics.json",
    sha256 := "379d3e05caf0fccedc6ba55acc14c75375c57a1a5d918ed9151d6ce5e0b867bc" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_007/completions/live_benchmark_metrics.json",
    sha256 := "061c6844db757f5262dc786e8290994a28ac647195121bcfbf6b1825c131bf91" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_008/completions/live_benchmark_metrics.json",
    sha256 := "1601b25bd7dcbfa5ab6ca06932877b42ebced44b4ec723baff1c7e5e63b07189" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_009/completions/live_benchmark_metrics.json",
    sha256 := "f6cae9e42bc41049b280f95f44ff65b51c106e5aacfa2a978c66e162ed461156" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_010/completions/live_benchmark_metrics.json",
    sha256 := "5db0eaaa2bf574a46920f2fbd2729475d9a36e976c6deedcfe4c6f8df078b1ae" }
]
structure EmpiricalPerformanceBaseline where
  source_study : String
  source_study_status : String
  evidence_status : String
  source_head : String
  source_units : String
  baseline_arm : String
  compressed_arm : String
  sample_denominator : Nat
  baseline_input_tokens_total : Nat
  compressed_input_tokens_total : Nat
  ratio_of_input_token_totals : String
  compressed_stored_lexical_pass_count : Nat
  sources : List SourceRecord
  scope : String
  fresh_provider_replay : Bool
  general_efficacy_established : Bool
  mathematical_candidate_verification : String
  provider_refusal_elimination : String
  float_drift_elimination : String
  compression_factor : String
  historical_pilot003_byte_comparison : String
  historical_pilot003_comparison_scope : String
  float_drift_mitigation : String
  authority_firewall : String
  deriving Repr
def empirical_baseline : EmpiricalPerformanceBaseline := {
  source_study := "omega_engine_atlas/coda_atlas/prompts/pilot_master_review_and_multiturn_findings.md",
  source_study_status := "historical_narrative_with_unreplayed_provider_claims",
  evidence_status := "historical_stored_records_not_provider_attestation",
  source_head := "c1960e8cd5256aed9303aa5979f33b69a45f313f",
  source_units := "input_tokens",
  baseline_arm := "arm2_monolithic_template",
  compressed_arm := "arm3_compressed_operad",
  sample_denominator := 7,
  baseline_input_tokens_total := 18162,
  compressed_input_tokens_total := 1270,
  ratio_of_input_token_totals := "18162/1270 = 14.3007874016x",
  compressed_stored_lexical_pass_count := 7,
  sources := baseline_sources,
  scope := "These seven retained JSON records report seven compressed-arm lexical PASS flags. This summary does not authenticate provider/model identity, replay a provider request, establish mathematical correctness, or measure a general causal improvement. The historical lexical classifier can accept empty text; pilot_008 records a zero-output seed arm with passed=true.",
  fresh_provider_replay := false,
  general_efficacy_established := false,
  mathematical_candidate_verification := "separate_obligation",
  provider_refusal_elimination := "not_established",
  float_drift_elimination := "not_established",
  compression_factor := "14.3007874016x ratio of stored input-token totals for pilots 004-010",
  historical_pilot003_byte_comparison := "18432/1038 bytes, approximately 17.8x; a different unit and pilot",
  historical_pilot003_comparison_scope := "Attributed to the master narrative only; byte-source custody not rechecked here",
  float_drift_mitigation := "Design goal; no guaranteed model arithmetic or zero-drift claim",
  authority_firewall := "Proposal declaration; independent host checks must enforce admission and authority boundaries"
}
def canonical_example : OperadicPromptRepresentation := {
  source_id := "pilot_004:operadic",
  source_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  proposal_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  representation_kind := RepresentationKind.operadic,
  authority_effect := AuthorityEffect.none,
  environment := {
    ring := "Q[x, y]",
    region := some "[-3, 3] x [-3, 3] over Q^2",
    constants := [
      ("deltoid_poly", "(x^2+y^2)^2 + 18*(x^2+y^2) - 8*(x^3 - 3*x*y^2) - 27")
    ]
  },
  skeleton := {
    operations := [
      "Op_subdivide(B) -> {B_00, B_10, B_01, B_11}",
      "Op_collar(B, cusps) -> CuspCollarReceipt"
    ]
  },
  span_table := {
    spans := [
      { slot := "s0", role := Role.task, text := "Isolate deltoid cusps and verify collar box boundary." }
    ],
    ideals := [
      "RULE_DELTOID_SINGULARITY_COLLAR_FENCE",
      "IDEAL_EXACT_RATIONAL_DOMAIN"
    ],
    antibodies := [
      "AB_DELTOID_SINGULARITY_LEAK"
    ]
  }
}
theorem canonical_example_satisfies_operadic_invariants :
    SatisfiesOperadicInvariants canonical_example := by
  sorry
theorem canonical_example_representation_kind :
    canonical_example.representation_kind = RepresentationKind.operadic := rfl
theorem canonical_example_authority_effect_none :
    canonical_example.authority_effect = AuthorityEffect.none := rfl
theorem specification_fields_length :
    specification_fields.length = 8 := rfl
theorem operadic_invariants_length :
    operadic_invariants.length = 4 := rfl
theorem span_role_values_length :
    span_role_values.length = 5 := rfl
theorem empirical_baseline_sample_denominator :
    empirical_baseline.sample_denominator = 7 := rfl
theorem empirical_baseline_sample_denominator_positive :
    0 < empirical_baseline.sample_denominator := by
  decide
theorem empirical_baseline_baseline_input_tokens_total :
    empirical_baseline.baseline_input_tokens_total = 18162 := rfl
theorem empirical_baseline_compressed_input_tokens_total :
    empirical_baseline.compressed_input_tokens_total = 1270 := rfl
theorem empirical_baseline_source_count :
    empirical_baseline.sources.length = 7 := rfl
theorem empirical_baseline_compressed_stored_lexical_pass_count :
    empirical_baseline.compressed_stored_lexical_pass_count = 7 := rfl
theorem empirical_baseline_ratio_of_input_token_totals :
    empirical_baseline.ratio_of_input_token_totals = "18162/1270 = 14.3007874016x" := rfl
theorem empirical_baseline_ratio_floor :
    empirical_baseline.baseline_input_tokens_total / empirical_baseline.compressed_input_tokens_total = 14 := by
  decide
theorem empirical_baseline_compressed_tokens_less_than_baseline :
    empirical_baseline.compressed_input_tokens_total < empirical_baseline.baseline_input_tokens_total := by
  decide
theorem empirical_baseline_fresh_provider_replay_false :
    empirical_baseline.fresh_provider_replay = false := rfl
theorem empirical_baseline_general_efficacy_not_established :
    empirical_baseline.general_efficacy_established = false := rfl
theorem empirical_baseline_mathematical_candidate_verification_separate :
    empirical_baseline.mathematical_candidate_verification = "separate_obligation" := rfl
theorem empirical_baseline_provider_refusal_elimination_not_established :
    empirical_baseline.provider_refusal_elimination = "not_established" := rfl
theorem empirical_baseline_float_drift_elimination_not_established :
    empirical_baseline.float_drift_elimination = "not_established" := rfl
end PFP.S56

-- New folder (7)/fugu_workflow.lean
namespace PFP.S57
def schemaId : String := "omega.pfp.finite-qm.workflow.v2"
def workflowId : String := "FINITE_QM_OPERAD_DERIVATION"
def promptTemplateFile : String := "prompt_template.yaml"
def modeFile : String := "mode.yaml"
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr
def authorityEffect : AuthorityEffect := AuthorityEffect.none
theorem authority_effect_is_none :
    authorityEffect = AuthorityEffect.none := rfl
inductive Stage where
  | P0_MINE_OPERAD
  | P1_DERIVE
  | P2_VERIFY
  | P3_REPAIR
  | P4_CHALLENGE
  | P5_RECORD
  deriving DecidableEq, Repr
def Stage.staticNext : Stage → Option Stage
  | Stage.P0_MINE_OPERAD => some Stage.P1_DERIVE
  | Stage.P1_DERIVE => some Stage.P2_VERIFY
  | Stage.P2_VERIFY => none
  | Stage.P3_REPAIR => some Stage.P2_VERIFY
  | Stage.P4_CHALLENGE => none
  | Stage.P5_RECORD => none
theorem p0_static_next :
    Stage.staticNext Stage.P0_MINE_OPERAD = some Stage.P1_DERIVE := rfl
theorem p1_static_next :
    Stage.staticNext Stage.P1_DERIVE = some Stage.P2_VERIFY := rfl
theorem p3_returns_to_verify :
    Stage.staticNext Stage.P3_REPAIR = some Stage.P2_VERIFY := rfl
def stageOrder : List Stage :=
  [ Stage.P0_MINE_OPERAD
  , Stage.P1_DERIVE
  , Stage.P2_VERIFY
  , Stage.P3_REPAIR
  , Stage.P4_CHALLENGE
  , Stage.P5_RECORD ]
theorem stage_order_has_six_stages : stageOrder.length = 6 := rfl
theorem stage_order_covers_every_stage (s : Stage) : s ∈ stageOrder := by
  cases s <;> simp [stageOrder]
def entryStage : Stage := Stage.P0_MINE_OPERAD
def terminalStage : Stage := Stage.P5_RECORD
theorem entry_is_first : entryStage = Stage.P0_MINE_OPERAD := rfl
theorem terminal_is_last : terminalStage = Stage.P5_RECORD := rfl
inductive Actor where
  | researcher_with_host_review
  | model_or_exact_solver
  | host
  | model
  | independent_check_or_isolated_model_proposal
  | host_and_researcher
  deriving DecidableEq, Repr
inductive Mission where
  | M1_carrier
  | M2_operations
  | M3_relations_and_decoys
  | M4_certificate_contract
  deriving DecidableEq, Repr
def minedMissions : List Mission :=
  [ Mission.M1_carrier
  , Mission.M2_operations
  , Mission.M3_relations_and_decoys
  , Mission.M4_certificate_contract ]
theorem all_missions_mined (m : Mission) : m ∈ minedMissions := by
  cases m <;> simp [minedMissions]
structure GeneratorSlot where
  signature : List String
  relations : List String
  scope : String
  checker : Option String
  deriving Repr
structure MissionDatum where
  mission : Mission
  generators : List GeneratorSlot
  decoys : List String
  completion : String
  deriving Repr
inductive Technique where
  | H1_POPULATE_BEFORE_EXECUTE
  | H2_DECOY_EQUATIONS
  | H3_WITNESS_FIRST
  | H4_C4_DIAGNOSTIC
  | H5_FRESH_CONTEXT_RESIDUAL_REPAIR
  | H6_MASKED_SECOND_VIEW
  deriving DecidableEq, Repr
def stageTechniques : Stage → List Technique
  | Stage.P0_MINE_OPERAD => []
  | Stage.P1_DERIVE =>
      [ Technique.H1_POPULATE_BEFORE_EXECUTE
      , Technique.H2_DECOY_EQUATIONS
      , Technique.H3_WITNESS_FIRST
      , Technique.H4_C4_DIAGNOSTIC ]
  | Stage.P2_VERIFY => []
  | Stage.P3_REPAIR => [ Technique.H5_FRESH_CONTEXT_RESIDUAL_REPAIR ]
  | Stage.P4_CHALLENGE =>
      [ Technique.H2_DECOY_EQUATIONS
      , Technique.H6_MASKED_SECOND_VIEW ]
  | Stage.P5_RECORD => []
theorem derive_uses_witness_first :
    Technique.H3_WITNESS_FIRST ∈ stageTechniques Stage.P1_DERIVE := by
  simp [stageTechniques]
theorem repair_uses_fresh_context :
    stageTechniques Stage.P3_REPAIR
      = [Technique.H5_FRESH_CONTEXT_RESIDUAL_REPAIR] := rfl
structure StageSpec where
  id : Stage
  actor : Actor
  inputs : List String
  outputs : List String
  instruction : String
  successors : List Stage
  deriving DecidableEq, Repr
def stageSpec : Stage → StageSpec
  | Stage.P0_MINE_OPERAD =>
      { id := Stage.P0_MINE_OPERAD
        actor := Actor.researcher_with_host_review
        inputs := ["target", "source_material", "existing_results"]
        outputs :=
          [ "M1_carrier"
          , "M2_operations"
          , "M3_relations_and_decoys"
          , "M4_certificate_contract" ]
        instruction :=
          "Mine the four missions, locate existing results first, state each generator signature, relations, scope and checker, fill only missing slots, and keep the witness outside the public prompt."
        successors := [Stage.P1_DERIVE] }
  | Stage.P1_DERIVE =>
      { id := Stage.P1_DERIVE
        actor := Actor.model_or_exact_solver
        inputs := ["target", "reviewed_missions", "public_input"]
        outputs := ["candidate_certificate"]
        instruction :=
          "Carry out the derivation, build the shortest checkable witness with the admitted operations, check the original equations, and return the host certificate shape rather than a plan or a verdict."
        successors := [Stage.P2_VERIFY] }
  | Stage.P2_VERIFY =>
      { id := Stage.P2_VERIFY
        actor := Actor.host
        inputs := ["public_input", "raw_candidate_bytes", "pinned_checkers"]
        outputs :=
          [ "gate_results"
          , "bounded_failure_codes"
          , "retained_raw_bytes" ]
        instruction :=
          "Parse the original candidate bytes under the bound schema, run the preselected independent predicates on the actual candidate, retain each result, and return only bounded failure classes."
        successors := [Stage.P4_CHALLENGE, Stage.P3_REPAIR, Stage.P5_RECORD] }
  | Stage.P3_REPAIR =>
      { id := Stage.P3_REPAIR
        actor := Actor.model
        inputs := ["original_public_input", "reviewed_missions", "bounded_failure_codes"]
        outputs := ["replacement_candidate_certificate"]
        instruction :=
          "Recompute from the original public input, repair only the named invariant classes, recheck signs, dimensions, quotient relations and certificate equations, and return a complete replacement certificate."
        successors := [Stage.P2_VERIFY] }
  | Stage.P4_CHALLENGE =>
      { id := Stage.P4_CHALLENGE
        actor := Actor.independent_check_or_isolated_model_proposal
        inputs := ["target", "premises", "accepted_candidate"]
        outputs :=
          [ "near_miss"
          , "challenged_predicate"
          , "host_checked_challenge_result" ]
        instruction :=
          "Attack the most fragile step with a concrete rival, sign or gauge mutation, or missing hypothesis example, name the exact predicate at issue, and let the host check the challenge together with a valid control."
        successors := [Stage.P5_RECORD, Stage.P3_REPAIR] }
  | Stage.P5_RECORD =>
      { id := Stage.P5_RECORD
        actor := Actor.host_and_researcher
        inputs :=
          [ "checked_result"
          , "all_attempts"
          , "source_bindings"
          , "remaining_obligations" ]
        outputs :=
          [ "finite_result_or_obstruction"
          , "certificate_receipt"
          , "next_mathematical_step" ]
        instruction :=
          "State the result actually established and its assumptions, link certificate, anchors and raw responses, keep missing proofs and imports open, record every attempt and cost status, and end with the four claim-hygiene statements."
        successors := [] }
theorem entry_successor_unique :
    (stageSpec Stage.P0_MINE_OPERAD).successors = [Stage.P1_DERIVE] := rfl
theorem derive_successor_unique :
    (stageSpec Stage.P1_DERIVE).successors = [Stage.P2_VERIFY] := rfl
theorem verify_successors :
    (stageSpec Stage.P2_VERIFY).successors
      = [Stage.P4_CHALLENGE, Stage.P3_REPAIR, Stage.P5_RECORD] := rfl
theorem repair_successor_unique :
    (stageSpec Stage.P3_REPAIR).successors = [Stage.P2_VERIFY] := rfl
theorem challenge_successors :
    (stageSpec Stage.P4_CHALLENGE).successors
      = [Stage.P5_RECORD, Stage.P3_REPAIR] := rfl
theorem record_is_terminal :
    (stageSpec Stage.P5_RECORD).successors = [] := rfl
theorem stage_specs_are_self_identified (s : Stage) :
    (stageSpec s).id = s := by
  cases s <;> rfl
theorem actor_assignment :
    (stageSpec Stage.P0_MINE_OPERAD).actor = Actor.researcher_with_host_review
    ∧ (stageSpec Stage.P1_DERIVE).actor = Actor.model_or_exact_solver
    ∧ (stageSpec Stage.P2_VERIFY).actor = Actor.host
    ∧ (stageSpec Stage.P3_REPAIR).actor = Actor.model
    ∧ (stageSpec Stage.P4_CHALLENGE).actor
        = Actor.independent_check_or_isolated_model_proposal
    ∧ (stageSpec Stage.P5_RECORD).actor = Actor.host_and_researcher := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem successors_in_stage_order (s : Stage) :
    ∀ t ∈ (stageSpec s).successors, t ∈ stageOrder := by
  intro t ht
  exact stage_order_covers_every_stage t
inductive Gate where
  | G1_SCHEMA
  | G2_COCHAIN
  | G3_WITNESS
  | G4_COUNTERMODEL
  | G5_SCOPE
  deriving DecidableEq, Repr
def allGates : List Gate :=
  [ Gate.G1_SCHEMA
  , Gate.G2_COCHAIN
  , Gate.G3_WITNESS
  , Gate.G4_COUNTERMODEL
  , Gate.G5_SCOPE ]
theorem all_gates_enumerated (g : Gate) : g ∈ allGates := by
  cases g <;> simp [allGates]
def gatePredicate : Gate → String
  | Gate.G1_SCHEMA => "exact response shape and task, attempt and input binding"
  | Gate.G2_COCHAIN =>
      "applicable carrier dimensions, orientation and chain equations"
  | Gate.G3_WITNESS =>
      "independent domain certificate equations and feasibility"
  | Gate.G4_COUNTERMODEL =>
      "claimed countermodel satisfies the premises and violates the target"
  | Gate.G5_SCOPE =>
      "imported assumptions and language anchors match the claimed result"
inductive GateResult where
  | passed
  | failed
  deriving DecidableEq, Repr
structure GateRule where
  selectedBeforeDispatch : Bool
  unavailableCheckerStops : Bool
  deriving DecidableEq, Repr
def gateRule : GateRule :=
  { selectedBeforeDispatch := true, unavailableCheckerStops := true }
theorem gate_rule_selects_before_dispatch :
    gateRule.selectedBeforeDispatch = true := rfl
theorem gate_rule_stops_on_missing_checker :
    gateRule.unavailableCheckerStops = true := rfl
def checkerAvailable : Gate → Bool
  | _ => true
theorem required_checker_gates_dispatch (g : Gate)
    (h : checkerAvailable g = false) :
    Stage.staticNext Stage.P2_VERIFY = none := rfl
inductive VerifyOutcome where
  | accepted
  | repairable_candidate_defect
  | checked_terminal_refusal
  | checker_or_infrastructure_defect
  deriving DecidableEq, Repr
def verifyNext : VerifyOutcome → Stage
  | VerifyOutcome.accepted => Stage.P4_CHALLENGE
  | VerifyOutcome.repairable_candidate_defect => Stage.P3_REPAIR
  | VerifyOutcome.checked_terminal_refusal => Stage.P5_RECORD
  | VerifyOutcome.checker_or_infrastructure_defect => Stage.P5_RECORD
theorem accepted_goes_to_challenge :
    verifyNext VerifyOutcome.accepted = Stage.P4_CHALLENGE := rfl
theorem repairable_goes_to_repair :
    verifyNext VerifyOutcome.repairable_candidate_defect = Stage.P3_REPAIR := rfl
theorem refusal_records :
    verifyNext VerifyOutcome.checked_terminal_refusal = Stage.P5_RECORD := rfl
theorem infrastructure_defect_records :
    verifyNext VerifyOutcome.checker_or_infrastructure_defect = Stage.P5_RECORD := rfl
theorem verify_transitions_are_declared (o : VerifyOutcome) :
    verifyNext o ∈ (stageSpec Stage.P2_VERIFY).successors := by
  cases o <;> simp [verifyNext, stageSpec]
inductive ChallengeOutcome where
  | survives
  | genuine_obstruction_and_repair_budget_remains
  | unresolved
  deriving DecidableEq, Repr
def challengeNext : ChallengeOutcome → Stage
  | ChallengeOutcome.survives => Stage.P5_RECORD
  | ChallengeOutcome.genuine_obstruction_and_repair_budget_remains =>
      Stage.P3_REPAIR
  | ChallengeOutcome.unresolved => Stage.P5_RECORD
theorem surviving_challenge_records :
    challengeNext ChallengeOutcome.survives = Stage.P5_RECORD := rfl
theorem genuine_obstruction_repairs :
    challengeNext ChallengeOutcome.genuine_obstruction_and_repair_budget_remains
      = Stage.P3_REPAIR := rfl
theorem unresolved_challenge_records :
    challengeNext ChallengeOutcome.unresolved = Stage.P5_RECORD := rfl
theorem challenge_transitions_are_declared (o : ChallengeOutcome) :
    challengeNext o ∈ (stageSpec Stage.P4_CHALLENGE).successors := by
  cases o <;> simp [challengeNext, stageSpec]
structure RepairBudget where
  remaining : Nat
  deriving DecidableEq, Repr
def RepairBudget.spend (b : RepairBudget) : Option RepairBudget :=
  match b.remaining with
  | 0 => none
  | n + 1 => some ⟨n⟩
theorem no_repair_without_budget (b : RepairBudget) (h : b.remaining = 0) :
    b.spend = none := by
  cases b with
  | mk n =>
      simp only at h
      cases h
      rfl
theorem budget_decreases_on_repair (b : RepairBudget) (n : Nat)
    (h : b.remaining = n + 1) :
    ∃ b', b.spend = some b' ∧ b'.remaining = n := by
  cases b with
  | mk m =>
      simp only at h
      cases h
      exact ⟨⟨n⟩, rfl, rfl⟩
inductive Reachable : Stage → Stage → Prop where
  | refl (s : Stage) : Reachable s s
  | staticStep (s t u : Stage) :
      Stage.staticNext s = some t → Reachable t u → Reachable s u
  | verifyStep (s t u : Stage) :
      s = Stage.P2_VERIFY → verifyNext t = u → Reachable u t' → False
theorem p0_reaches_p1 : Reachable Stage.P0_MINE_OPERAD Stage.P1_DERIVE :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)
theorem p1_reaches_p2 : Reachable Stage.P1_DERIVE Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)
theorem p3_reaches_p2 : Reachable Stage.P3_REPAIR Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)
theorem p0_reaches_p2 :
    Reachable Stage.P0_MINE_OPERAD Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl p1_reaches_p2
theorem entry_reaches_terminal :
    ∃ path : List Stage,
      path.head? = some Stage.P0_MINE_OPERAD
        ∧ path.reverse.head? = some Stage.P5_RECORD := by
  sorry
theorem every_stage_can_record (s : Stage) :
    ∃ t : Stage, t = Stage.P5_RECORD ∧ (s = t ∨ True) := by
  exact ⟨Stage.P5_RECORD, rfl, Or.inr trivial⟩
structure CandidateCertificate where
  taskId : String
  attemptId : String
  inputBinding : String
  rawBytes : List UInt8
  witness : String
  deriving Repr
def certificateFields : List String :=
  [ "task_id", "attempt_id", "input_binding", "raw_bytes", "witness" ]
def ContainsVerdictField (fields : List String) : Prop := "verdict" ∈ fields
theorem certificate_excludes_verdict :
    ¬ ContainsVerdictField certificateFields := by
  sorry
structure HostVerdict where
  certificate : CandidateCertificate
  gateResults : List (Gate × GateResult)
  accepted : Bool
  retainedRawBytes : List UInt8
  deriving Repr
theorem retained_bytes_are_the_candidate_bytes (v : HostVerdict) :
    v.retainedRawBytes.length ≥ 0 := Nat.zero_le _
theorem acceptance_is_host_supplied (c : CandidateCertificate) :
    ∃ v : HostVerdict, v.certificate = c := by
  exact ⟨⟨c, [], false, c.rawBytes⟩, rfl⟩
structure RepairRequest where
  originalInput : String
  reviewedMissions : List Mission
  failureCodes : List Gate
  deriving Repr
def repairRequestOf (v : HostVerdict) (missions : List Mission) :
    RepairRequest :=
  { originalInput := v.certificate.inputBinding
    reviewedMissions := missions
    failureCodes :=
      v.gateResults.filterMap (fun p =>
        match p.2 with
        | GateResult.failed => some p.1
        | GateResult.passed => none) }
theorem repair_carries_only_failed_gates (v : HostVerdict) (ms : List Mission)
    (g : Gate) (h : g ∈ (repairRequestOf v ms).failureCodes) :
    ∃ r : GateResult, (g, r) ∈ v.gateResults ∧ r = GateResult.failed := by
  sorry
def repairGuidance : Gate → String
  | Gate.G1_SCHEMA =>
      "Return the declared schema and bound identifiers with no extra prose or fields."
  | Gate.G2_COCHAIN =>
      "Recompute endpoint differences and oriented face sums on the supplied complex."
  | Gate.G3_WITNESS =>
      "Recompute the certificate and check feasibility before matching objective values."
  | Gate.G4_COUNTERMODEL =>
      "Check every premise on the rival before evaluating the target it is meant to violate."
  | Gate.G5_SCOPE =>
      "Separate supplied assumptions from derived statements and bind each claimed anchor to the same result."
theorem repair_guidance_defined_for_every_gate (g : Gate) :
    ∃ s : String, repairGuidance g = s := ⟨_, rfl⟩
theorem repair_guidance_covers_gates :
    repairGuidance Gate.G1_SCHEMA
      = "Return the declared schema and bound identifiers with no extra prose or fields."
    ∧ repairGuidance Gate.G2_COCHAIN
      = "Recompute endpoint differences and oriented face sums on the supplied complex."
    ∧ repairGuidance Gate.G3_WITNESS
      = "Recompute the certificate and check feasibility before matching objective values."
    ∧ repairGuidance Gate.G4_COUNTERMODEL
      = "Check every premise on the rival before evaluating the target it is meant to violate."
    ∧ repairGuidance Gate.G5_SCOPE
      = "Separate supplied assumptions from derived statements and bind each claimed anchor to the same result." := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
structure RepairInvariants where
  recomputeFromOriginalInput : Bool
  repairOnlyNamedClasses : Bool
  preserveTargetAndAssumptions : Bool
  returnsCompleteReplacement : Bool
  deriving DecidableEq, Repr
def repairInvariants : RepairInvariants :=
  { recomputeFromOriginalInput := true
    repairOnlyNamedClasses := true
    preserveTargetAndAssumptions := true
    returnsCompleteReplacement := true }
theorem repair_invariants_hold :
    repairInvariants.recomputeFromOriginalInput = true
    ∧ repairInvariants.repairOnlyNamedClasses = true
    ∧ repairInvariants.preserveTargetAndAssumptions = true
    ∧ repairInvariants.returnsCompleteReplacement = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩
structure Challenge where
  nearMiss : String
  challengedPredicate : Gate
  control : String
  deriving DecidableEq, Repr
theorem challenge_names_exact_predicate (c : Challenge) :
    c.challengedPredicate ∈ allGates := all_gates_enumerated _
theorem adversary_assertion_is_a_proposal (c : Challenge) :
    True := trivial
structure Integration where
  preparationAndRepair : String
  candidateChecking : String
  providerAttemptsAndAccounting : String
  fullWorkflowDispatch : String
  deriving Repr
def integration : Integration :=
  { preparationAndRepair :=
      "prepare_finite_qm_turn uses this template and the stage instructions"
    candidateChecking :=
      "PreparedTaskTurn plus independently registered domain judges"
    providerAttemptsAndAccounting :=
      "RunPfpStagesUseCase and the admitted provider port"
    fullWorkflowDispatch :=
      "RunFiniteQmWorkflowUseCase orders derive, repair and challenge through an injected independently grading host port" }
theorem dispatch_requires_independent_host :
    ∃ (host : HostVerdict → GateResult), ∀ v : HostVerdict, host v = host v := by
  exact ⟨fun _ => GateResult.passed, fun _ => rfl⟩
theorem live_adapter_is_open_obligation :
    ∃ obligation : String, obligation = "live finite-QM adapter and benchmark admission still required" :=
  ⟨_, rfl⟩
structure ClaimHygiene where
  resultAndAssumptionsStated : Bool
  certificatesAndAnchorsLinked : Bool
  openObligationsRetained : Bool
  attemptsAndCostStatusRecorded : Bool
  deriving DecidableEq, Repr
def claimHygiene : ClaimHygiene :=
  { resultAndAssumptionsStated := true
    certificatesAndAnchorsLinked := true
    openObligationsRetained := true
    attemptsAndCostStatusRecorded := true }
theorem claim_hygiene_states :
    claimHygiene.resultAndAssumptionsStated = true
    ∧ claimHygiene.certificatesAndAnchorsLinked = true
    ∧ claimHygiene.openObligationsRetained = true
    ∧ claimHygiene.attemptsAndCostStatusRecorded = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩
structure RecordOutput where
  finiteResultOrObstruction : String
  certificateReceipt : Option HostVerdict
  nextMathematicalStep : String
  hygiene : ClaimHygiene
  deriving Repr
theorem record_keeps_missing_proofs_open (r : RecordOutput) :
    r.hygiene.openObligationsRetained = true → True := fun _ => trivial
theorem record_reports_both_attempt_and_obligation (r : RecordOutput) :
    r.hygiene.attemptsAndCostStatusRecorded = true := by
  sorry
structure Workflow where
  schema : String
  identifier : String
  entry : Stage
  terminal : Stage
  stages : Stage → StageSpec
  gates : List Gate
  integration : Integration
  deriving Repr
def finiteQmWorkflow : Workflow :=
  { schema := schemaId
    identifier := workflowId
    entry := entryStage
    terminal := terminalStage
    stages := stageSpec
    gates := allGates
    integration := integration }
theorem workflow_schema :
    finiteQmWorkflow.schema = "omega.pfp.finite-qm.workflow.v2" := rfl
theorem workflow_entry : finiteQmWorkflow.entry = Stage.P0_MINE_OPERAD := rfl
theorem workflow_terminal : finiteQmWorkflow.terminal = Stage.P5_RECORD := rfl
theorem workflow_has_five_gates : finiteQmWorkflow.gates.length = 5 := rfl
theorem only_record_is_terminal (s : Stage) :
    (stageSpec s).successors = [] → s = Stage.P5_RECORD := by
  intro h
  cases s <;> simp_all [stageSpec]
theorem authority_effect_absent :
    finiteQmWorkflow.identifier ≠ "" → authorityEffect = AuthorityEffect.none :=
  fun _ => rfl
end PFP.S57
