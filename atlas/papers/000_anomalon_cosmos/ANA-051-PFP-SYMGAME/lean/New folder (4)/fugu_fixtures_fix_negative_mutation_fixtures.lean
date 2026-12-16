namespace PFP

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

end PFP
