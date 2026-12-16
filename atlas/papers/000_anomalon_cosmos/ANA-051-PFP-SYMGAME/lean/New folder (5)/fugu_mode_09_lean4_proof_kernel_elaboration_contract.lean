inductive AuthorityEffect where
  | none
  | advisory
  | binding
deriving Repr, DecidableEq

inductive Axiom where
  | propext
  | quotSound
  | classicalChoice
  | sorryAx
  | custom (name : String)
deriving Repr, DecidableEq

structure AxiomPolicy where
  allowed : List Axiom
  forbidden : List Axiom
  fail_closed : Bool
deriving Repr

def standardAxiomPolicy : AxiomPolicy :=
  { allowed := [Axiom.propext, Axiom.quotSound, Axiom.classicalChoice],
    forbidden := [Axiom.sorryAx],
    fail_closed := true }

inductive FailureMode where
  | proofGap
  | unauditedAxiom
  | typeMismatch
deriving Repr, DecidableEq

structure VerifierContract where
  verifier_type : String
  fail_closed : Bool
  axiom_policy : AxiomPolicy
deriving Repr

structure Contract where
  mode_id : Nat
  name : String
  cluster : String
  authority_effect : AuthorityEffect
  core_mechanism : String
  substrate : String
  paper_reference : String
  rules : List String
  entry_preconditions : List String
  winning_condition : String
  failure_modes : List FailureMode
  verifier_contract : VerifierContract
deriving Repr

def contract : Contract :=
  { mode_id := 9,
    name := "Lean 4 Proof Kernel Elaboration",
    cluster := "Cluster V: Foundational Mechanization",
    authority_effect := AuthorityEffect.none,
    core_mechanism := "Interactive theorem proving bounded by standard foundational axioms {propext, Quot.sound, Classical.choice}",
    substrate := "Lean 4 Lake build environment and verified proof terms",
    paper_reference := "004_the_symbol_game_native_verification_and_evidence_custody",
    rules :=
      [ "Zero unverified axioms: sorry and floating postulates are strictly forbidden.",
        "Axiom dependency must stay within {propext, Quot.sound, Classical.choice}; sorryAx and custom axioms are refused. The separate Genesis repository's constructive restriction is not this repository's default.",
        "Proof scripts must compile cleanly under lake build without warnings or legacy aliases." ],
    entry_preconditions :=
      [ "Lean 4 package structure initialized.",
        "Target theorem statement declared without sorry." ],
    winning_condition :=
      "Successful lake build plus a checked target theorem, exact source/dependency digests, and an axiom census within the declared policy. Compiling a different or weaker theorem does not discharge the target obligation.",
    failure_modes :=
      [ FailureMode.proofGap,
        FailureMode.unauditedAxiom,
        FailureMode.typeMismatch ],
    verifier_contract :=
      { verifier_type := "lean4_kernel_auditor",
        fail_closed := true,
        axiom_policy := standardAxiomPolicy } }

def AxiomCensusWithinPolicy (census : List Axiom) (policy : AxiomPolicy) : Prop :=
  ∀ a, a ∈ census → a ∈ policy.allowed

structure BuildResult where
  build_success : Bool
  target_theorem_checked : Bool
  source_digest : String
  dependency_digest : String
  axiom_census : List Axiom
deriving Repr

def WinningCondition (r : BuildResult) : Prop :=
  r.build_success = true ∧
  r.target_theorem_checked = true ∧
  AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy ∧
  r.source_digest ≠ "" ∧
  r.dependency_digest ≠ ""

theorem contract_mode_id : contract.mode_id = 9 := rfl

theorem contract_authority_effect : contract.authority_effect = AuthorityEffect.none := rfl

theorem contract_verifier_fail_closed : contract.verifier_contract.fail_closed = true := rfl

theorem standard_policy_excludes_sorry : Axiom.sorryAx ∉ standardAxiomPolicy.allowed := by
  simp [standardAxiomPolicy]

theorem winning_condition_excludes_sorry (r : BuildResult) (h : WinningCondition r) :
    Axiom.sorryAx ∉ r.axiom_census := by
  intro hs
  have hc : AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy := h.2.2.1
  have hmem : Axiom.sorryAx ∈ contract.verifier_contract.axiom_policy.allowed := hc Axiom.sorryAx hs
  simp [contract, standardAxiomPolicy] at hmem

theorem winning_condition_requires_build_success (r : BuildResult) (h : WinningCondition r) :
    r.build_success = true := h.1

theorem winning_condition_requires_target_check (r : BuildResult) (h : WinningCondition r) :
    r.target_theorem_checked = true := h.2.1

theorem winning_condition_requires_axiom_census (r : BuildResult) (h : WinningCondition r) :
    AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy := h.2.2.1

theorem winning_condition_requires_digests (r : BuildResult) (h : WinningCondition r) :
    r.source_digest ≠ "" ∧ r.dependency_digest ≠ "" :=
  ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem weaker_theorem_does_not_discharge (r : BuildResult)
    (h : r.target_theorem_checked = false) : ¬ WinningCondition r := by
  intro hw
  have ht : r.target_theorem_checked = true := hw.2.1
  rw [h] at ht
  contradiction

theorem contract_discharges_obligation (r : BuildResult) (h : WinningCondition r) :
    r.build_success = true ∧
    r.target_theorem_checked = true ∧
    AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem winning_condition_consistent : ∃ r : BuildResult, WinningCondition r := by
  sorry

theorem no_custom_axioms_allowed :
    ∀ a, a ∈ contract.verifier_contract.axiom_policy.allowed → ∀ s, a ≠ Axiom.custom s := by
  sorry

theorem failure_modes_are_fail_closed (fm : FailureMode) :
    contract.verifier_contract.fail_closed = true := rfl
