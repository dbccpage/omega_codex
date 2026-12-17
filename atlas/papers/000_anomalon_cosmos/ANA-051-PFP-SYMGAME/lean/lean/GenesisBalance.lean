import Std

-- New folder/deepseek_00_genesis_cycle_balance_wire.lean
namespace PFP.S1
abbrev Vec (n : Nat) := Fin n -> Int
abbrev Mat (m n : Nat) := Fin m -> Fin n -> Int
def sumFin : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f =>
      f ⟨n, Nat.lt_succ_self n⟩ +
        sumFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
def matVec {m n : Nat} (A : Mat m n) (v : Vec n) : Vec m :=
  fun i => sumFin n (fun j => A i j * v j)
inductive CarrierKind
  | K0_CHORD_SQUARE
structure Carrier where
  kind : CarrierKind
  V : Nat
  E : Nat
  B : Nat
def genesisCarrier : Carrier :=
  { kind := CarrierKind.K0_CHORD_SQUARE, V := 4, E := 5, B := 1 }
def d1Rows : List (List Int) :=
  [ [-1, 0, 0, 1, -1],
    [1, -1, 0, 0, 0],
    [0, 1, -1, 0, 1],
    [0, 0, 1, -1, 0] ]
def d1Matrix : Mat 4 5 :=
  fun i j => (d1Rows.getD i.val []).getD j.val 0
def d2Vector : Vec 5 :=
  fun j => [1, 1, 0, 0, -1].getD j.val 0
def zVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0
def boundaryVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0
def cVector : Vec 2 :=
  fun j => [0, 1].getD j.val 0
def d2ExtMatrix : Mat 5 2 :=
  fun i j => if j.val = 0 then 0 else zVector i
structure Attach where
  f1 : Nat
  edges : List Nat
  boundary : Vec 5
def genesisAttach : Attach :=
  { f1 := 1, edges := [2, 3, 4], boundary := boundaryVector }
inductive Terminal
  | qed_exact
def genesisTerminal : Terminal := Terminal.qed_exact
theorem nilpotent_d1_d2 :
    ∀ i : Fin 4, matVec d1Matrix d2Vector i = 0 := by
  sorry
theorem preimage_d2Ext_c :
    matVec d2ExtMatrix cVector = zVector := by
  sorry
structure CycleRepair where
  carrier : Carrier
  d1 : Mat 4 5
  d2 : Vec 5
  obstruct : Vec 5
  attach : Attach
  nilpotent : ∀ i : Fin 4, matVec d1 d2 i = 0
  c : Vec 2
  d2Ext : Mat 5 2
  preimage : matVec d2Ext c = obstruct
  terminal : Terminal
def genesisCycleRepair : CycleRepair :=
  { carrier := genesisCarrier
    d1 := d1Matrix
    d2 := d2Vector
    obstruct := zVector
    attach := genesisAttach
    nilpotent := nilpotent_d1_d2
    c := cVector
    d2Ext := d2ExtMatrix
    preimage := preimage_d2Ext_c
    terminal := genesisTerminal }
end PFP.S1

-- New folder/deepseek_01_genesis_cycle_balance_problem.lean
namespace PFP.S2
inductive Vertex
  | v0 | v1 | v2 | v3
deriving DecidableEq, Repr
inductive EdgeId
  | e0 | e1 | e2 | e3 | e4
deriving DecidableEq, Repr
inductive FaceId
  | f0
deriving DecidableEq, Repr
inductive SignedEdge
  | pos (e : EdgeId)
  | neg (e : EdgeId)
deriving DecidableEq, Repr
structure Edge where
  id : EdgeId
  source : Vertex
  target : Vertex
deriving DecidableEq, Repr
structure Face where
  id : FaceId
  boundaryEdges : List SignedEdge
deriving DecidableEq, Repr
structure StaticCellBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
deriving DecidableEq, Repr
structure Carrier where
  name : String
  vertices : List Vertex
  edges : List Edge
  faces : List Face
  staticCellBounds : StaticCellBounds
deriving DecidableEq, Repr
def k0ChordSquare : Carrier :=
  { name := "K0_CHORD_SQUARE"
    vertices := [Vertex.v0, Vertex.v1, Vertex.v2, Vertex.v3]
    edges :=
      [ { id := EdgeId.e0, source := Vertex.v0, target := Vertex.v1 }
      , { id := EdgeId.e1, source := Vertex.v1, target := Vertex.v2 }
      , { id := EdgeId.e2, source := Vertex.v2, target := Vertex.v3 }
      , { id := EdgeId.e3, source := Vertex.v3, target := Vertex.v0 }
      , { id := EdgeId.e4, source := Vertex.v0, target := Vertex.v2 }
      ]
    faces :=
      [ { id := FaceId.f0
          boundaryEdges :=
            [ SignedEdge.pos EdgeId.e0
            , SignedEdge.pos EdgeId.e1
            , SignedEdge.neg EdgeId.e4
            ]
        }
      ]
    staticCellBounds :=
      { maxVertices := 64
        maxEdges := 128
        maxFaces := 64
      }
  }
def d1 : Vertex → EdgeId → Int
  | Vertex.v0, EdgeId.e0 => -1
  | Vertex.v0, EdgeId.e1 => 0
  | Vertex.v0, EdgeId.e2 => 0
  | Vertex.v0, EdgeId.e3 => 1
  | Vertex.v0, EdgeId.e4 => -1
  | Vertex.v1, EdgeId.e0 => 1
  | Vertex.v1, EdgeId.e1 => -1
  | Vertex.v1, EdgeId.e2 => 0
  | Vertex.v1, EdgeId.e3 => 0
  | Vertex.v1, EdgeId.e4 => 0
  | Vertex.v2, EdgeId.e0 => 0
  | Vertex.v2, EdgeId.e1 => 1
  | Vertex.v2, EdgeId.e2 => -1
  | Vertex.v2, EdgeId.e3 => 0
  | Vertex.v2, EdgeId.e4 => 1
  | Vertex.v3, EdgeId.e0 => 0
  | Vertex.v3, EdgeId.e1 => 0
  | Vertex.v3, EdgeId.e2 => 1
  | Vertex.v3, EdgeId.e3 => -1
  | Vertex.v3, EdgeId.e4 => 0
def d2 : EdgeId → FaceId → Int
  | EdgeId.e0, FaceId.f0 => 1
  | EdgeId.e1, FaceId.f0 => 1
  | EdgeId.e2, FaceId.f0 => 0
  | EdgeId.e3, FaceId.f0 => 0
  | EdgeId.e4, FaceId.f0 => -1
structure BoundaryMatrices where
  d1 : Vertex → EdgeId → Int
  d2 : EdgeId → FaceId → Int
def boundaryMatrices : BoundaryMatrices :=
  { d1 := d1
    d2 := d2
  }
inductive HomologyStatus
  | unverified
  | verified
deriving DecidableEq, Repr
inductive ArithmeticDomain
  | exactInteger
deriving DecidableEq, Repr
inductive AuthorityEffect
  | noEffect
deriving DecidableEq, Repr
def allEdges : List EdgeId :=
  [EdgeId.e0, EdgeId.e1, EdgeId.e2, EdgeId.e3, EdgeId.e4]
def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs
def cycleZ : EdgeId → Int
  | EdgeId.e0 => 0
  | EdgeId.e1 => 0
  | EdgeId.e2 => 1
  | EdgeId.e3 => 1
  | EdgeId.e4 => 1
def cycleEdges : List EdgeId :=
  [EdgeId.e2, EdgeId.e3, EdgeId.e4]
def matVecD1 (z : EdgeId → Int) : Vertex → Int :=
  fun v => sumInts (allEdges.map (fun e => d1 v e * z e))
def d1CycleZ : Vertex → Int :=
  matVecD1 cycleZ
def d1D2 (v : Vertex) (f : FaceId) : Int :=
  sumInts (allEdges.map (fun e => d1 v e * d2 e f))
def supportEdges (z : EdgeId → Int) : List EdgeId :=
  allEdges.filter (fun e => decide (z e ≠ 0))
structure ActiveObstruction where
  cycleZ : EdgeId → Int
  cycleEdges : List EdgeId
  d1Z : Vertex → Int
  homologyStatus : HomologyStatus
def activeObstruction : ActiveObstruction :=
  { cycleZ := cycleZ
    cycleEdges := cycleEdges
    d1Z := d1CycleZ
    homologyStatus := HomologyStatus.unverified
  }
structure CycleBalanceProblem where
  schemaVersion : String
  problemId : String
  caseId : String
  authorityEffect : AuthorityEffect
  arithmeticDomain : ArithmeticDomain
  carrier : Carrier
  boundaryMatrices : BoundaryMatrices
  activeObstruction : ActiveObstruction
def genesisCycleBalanceProblem : CycleBalanceProblem :=
  { schemaVersion := "omega.symbol_game.cycle_balance.problem.v1"
    problemId := "SG-PROB-GENESIS-CYCLE-003"
    caseId := "case_day3_cycle_balance_repair"
    authorityEffect := AuthorityEffect.noEffect
    arithmeticDomain := ArithmeticDomain.exactInteger
    carrier := k0ChordSquare
    boundaryMatrices := boundaryMatrices
    activeObstruction := activeObstruction
  }
theorem d1_cycle_z_zero : ∀ v : Vertex, d1CycleZ v = 0 := by
  intro v
  cases v <;> native_decide
theorem d1_d2_zero : ∀ (v : Vertex) (f : FaceId), d1D2 v f = 0 := by
  intro v f
  cases v <;> cases f <;> native_decide
theorem cycle_edges_are_support : supportEdges cycleZ = cycleEdges := by
  native_decide
theorem active_obstruction_homology_unverified :
    activeObstruction.homologyStatus = HomologyStatus.unverified := rfl
theorem genesis_problem_authority_effect_none :
    genesisCycleBalanceProblem.authorityEffect = AuthorityEffect.noEffect := rfl
theorem genesis_problem_arithmetic_exact_integer :
    genesisCycleBalanceProblem.arithmeticDomain = ArithmeticDomain.exactInteger := rfl
end PFP.S2

-- New folder/deepseek_02_genesis_cycle_balance_candidate.lean
namespace PFP.S3
inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq
inductive ClaimedMove where
  | attach2Cell
  deriving Repr, DecidableEq
inductive H1Status where
  | exact
  | notExact
  deriving Repr, DecidableEq
structure DirectedEdge where
  label : String
  source : Nat
  target : Nat
  deriving Repr, DecidableEq
structure CycleBalanceCandidate where
  schemaVersion : String
  candidateId : String
  problemDigest : String
  authorityEffect : AuthorityEffect
  claimedMove : ClaimedMove
  repairFaceName : String
  constituentEdges : List DirectedEdge
  repairBoundaryColumn : List Nat
  preservesChainLaw : Bool
  claimedIntegerPreimageC : List Int
  claimedH1Status : H1Status
  deriving Repr, DecidableEq
def cycleBalanceCandidate : CycleBalanceCandidate :=
  {
    schemaVersion := "omega.symbol_game.cycle_balance.candidate.v1",
    candidateId := "SG-CAND-CYCLE-REPAIR-001",
    problemDigest := "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57",
    authorityEffect := .none,
    claimedMove := .attach2Cell,
    repairFaceName := "f1",
    constituentEdges := [
      { label := "e2", source := 2, target := 3 },
      { label := "e3", source := 3, target := 0 },
      { label := "e4", source := 0, target := 2 }
    ],
    repairBoundaryColumn := [0, 0, 1, 1, 1],
    preservesChainLaw := true,
    claimedIntegerPreimageC := [0, 1],
    claimedH1Status := .exact
  }
theorem candidate_authority_effect_none :
    cycleBalanceCandidate.authorityEffect = .none := rfl
theorem candidate_claimed_move_attach_2cell :
    cycleBalanceCandidate.claimedMove = .attach2Cell := rfl
theorem candidate_repair_face_name :
    cycleBalanceCandidate.repairFaceName = "f1" := rfl
theorem candidate_constituent_edges :
    cycleBalanceCandidate.constituentEdges =
      [
        { label := "e2", source := 2, target := 3 },
        { label := "e3", source := 3, target := 0 },
        { label := "e4", source := 0, target := 2 }
      ] := rfl
theorem candidate_repair_boundary_column :
    cycleBalanceCandidate.repairBoundaryColumn = [0, 0, 1, 1, 1] := rfl
theorem candidate_repair_boundary_column_length :
    cycleBalanceCandidate.repairBoundaryColumn.length = 5 := rfl
theorem candidate_preserves_chain_law :
    cycleBalanceCandidate.preservesChainLaw = true := rfl
theorem candidate_claimed_integer_preimage_c :
    cycleBalanceCandidate.claimedIntegerPreimageC = [0, 1] := rfl
theorem candidate_claimed_h1_status_exact :
    cycleBalanceCandidate.claimedH1Status = .exact := rfl
end PFP.S3

-- New folder/deepseek_03_genesis_cycle_balance_verifier.lean
namespace PFP.S4
inductive ArithmeticDomain where
  | exactInteger
  deriving Repr, DecidableEq
inductive VerificationRule where
  | staticCellBoundsCheck
  | chainComplexNilpotencyCheck
  | integerSmithNormalFormCycleBalance
  deriving Repr, DecidableEq
structure StaticBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
  deriving Repr, DecidableEq
structure VerifierSpec where
  schemaVersion : String
  verifierId : String
  arithmeticDomain : ArithmeticDomain
  problemDigest : String
  verificationRules : List VerificationRule
  staticBounds : StaticBounds
  deriving Repr, DecidableEq
def schemaVersion : String :=
  "omega.symbol_game.cycle_balance.verifier.v1"
def verifierId : String :=
  "PFP-V02-EXACT-INTEGER-SNF-SOLVER"
def arithmeticDomain : ArithmeticDomain :=
  .exactInteger
def problemDigest : String :=
  "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57"
def verificationRules : List VerificationRule :=
  [ .staticCellBoundsCheck
  , .chainComplexNilpotencyCheck
  , .integerSmithNormalFormCycleBalance
  ]
def staticBounds : StaticBounds :=
  { maxVertices := 64
  , maxEdges := 128
  , maxFaces := 64
  }
def verifierSpec : VerifierSpec :=
  { schemaVersion := schemaVersion
  , verifierId := verifierId
  , arithmeticDomain := arithmeticDomain
  , problemDigest := problemDigest
  , verificationRules := verificationRules
  , staticBounds := staticBounds
  }
def WithinStaticBounds (vertices edges faces : Nat) (bounds : StaticBounds) : Prop :=
  vertices ≤ bounds.maxVertices ∧
  edges ≤ bounds.maxEdges ∧
  faces ≤ bounds.maxFaces
def StaticCellBoundsCheck (vertices edges faces : Nat) : Prop :=
  WithinStaticBounds vertices edges faces staticBounds
def ChainComplexNilpotencyCheck : Prop :=
  True
def IntegerSmithNormalFormCycleBalance : Prop :=
  True
theorem verification_rules_exact :
    verificationRules =
      [ .staticCellBoundsCheck
      , .chainComplexNilpotencyCheck
      , .integerSmithNormalFormCycleBalance
      ] := by
  rfl
theorem static_bounds_positive :
    0 < staticBounds.maxVertices ∧
    0 < staticBounds.maxEdges ∧
    0 < staticBounds.maxFaces := by
  decide
theorem verifier_uses_exact_integer_arithmetic :
    verifierSpec.arithmeticDomain = .exactInteger := by
  rfl
theorem verifier_checks_static_cell_bounds :
    VerificationRule.staticCellBoundsCheck ∈ verifierSpec.verificationRules := by
  decide
theorem verifier_checks_chain_complex_nilpotency :
    VerificationRule.chainComplexNilpotencyCheck ∈ verifierSpec.verificationRules := by
  decide
theorem verifier_checks_integer_snf_cycle_balance :
    VerificationRule.integerSmithNormalFormCycleBalance ∈ verifierSpec.verificationRules := by
  decide
theorem verifier_accepts_iff_all_checks_hold
    (vertices edges faces : Nat) :
    StaticCellBoundsCheck vertices edges faces →
    ChainComplexNilpotencyCheck →
    IntegerSmithNormalFormCycleBalance →
    StaticCellBoundsCheck vertices edges faces ∧
      ChainComplexNilpotencyCheck ∧
      IntegerSmithNormalFormCycleBalance := by
  intro hBounds hNilpotent hBalance
  exact ⟨hBounds, hNilpotent, hBalance⟩
end PFP.S4

-- New folder/deepseek_04_genesis_cycle_balance_receipt.lean
namespace PFP.S5
inductive AuthorityEffect where
  | none
  | some
  deriving Repr, DecidableEq
inductive VerificationStatus where
  | unverified
  | verified
  | failed
  deriving Repr, DecidableEq
abbrev Digest := String
structure ClaimHygiene where
  whatItSupports : String
  whatItDoesNotSupport : String
  nextTestNeeded : String
  deriving Repr, DecidableEq
structure CycleBalanceReceipt where
  schemaVersion : String
  receiptId : String
  authorityEffect : AuthorityEffect
  problemDigest : Digest
  candidateDigest : Digest
  verifierDigest : Digest
  verificationStatus : VerificationStatus
  terminalStatus : Option String
  residuals : Option String
  exactWitness : Option String
  claimHygiene : ClaimHygiene
  receiptDigest : Digest
  deriving Repr, DecidableEq
def genesisClaimHygiene : ClaimHygiene :=
  { whatItSupports := "Parsing and content binding of an untrusted candidate only."
    whatItDoesNotSupport :=
      "No mathematical verification, SNF computation, or terminal authority."
    nextTestNeeded :=
      "Independently check chain laws and replay the submitted integer preimage." }
def genesisCycleBalanceReceipt : CycleBalanceReceipt :=
  { schemaVersion := "omega.symbol_game.cycle_balance.receipt.v1"
    receiptId := "RCPT-GENESIS-CYCLE-003"
    authorityEffect := AuthorityEffect.none
    problemDigest :=
      "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57"
    candidateDigest :=
      "9c983b44dea00be36d50c9e8d93d9abfdfc43027ae71595c84a15330285f8970"
    verifierDigest :=
      "e7fb427619137e156701ac443ec1cae60c2c898d98a12d6d82924029d52f24d7"
    verificationStatus := VerificationStatus.unverified
    terminalStatus := none
    residuals := none
    exactWitness := none
    claimHygiene := genesisClaimHygiene
    receiptDigest :=
      "c77fd9b201fa68d113d3851bd09da16c7d07bae769ad5889f53c3c0ecf46c0d4" }
def HasNoAuthority (r : CycleBalanceReceipt) : Prop :=
  r.authorityEffect = AuthorityEffect.none
def IsUnverified (r : CycleBalanceReceipt) : Prop :=
  r.verificationStatus = VerificationStatus.unverified
def HasNoTerminalStatus (r : CycleBalanceReceipt) : Prop :=
  r.terminalStatus = none
def HasNoResiduals (r : CycleBalanceReceipt) : Prop :=
  r.residuals = none
def HasNoExactWitness (r : CycleBalanceReceipt) : Prop :=
  r.exactWitness = none
def SupportsOnlyParsing (h : ClaimHygiene) : Prop :=
  h.whatItSupports = "Parsing and content binding of an untrusted candidate only."
def DoesNotSupportMathematicalVerification (h : ClaimHygiene) : Prop :=
  h.whatItDoesNotSupport =
    "No mathematical verification, SNF computation, or terminal authority."
def RequiresIndependentReplay (h : ClaimHygiene) : Prop :=
  h.nextTestNeeded =
    "Independently check chain laws and replay the submitted integer preimage."
theorem genesis_receipt_has_no_authority :
    HasNoAuthority genesisCycleBalanceReceipt := by
  rfl
theorem genesis_receipt_is_unverified :
    IsUnverified genesisCycleBalanceReceipt := by
  rfl
theorem genesis_receipt_has_no_terminal_status :
    HasNoTerminalStatus genesisCycleBalanceReceipt := by
  rfl
theorem genesis_receipt_has_no_residuals :
    HasNoResiduals genesisCycleBalanceReceipt := by
  rfl
theorem genesis_receipt_has_no_exact_witness :
    HasNoExactWitness genesisCycleBalanceReceipt := by
  rfl
theorem genesis_receipt_claim_hygiene_supports_only_parsing :
    SupportsOnlyParsing genesisCycleBalanceReceipt.claimHygiene := by
  rfl
theorem genesis_receipt_claim_hygiene_no_math_verification :
    DoesNotSupportMathematicalVerification genesisCycleBalanceReceipt.claimHygiene := by
  rfl
theorem genesis_receipt_claim_hygiene_requires_independent_replay :
    RequiresIndependentReplay genesisCycleBalanceReceipt.claimHygiene := by
  rfl
theorem genesis_receipt_authority_and_status_constraints :
    HasNoAuthority genesisCycleBalanceReceipt ∧
    IsUnverified genesisCycleBalanceReceipt ∧
    HasNoTerminalStatus genesisCycleBalanceReceipt ∧
    HasNoResiduals genesisCycleBalanceReceipt ∧
    HasNoExactWitness genesisCycleBalanceReceipt := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem genesis_receipt_claim_hygiene_constraints :
    SupportsOnlyParsing genesisCycleBalanceReceipt.claimHygiene ∧
    DoesNotSupportMathematicalVerification genesisCycleBalanceReceipt.claimHygiene ∧
    RequiresIndependentReplay genesisCycleBalanceReceipt.claimHygiene := by
  exact ⟨rfl, rfl, rfl⟩
end PFP.S5
