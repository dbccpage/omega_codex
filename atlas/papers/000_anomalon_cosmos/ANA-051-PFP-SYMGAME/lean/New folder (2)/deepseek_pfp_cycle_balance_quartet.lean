namespace CycleBalanceQuartet

inductive AuthorityEffect
  | noneEffect

inductive ArithmeticDomain
  | exactInteger

inductive ClaimedMove
  | attach2Cell

inductive VerificationRule
  | staticCellBoundsCheck
  | chainComplexNilpotencyCheck
  | integerSmithNormalFormCycleBalance

inductive VerificationStatus
  | unverified
  | verified

inductive ProblemSchemaVersion
  | v1

inductive CandidateSchemaVersion
  | v1

inductive VerifierSchemaVersion
  | v1

inductive ReceiptSchemaVersion
  | v1

inductive JsonValue
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : List JsonValue)
  | obj (fields : List (String × JsonValue))

structure StaticCellBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat

structure Edge where
  id : String
  source : Int
  target : Int

structure Face where
  id : String
  boundaryEdges : List String

structure Carrier where
  name : String
  vertices : List Int
  edges : List Edge
  faces : List Face
  staticCellBounds : StaticCellBounds

structure BoundaryMatrices where
  d1 : List (List Int)
  d2 : List (List Int)

structure ActiveObstruction where
  cycleZ : List Int
  cycleEdges : List String
  d1Z : List Int
  homologyStatus : VerificationStatus

structure CycleBalanceProblem where
  schemaVersion : ProblemSchemaVersion
  problemId : String
  caseId : String
  authorityEffect : AuthorityEffect
  arithmeticDomain : ArithmeticDomain
  carrier : Carrier
  boundaryMatrices : BoundaryMatrices
  activeObstruction : ActiveObstruction

structure CycleBalanceCandidate where
  schemaVersion : CandidateSchemaVersion
  candidateId : String
  problemDigest : String
  authorityEffect : AuthorityEffect
  claimedMove : ClaimedMove
  repairFaceName : String
  constituentEdges : List String
  repairBoundaryColumn : List Int
  preservesChainLaw : Bool
  claimedIntegerPreimageC : List Int
  claimedH1Status : String

structure CycleBalanceVerifier where
  schemaVersion : VerifierSchemaVersion
  verifierId : String
  arithmeticDomain : ArithmeticDomain
  problemDigest : String
  verificationRules : List VerificationRule
  staticBounds : StaticCellBounds

structure ClaimHygiene where
  whatItSupports : String
  whatItDoesNotSupport : String
  nextTestNeeded : String

structure CycleBalanceReceipt where
  schemaVersion : ReceiptSchemaVersion
  receiptId : String
  authorityEffect : AuthorityEffect
  problemDigest : String
  candidateDigest : String
  verifierDigest : String
  verificationStatus : VerificationStatus
  terminalStatus : Option String
  residuals : Option JsonValue
  exactWitness : Option JsonValue
  claimHygiene : ClaimHygiene
  receiptDigest : String

structure CycleBalanceQuartet where
  problem : CycleBalanceProblem
  candidate : CycleBalanceCandidate
  verifier : CycleBalanceVerifier
  receipt : CycleBalanceReceipt

def IsSha256Hex (s : String) : Prop :=
  s.length = 64

def NonEmptyString (s : String) : Prop :=
  s.length > 0

def AllZero (xs : List Int) : Prop :=
  ∀ x, x ∈ xs → x = 0

def MatrixDims (m : List (List Int)) (rows cols : Nat) : Prop :=
  m.length = rows ∧ ∀ row, row ∈ m → row.length = cols

def matrixEntry (m : List (List Int)) (i j : Nat) : Int :=
  match m.get? i with
  | none => 0
  | some row =>
      match row.get? j with
      | none => 0
      | some x => x

def matrixCols (m : List (List Int)) : Nat :=
  match m with
  | [] => 0
  | row :: _ => row.length

def dot (xs ys : List Int) : Int :=
  (List.zip xs ys).foldl (fun acc p => acc + p.1 * p.2) 0

def matrixVecMul (m : List (List Int)) (v : List Int) : List Int :=
  m.map (fun row => dot row v)

def matrixProductEntry (a b : List (List Int)) (i j : Nat) : Int :=
  (List.range (matrixCols a)).foldl
    (fun acc k => acc + matrixEntry a i k * matrixEntry b k j) 0

def MatrixProductZero (a b : List (List Int)) : Prop :=
  ∀ i j : Nat, matrixProductEntry a b i j = 0

def BoundaryRefDeclared (edgeIds : List String) (ref : String) : Prop :=
  ref ∈ edgeIds ∨ ∃ id, id ∈ edgeIds ∧ ref = "-" ++ id

def CarrierInvariant (c : Carrier) : Prop :=
  c.vertices.length ≤ c.staticCellBounds.maxVertices ∧
  c.edges.length ≤ c.staticCellBounds.maxEdges ∧
  c.faces.length ≤ c.staticCellBounds.maxFaces ∧
  (∀ e, e ∈ c.edges →
    e.source ∈ c.vertices ∧ e.target ∈ c.vertices ∧ e.source ≠ e.target) ∧
  (∀ f, f ∈ c.faces →
    ∀ ref, ref ∈ f.boundaryEdges →
      BoundaryRefDeclared (c.edges.map (fun e => e.id)) ref)

def CycleBalanceProblemInvariant (p : CycleBalanceProblem) : Prop :=
  MatrixDims p.boundaryMatrices.d1 p.carrier.vertices.length p.carrier.edges.length ∧
  MatrixDims p.boundaryMatrices.d2 p.carrier.edges.length p.carrier.faces.length ∧
  MatrixProductZero p.boundaryMatrices.d1 p.boundaryMatrices.d2 ∧
  p.activeObstruction.d1Z =
    matrixVecMul p.boundaryMatrices.d1 p.activeObstruction.cycleZ ∧
  AllZero p.activeObstruction.d1Z

def VerifierInvariant (v : CycleBalanceVerifier) : Prop :=
  v.verificationRules.length ≥ 1 ∧ v.verificationRules.Nodup

def ReceiptInvariant (r : CycleBalanceReceipt) : Prop :=
  r.verificationStatus = .unverified →
    r.terminalStatus = none ∧ r.residuals = none ∧ r.exactWitness = none

def CycleBalanceQuartetInvariant (q : CycleBalanceQuartet) : Prop :=
  CarrierInvariant q.problem.carrier ∧
  CycleBalanceProblemInvariant q.problem ∧
  ReceiptInvariant q.receipt

theorem carrier_counts_bounded
    (c : Carrier) (h : CarrierInvariant c) :
    c.vertices.length ≤ c.staticCellBounds.maxVertices ∧
    c.edges.length ≤ c.staticCellBounds.maxEdges ∧
    c.faces.length ≤ c.staticCellBounds.maxFaces := by
  sorry

theorem carrier_edges_irreflexive
    (c : Carrier) (h : CarrierInvariant c) :
    ∀ e, e ∈ c.edges →
      e.source ∈ c.vertices ∧ e.target ∈ c.vertices ∧ e.source ≠ e.target := by
  sorry

theorem carrier_face_boundary_refs
    (c : Carrier) (h : CarrierInvariant c) :
    ∀ f, f ∈ c.faces →
      ∀ ref, ref ∈ f.boundaryEdges →
        BoundaryRefDeclared (c.edges.map (fun e => e.id)) ref := by
  sorry

theorem problem_d1_dims
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) :
    MatrixDims p.boundaryMatrices.d1 p.carrier.vertices.length p.carrier.edges.length := by
  sorry

theorem problem_d2_dims
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) :
    MatrixDims p.boundaryMatrices.d2 p.carrier.edges.length p.carrier.faces.length := by
  sorry

theorem problem_chain_law
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) :
    MatrixProductZero p.boundaryMatrices.d1 p.boundaryMatrices.d2 := by
  sorry

theorem problem_cycle_in_kernel
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) :
    p.activeObstruction.d1Z =
      matrixVecMul p.boundaryMatrices.d1 p.activeObstruction.cycleZ ∧
    AllZero p.activeObstruction.d1Z := by
  sorry

theorem unverified_receipt_null
    (r : CycleBalanceReceipt) (h : ReceiptInvariant r)
    (hu : r.verificationStatus = .unverified) :
    r.terminalStatus = none ∧ r.residuals = none ∧ r.exactWitness = none := by
  sorry

theorem quartet_invariant
    (q : CycleBalanceQuartet) (h : CycleBalanceQuartetInvariant q) :
    CarrierInvariant q.problem.carrier ∧
    CycleBalanceProblemInvariant q.problem ∧
    ReceiptInvariant q.receipt := by
  sorry

end CycleBalanceQuartet
