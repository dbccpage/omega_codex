import Lean
import Std
import Init.Data.Rat

/-! Source obligations with a `_claim` suffix are propositions. -/

/-! ## deepseek_README.lean (New folder (2)) -/

namespace CycleBalance.Lifecycle

abbrev Digest := String

inductive AuthorityEffect where
  | none

inductive LifecycleStage where
  | problem
  | proposal
  | verifier
  | receipt

def fourObjectLifecycle : List LifecycleStage :=
  [LifecycleStage.problem, LifecycleStage.proposal, LifecycleStage.verifier, LifecycleStage.receipt]

structure NamingConvention where
  wire : String
  problem : String
  candidate : String
  verifier : String
  receipt : String

def canonicalNaming (family : String) : NamingConvention :=
  { wire := s!"00_{family}_wire.mssn"
    problem := s!"01_{family}_problem.json"
    candidate := s!"02_{family}_candidate.json"
    verifier := s!"03_{family}_verifier.json"
    receipt := s!"04_{family}_receipt.json" }

abbrev Matrix := List (List Int)

def nthOrZero : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ n => nthOrZero xs n

def dot (xs ys : List Int) : Int :=
  (xs.zip ys).foldl (fun acc p => acc + p.1 * p.2) 0

def matVec (m : Matrix) (v : List Int) : List Int :=
  m.map (fun row => dot row v)

def transpose (m : Matrix) : Matrix :=
  match m with
  | [] => []
  | first :: _ =>
      (List.range first.length).map (fun j => m.map (fun row => nthOrZero row j))

def matMul (a b : Matrix) : Matrix :=
  a.map (fun row => (transpose b).map (fun col => dot row col))

def allZeroList : List Int → Prop
  | [] => True
  | x :: xs => x = 0 ∧ allZeroList xs

def isZeroMatrix : Matrix → Prop
  | [] => True
  | row :: rows => allZeroList row ∧ isZeroMatrix rows

def inKernel (b1 : Matrix) (z : List Int) : Prop :=
  allZeroList (matVec b1 z)

def chainNilpotent (b1 b2 : Matrix) : Prop :=
  isZeroMatrix (matMul b1 b2)

def smithNormalFormEquation (U b2 V D : Matrix) : Prop :=
  matMul (matMul U b2) V = D

structure CellBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat

def canonicalBounds : CellBounds :=
  { maxVertices := 64, maxEdges := 128, maxFaces := 64 }

structure CarrierComplex where
  vertices : Nat
  edges : Nat
  faces : Nat
  boundary1 : Matrix
  boundary2 : Matrix
  z : List Int
  problemDigest : Digest

def withinBounds (b : CellBounds) (K : CarrierComplex) : Prop :=
  K.vertices ≤ b.maxVertices ∧ K.edges ≤ b.maxEdges ∧ K.faces ≤ b.maxFaces

structure ProblemCarrierContract where
  carrier : CarrierComplex
  bounds : CellBounds
  boundsOk : withinBounds bounds carrier
  cycleInKernel : inKernel carrier.boundary1 carrier.z

def genesisCandidateBoundary : List Int :=
  [0, 0, 1, 1, 1]

structure CandidateProposal where
  problemDigest : Digest
  attachedFaceBoundary : List Int
  authorityEffect : AuthorityEffect
  selfCertifying : Bool

structure VerifierContract where
  problemDigest : Digest
  candidateDigest : Digest
  enforceCellBounds : Bool
  enforceChainNilpotency : Bool
  enforceSmithNormalForm : Bool

structure ReceiptEnvelope where
  problemDigest : Digest
  candidateDigest : Digest
  verifierDigest : Digest
  receiptDigest : Digest
  terminalStatus : Option String
  residuals : Option (List Int)
  exactWitness : Option (List Int)

def unverifiedSkeleton (r : ReceiptEnvelope) : Prop :=
  r.terminalStatus = none ∧ r.residuals = none ∧ r.exactWitness = none

structure DigestEncoding where
  sortedKeys : Bool
  compactUtf8Json : Bool
  rfc8785Compliant : Bool

def canonicalDigestEncoding : DigestEncoding :=
  { sortedKeys := true, compactUtf8Json := true, rfc8785Compliant := false }

def receiptDigestInput (r : ReceiptEnvelope) : ReceiptEnvelope :=
  { r with receiptDigest := "" }

structure WireProjection where
  vertices : Nat
  edges : Nat
  originalFaces : Nat
  supportsOnlyK0 : Bool
  refusesOtherCarriers : Bool
  signed64Bit : Bool

def supportedWireProjection : WireProjection :=
  { vertices := 4
    edges := 5
    originalFaces := 1
    supportsOnlyK0 := true
    refusesOtherCarriers := true
    signed64Bit := true }

inductive WireClause where
  | qedExact
  | other

def qedExactIsUntrustedClaim : Prop := True

theorem four_object_lifecycle_order :
    fourObjectLifecycle =
      [LifecycleStage.problem, LifecycleStage.proposal,
       LifecycleStage.verifier, LifecycleStage.receipt] := rfl

def canonical_naming_five_parts_claim (family : String) : Prop :=
  (canonicalNaming family).wire = s!"00_{family}_wire.mssn" ∧
    (canonicalNaming family).problem = s!"01_{family}_problem.json" ∧
    (canonicalNaming family).candidate = s!"02_{family}_candidate.json" ∧
    (canonicalNaming family).verifier = s!"03_{family}_verifier.json" ∧
    (canonicalNaming family).receipt = s!"04_{family}_receipt.json"
def canonical_bounds_values_claim : Prop :=
  canonicalBounds.maxVertices = 64 ∧
    canonicalBounds.maxEdges = 128 ∧
    canonicalBounds.maxFaces = 64
theorem problem_cycle_in_kernel (P : ProblemCarrierContract) :
    inKernel P.carrier.boundary1 P.carrier.z :=
  P.cycleInKernel

theorem genesis_candidate_boundary_value :
    genesisCandidateBoundary = [0, 0, 1, 1, 1] := rfl

theorem candidate_non_self_certifying (c : CandidateProposal)
    (h : c.authorityEffect = AuthorityEffect.none ∧ c.selfCertifying = false) :
    c.authorityEffect = AuthorityEffect.none ∧ c.selfCertifying = false :=
  h

theorem verifier_chain_nilpotency_required (v : VerifierContract)
    (h : v.enforceChainNilpotency = true) :
    v.enforceChainNilpotency = true :=
  h

theorem verifier_smith_normal_form_required (v : VerifierContract)
    (h : v.enforceSmithNormalForm = true) :
    v.enforceSmithNormalForm = true :=
  h

theorem receipt_skeleton_unverified (r : ReceiptEnvelope)
    (h : unverifiedSkeleton r) :
    r.terminalStatus = none ∧ r.residuals = none ∧ r.exactWitness = none :=
  h

theorem receipt_digest_uses_empty_field (r : ReceiptEnvelope) :
    (receiptDigestInput r).receiptDigest = "" := rfl

theorem canonical_digest_encoding_not_rfc8785 :
    canonicalDigestEncoding.rfc8785Compliant = false := rfl

def wire_projection_fixed_claim : Prop :=
  supportedWireProjection.vertices = 4 ∧
    supportedWireProjection.edges = 5 ∧
    supportedWireProjection.originalFaces = 1
theorem wire_projection_refuses_other_carriers :
    supportedWireProjection.refusesOtherCarriers = true := rfl

theorem wire_projection_signed64 :
    supportedWireProjection.signed64Bit = true := rfl

theorem qed_exact_untrusted : qedExactIsUntrustedClaim := trivial

theorem chain_nilpotency_definition (b1 b2 : Matrix) :
    chainNilpotent b1 b2 ↔ isZeroMatrix (matMul b1 b2) :=
  Iff.rfl

theorem smith_normal_form_contract (U b2 V D : Matrix) :
    smithNormalFormEquation U b2 V D ↔ matMul (matMul U b2) V = D :=
  Iff.rfl

end CycleBalance.Lifecycle

/-! ## deepseek_pfp_cycle_balance_quartet.lean (New folder (2)) -/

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
  match m[i]? with
  | none => 0
  | some row =>
      match row[j]? with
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

def carrier_counts_bounded_claim
    (c : Carrier) (h : CarrierInvariant c) : Prop :=
  c.vertices.length ≤ c.staticCellBounds.maxVertices ∧
    c.edges.length ≤ c.staticCellBounds.maxEdges ∧
    c.faces.length ≤ c.staticCellBounds.maxFaces
def carrier_edges_irreflexive_claim
    (c : Carrier) (h : CarrierInvariant c) : Prop :=
  ∀ e, e ∈ c.edges →
      e.source ∈ c.vertices ∧ e.target ∈ c.vertices ∧ e.source ≠ e.target
def carrier_face_boundary_refs_claim
    (c : Carrier) (h : CarrierInvariant c) : Prop :=
  ∀ f, f ∈ c.faces →
      ∀ ref, ref ∈ f.boundaryEdges →
        BoundaryRefDeclared (c.edges.map (fun e => e.id)) ref
def problem_d1_dims_claim
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) : Prop :=
  MatrixDims p.boundaryMatrices.d1 p.carrier.vertices.length p.carrier.edges.length
def problem_d2_dims_claim
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) : Prop :=
  MatrixDims p.boundaryMatrices.d2 p.carrier.edges.length p.carrier.faces.length
def problem_chain_law_claim
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) : Prop :=
  MatrixProductZero p.boundaryMatrices.d1 p.boundaryMatrices.d2
def problem_cycle_in_kernel_claim
    (p : CycleBalanceProblem) (h : CycleBalanceProblemInvariant p) : Prop :=
  p.activeObstruction.d1Z =
      matrixVecMul p.boundaryMatrices.d1 p.activeObstruction.cycleZ ∧
    AllZero p.activeObstruction.d1Z
def unverified_receipt_null_claim
    (r : CycleBalanceReceipt) (h : ReceiptInvariant r)
    (hu : r.verificationStatus = .unverified) : Prop :=
  r.terminalStatus = none ∧ r.residuals = none ∧ r.exactWitness = none
def quartet_invariant_claim
    (q : CycleBalanceQuartet) (h : CycleBalanceQuartetInvariant q) : Prop :=
  CarrierInvariant q.problem.carrier ∧
    CycleBalanceProblemInvariant q.problem ∧
    ReceiptInvariant q.receipt
end CycleBalanceQuartet
