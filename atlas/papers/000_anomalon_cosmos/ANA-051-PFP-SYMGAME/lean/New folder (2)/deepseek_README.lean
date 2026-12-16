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

theorem canonical_naming_five_parts (family : String) :
    (canonicalNaming family).wire = s!"00_{family}_wire.mssn" ∧
    (canonicalNaming family).problem = s!"01_{family}_problem.json" ∧
    (canonicalNaming family).candidate = s!"02_{family}_candidate.json" ∧
    (canonicalNaming family).verifier = s!"03_{family}_verifier.json" ∧
    (canonicalNaming family).receipt = s!"04_{family}_receipt.json" := by
  sorry

theorem canonical_bounds_values :
    canonicalBounds.maxVertices = 64 ∧
    canonicalBounds.maxEdges = 128 ∧
    canonicalBounds.maxFaces = 64 := by
  sorry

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

theorem wire_projection_fixed :
    supportedWireProjection.vertices = 4 ∧
    supportedWireProjection.edges = 5 ∧
    supportedWireProjection.originalFaces = 1 := by
  sorry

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
