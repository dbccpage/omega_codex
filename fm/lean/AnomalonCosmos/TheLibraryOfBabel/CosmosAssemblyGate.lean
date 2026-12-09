import TheAleph.aleph
import TheLibraryOfBabel.DistinctionKernel

/-!
# Cosmos Assembly Gate (`TheLibraryOfBabel.CosmosAssemblyGate`)

AuthorityEffect: None. GenesisEffect: None.

`Init`-only Core Lean `v4.33.0` formalization of the structural gates, graph
discipline, capability boundaries, authority conservation checks, four-condition
difference vocabulary (`VOCAB-FOUR`), demand-record separation, and twin-crate
nominal boundaries consolidated from the Anomalon Cosmos intake into the
`TheLibraryOfBabel` hub.

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero
custom axioms. Every non-private declaration is audited by `#print axioms` at
the bottom of this file.
-/

namespace AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate

/-! ## §1. Four-Layer Separation & `OWE-05` One-Way Barrier -/

/-- The four layers kept separate across `atlas/papers/000_anomalon_cosmos/README.md`. -/
inductive CosmosLayer where
  | formalDistinction
  | structuralObstruction
  | operationalSpec
  | performedWitnessing
  deriving DecidableEq, BEq, Repr

theorem cosmosLayer_pairwise_distinct :
    CosmosLayer.formalDistinction ≠ CosmosLayer.structuralObstruction ∧
    CosmosLayer.formalDistinction ≠ CosmosLayer.operationalSpec ∧
    CosmosLayer.formalDistinction ≠ CosmosLayer.performedWitnessing ∧
    CosmosLayer.structuralObstruction ≠ CosmosLayer.operationalSpec ∧
    CosmosLayer.structuralObstruction ≠ CosmosLayer.performedWitnessing ∧
    CosmosLayer.operationalSpec ≠ CosmosLayer.performedWitnessing := by
  decide

/-- Status of the external semantic occurrence license `OWE-05`. -/
inductive Owe05Status where
  | openObligation
  | externallyLicensed
  deriving DecidableEq, BEq, Repr

/-- Explicit authority status carried by operational and assembly checks. -/
inductive AuthorityEffect where
  | none
  | minted
  deriving DecidableEq, BEq, Repr

/-- Output of the `OWE-05` one-way operational gate. -/
structure OperationalCheckResult where
  layer : CosmosLayer
  passed : Bool
  authority : AuthorityEffect
  owe05 : Owe05Status
  deriving DecidableEq, BEq, Repr

/-- Operational verification stays in `operationalSpec`, preserves
`AuthorityEffect.none`, and never discharges `OWE-05`. -/
def operationalGate (rawOk : Bool) : OperationalCheckResult :=
  { layer := .operationalSpec
  , passed := rawOk
  , authority := .none
  , owe05 := .openObligation }

theorem operationalGate_never_closes_owe05 (rawOk : Bool) :
    (operationalGate rawOk).owe05 = .openObligation :=
  rfl

theorem operationalGate_not_performed_witnessing (rawOk : Bool) :
    (operationalGate rawOk).layer ≠ .performedWitnessing := by
  intro h
  exact CosmosLayer.noConfusion h

theorem operationalGate_authority_none (rawOk : Bool) :
    (operationalGate rawOk).authority = .none :=
  rfl

/-- Raw two-byte mark frame `<>` (`[0x3C, 0x3E]`). -/
def markFrameBytes : List UInt8 := [0x3C, 0x3E]

/-- Minimal carrier offer sharing raw mark bytes while varying `UniqueFibers`. -/
structure MarkCarrierOffer where
  frame : List UInt8
  uniqueFibers : Bool
  deriving DecidableEq, BEq, Repr

def markOfferUnique : MarkCarrierOffer := ⟨markFrameBytes, true⟩
def markOfferCollapsed : MarkCarrierOffer := ⟨markFrameBytes, false⟩

/-- Raw `[0x3C, 0x3E]` bytes underdetermine whether `UniqueFibers` holds,
witnessed directly as a `TheAleph.Collision`. -/
theorem raw_bytes_mark_underdetermines_unique_fibers :
    AnomalonCosmos.TheAleph.Collision
      MarkCarrierOffer.frame MarkCarrierOffer.uniqueFibers
      markOfferUnique markOfferCollapsed :=
  ⟨rfl, by decide⟩

/-! ## §2. Star Map 6-Scale / 10-Kind / 4-Assembly-Label Graph Discipline -/

inductive StarScale where
  | galactic
  | constellation
  | system
  | stellar
  | molecular
  | quark
  deriving DecidableEq, BEq, Repr

inductive StarLinkKind where
  | derivation
  | suppliedTerms
  | formalization
  | implementation
  | checking
  | transport
  | composition
  | counterexample
  | historicalProvenance
  | proposedConnection
  deriving DecidableEq, BEq, Repr

inductive StarLinkStatus where
  | existing
  | proposed
  deriving DecidableEq, BEq, Repr

inductive AssemblyLinkLabel where
  | mathDerivation
  | implementation
  | sourceRef
  | openBridge
  deriving DecidableEq, BEq, Repr

structure StarLink where
  src : String
  dst : String
  kind : StarLinkKind
  status : StarLinkStatus
  label : AssemblyLinkLabel
  citationIsDerivation : Bool
  deriving DecidableEq, BEq, Repr

/-- A Star Map link is well-formed only when `citationIsDerivation` is `false`
and any `.mathDerivation` label is backed by a `.derivation` or `.formalization` kind. -/
def wellFormedLink (l : StarLink) : Bool :=
  !l.citationIsDerivation &&
    (l.label != .mathDerivation || l.kind == .derivation || l.kind == .formalization)

theorem wellFormedLink_citation_not_derivation (l : StarLink)
    (h : wellFormedLink l = true) : l.citationIsDerivation = false := by
  cases hcit : l.citationIsDerivation
  · rfl
  · simp [wellFormedLink, hcit] at h

theorem implementation_join_ne_mathDerivation :
    AssemblyLinkLabel.implementation ≠ AssemblyLinkLabel.mathDerivation := by
  decide

theorem openBridge_ne_mathDerivation :
    AssemblyLinkLabel.openBridge ≠ AssemblyLinkLabel.mathDerivation := by
  decide

/-- Representative Star Map links for the checked `cosmos_assembly` joins. -/
def cosmosAssemblyStarLinks : List StarLink :=
  [ ⟨"cosmos-assembly", "xy-pair", .implementation, .existing, .implementation, false⟩
  , ⟨"cosmos-assembly", "lggr-composition", .implementation, .existing, .implementation, false⟩
  , ⟨"cosmos-assembly", "layer8", .checking, .existing, .implementation, false⟩
  , ⟨"cosmos-assembly", "actor-contract", .checking, .existing, .implementation, false⟩
  , ⟨"cosmos-assembly", "OWE-05", .proposedConnection, .proposed, .openBridge, false⟩
  , ⟨"nilpotence", "rust-wdp", .derivation, .existing, .mathDerivation, false⟩
  , ⟨"cosmos-assembly", "mub-runner", .historicalProvenance, .existing, .sourceRef, false⟩ ]

theorem cosmosAssemblyStarLinks_wellFormed :
    cosmosAssemblyStarLinks.all wellFormedLink = true := by
  decide

/-! ## §3. DDC 8-Letter Alphabet vs. Live `F2` 5-Letter Capability Gate -/

/-- Full 8-letter DDC alphabet declared in `code/rust/core/types/ddc_op.rs`. -/
inductive DdcLetter where
  | E
  | R
  | C
  | I
  | Lambda
  | D
  | M
  | T
  deriving DecidableEq, BEq, Repr

/-- Coefficient rings checked by `code/rust/wdp/ddc/agent_contract.rs`. -/
inductive CoeffRing where
  | F2
  | F3
  | Z
  | Q
  | other
  deriving DecidableEq, BEq, Repr

/-- Decision route returned by the live DDC capability gate. -/
inductive DdcRoute where
  | acceptedF2
  | oracleNeeded
  | refusedNonF2
  | refusedInactiveLetter
  deriving DecidableEq, BEq, Repr

/-- `ACTIVE_OPERATIONS` in `agent_contract.rs`: `E, R, I, M, T` are active;
`C, Lambda, D` remain inactive in the live `F2` verifier. -/
def isActiveF2Letter : DdcLetter → Bool
  | .E => true
  | .R => true
  | .I => true
  | .M => true
  | .T => true
  | .C => false
  | .Lambda => false
  | .D => false

structure DdcPacket where
  ring : CoeffRing
  ops : List DdcLetter
  carrierChanging : Bool
  deriving DecidableEq, BEq, Repr

structure DdcGateVerdict where
  route : DdcRoute
  authority : AuthorityEffect
  deriving DecidableEq, BEq, Repr

/-- Live DDC gate matching `agent_contract.rs`: refuses non-`F2` rings, routes
carrier-changing packets to `oracleNeeded`, accepts active `E/R/I/M/T` letters,
refuses inactive letters (`C`, `Lambda`, `D`), and keeps `authority = .none`. -/
def evaluateDdcPacket (p : DdcPacket) : DdcGateVerdict :=
  match p.ring with
  | .F2 =>
    if p.carrierChanging then
      { route := .oracleNeeded, authority := .none }
    else if p.ops.all isActiveF2Letter then
      { route := .acceptedF2, authority := .none }
    else
      { route := .refusedInactiveLetter, authority := .none }
  | _ =>
    { route := .refusedNonF2, authority := .none }

theorem ddc_authority_always_none (p : DdcPacket) :
    (evaluateDdcPacket p).authority = .none := by
  rcases p with ⟨ring, ops, cc⟩
  cases ring with
  | F2 =>
    cases cc with
    | true => rfl
    | false =>
      dsimp [evaluateDdcPacket]
      cases ops.all isActiveF2Letter <;> rfl
  | F3 | Z | Q | other =>
    rfl

theorem ddc_non_f2_refused (p : DdcPacket) (h : p.ring ≠ .F2) :
    (evaluateDdcPacket p).route = .refusedNonF2 := by
  cases hring : p.ring with
  | F2 => exact absurd hring h
  | F3 | Z | Q | other =>
    simp [evaluateDdcPacket, hring]

theorem ddc_carrier_changing_routes_oracle (p : DdcPacket)
    (hF2 : p.ring = .F2) (hCC : p.carrierChanging = true) :
    (evaluateDdcPacket p).route = .oracleNeeded := by
  simp [evaluateDdcPacket, hF2, hCC]

private theorem list_all_false_of_witness {α : Type} (f : α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x = false → xs.all f = false
  | [], _, hMem, _ => by cases hMem
  | y :: ys, x, hMem, hx => by
    cases hMem with
    | head =>
      simp [List.all, hx]
    | tail _ hTail =>
      have hRest := list_all_false_of_witness f ys x hTail hx
      cases hy : f y <;> simp [List.all, hy, hRest]

theorem ddc_inactive_letter_refused (p : DdcPacket)
    (hF2 : p.ring = .F2) (hCC : p.carrierChanging = false)
    (l : DdcLetter) (hMem : l ∈ p.ops)
    (hInact : l = .C ∨ l = .Lambda ∨ l = .D) :
    (evaluateDdcPacket p).route = .refusedInactiveLetter := by
  have hFalse : isActiveF2Letter l = false := by
    rcases hInact with rfl | rfl | rfl <;> rfl
  have hAll : p.ops.all isActiveF2Letter = false :=
    list_all_false_of_witness isActiveF2Letter p.ops l hMem hFalse
  simp [evaluateDdcPacket, hF2, hCC, hAll]

theorem ddc_assembly_f2_packet_accepted :
    (evaluateDdcPacket ⟨.F2, [.E, .I, .M, .T], false⟩).route = .acceptedF2 :=
  rfl

theorem ddc_assembly_c_packet_refused :
    (evaluateDdcPacket ⟨.F2, [.E, .C, .T], false⟩).route = .refusedInactiveLetter :=
  rfl

/-! ## §4. Layer 8 Authority Firewall & Prime Descent Gate -/

inductive FirewallDecision where
  | permitAuthorized
  | routeClosedResidual
  | routeRefused
  deriving DecidableEq, BEq, Repr

inductive GrantRefusalCode where
  | none
  | externalGrantVerifierUnavailable
  deriving DecidableEq, BEq, Repr

structure Layer8Receipt where
  decision : FirewallDecision
  tokenMinted : Bool
  refusal : GrantRefusalCode
  authority : AuthorityEffect
  deriving DecidableEq, BEq, Repr

/-- Models `Layer8Fda::evaluate_with_grant` while external grant verification
is unavailable (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`). -/
def evaluateLayer8 (_phi1Zero _gamma2Zero hasSuppliedGrant : Bool) : Layer8Receipt :=
  if hasSuppliedGrant then
    { decision := .routeRefused
    , tokenMinted := false
    , refusal := .externalGrantVerifierUnavailable
    , authority := .none }
  else
    { decision := .routeClosedResidual
    , tokenMinted := false
    , refusal := .none
    , authority := .none }

theorem layer8_never_mints_token (phi1Zero gamma2Zero hasGrant : Bool) :
    (evaluateLayer8 phi1Zero gamma2Zero hasGrant).tokenMinted = false := by
  cases hasGrant <;> rfl

theorem layer8_never_permits_without_verifier (phi1Zero gamma2Zero hasGrant : Bool) :
    (evaluateLayer8 phi1Zero gamma2Zero hasGrant).decision ≠ .permitAuthorized ∧
      (evaluateLayer8 phi1Zero gamma2Zero hasGrant).authority = .none := by
  cases hasGrant <;> exact ⟨fun h => FirewallDecision.noConfusion h, rfl⟩

theorem layer8_zero_defect_no_grant_closed_residual :
    (evaluateLayer8 true true false).decision = .routeClosedResidual :=
  rfl

theorem layer8_supplied_grant_refused_unavailable (phi1Zero gamma2Zero : Bool) :
    (evaluateLayer8 phi1Zero gamma2Zero true).decision = .routeRefused ∧
      (evaluateLayer8 phi1Zero gamma2Zero true).refusal = .externalGrantVerifierUnavailable :=
  ⟨rfl, rfl⟩

structure PrimeReceipt where
  diagnosticOnly : Bool
  lawsPassed : Bool
  authority : AuthorityEffect
  refusal : GrantRefusalCode
  deriving DecidableEq, BEq, Repr

def evaluatePrime (hasSuppliedGrant : Bool) : PrimeReceipt :=
  { diagnosticOnly := true
  , lawsPassed := false
  , authority := .none
  , refusal := if hasSuppliedGrant then .externalGrantVerifierUnavailable else .none }

theorem prime_never_passes_laws (hasGrant : Bool) :
    (evaluatePrime hasGrant).diagnosticOnly = true ∧
      (evaluatePrime hasGrant).lawsPassed = false :=
  ⟨rfl, rfl⟩

theorem prime_authority_none (hasGrant : Bool) :
    (evaluatePrime hasGrant).authority = .none :=
  rfl

theorem prime_grant_refused :
    (evaluatePrime true).refusal = .externalGrantVerifierUnavailable :=
  rfl

/-! ## §5. Four-Condition Difference Vocabulary (`VOCAB-FOUR`), Demand
Separation, Twin-Crate Boundary & Assembly Summary -/

/-- `NoSameness`: the comparison does not satisfy the zero predicate `Z`. -/
def NoSameness {X R : Type} (D : X → X → R) (Z : R → Prop) (x y : X) : Prop :=
  ¬ Z (D x y)

/-- `Sameness`: relative indistinguishability under `D` and non-erasing `Z`. -/
def Sameness {X R : Type} (D : X → X → R) (Z : R → Prop) (x y : X) : Prop :=
  Z (D x y)

/-- `Nothingness`: a nonempty offer on which every offered pair evaluates to zero. -/
def Nothingness {X R : Type} (D : X → X → R) (Z : R → Prop) (offer : X → Prop) : Prop :=
  (∃ x, offer x) ∧ ∀ x y, offer x → offer y → Z (D x y)

/-- Concrete `Bool` model showing `Sameness` and `Nothingness` do not collapse
distinct points into host equality (`sameness_does_not_entail_eq`). -/
theorem sameness_does_not_entail_eq :
    let D : Bool → Bool → Unit := fun _ _ => ()
    let Z : Unit → Prop := fun _ => True
    Sameness D Z false true ∧ (false : Bool) ≠ true ∧ Nothingness D Z (fun _ => True) := by
  refine ⟨trivial, Bool.false_ne_true, ⟨⟨false, trivial⟩, fun _ _ _ _ => trivial⟩⟩

/-- Distinct demand/obligation records kept separate in the terminology crosswalk. -/
inductive DemandRecordKind where
  | owe05OccurrenceLicense
  | ana000FailedDemand
  | b10StepDemand
  | owe21StakeDemand
  deriving DecidableEq, BEq, Repr

theorem demand_record_kinds_distinct :
    DemandRecordKind.owe05OccurrenceLicense ≠ DemandRecordKind.ana000FailedDemand ∧
    DemandRecordKind.owe05OccurrenceLicense ≠ DemandRecordKind.b10StepDemand ∧
    DemandRecordKind.owe05OccurrenceLicense ≠ DemandRecordKind.owe21StakeDemand ∧
    DemandRecordKind.ana000FailedDemand ≠ DemandRecordKind.b10StepDemand ∧
    DemandRecordKind.ana000FailedDemand ≠ DemandRecordKind.owe21StakeDemand ∧
    DemandRecordKind.b10StepDemand ≠ DemandRecordKind.owe21StakeDemand := by
  decide

/-- Distinct crate origin identifiers for the twin primitive crates. -/
inductive WireCrateId where
  | omegaOoutwire
  | engineWire
  deriving DecidableEq, BEq, Repr

/-- Explicit event wrapper representing `omega_ooutwire_primitives::event::Event`. -/
structure OoutwireEvent where
  payload : Nat
  deriving DecidableEq, BEq, Repr

/-- Explicit event wrapper representing `engine_wire_primitives::event::Event`. -/
structure WireEvent where
  payload : Nat
  deriving DecidableEq, BEq, Repr

/-- Nominal conversion requires an explicit binding flag (`allowed = true`)
and refuses implicit coercion when `allowed = false`. -/
def convertOoutwireEventIfBound (allowed : Bool) (e : OoutwireEvent) : Option WireEvent :=
  if allowed then some ⟨e.payload⟩ else none

theorem ooutwire_implicit_bridge_refused (e : OoutwireEvent) :
    convertOoutwireEventIfBound false e = none :=
  rfl

theorem ooutwire_and_wire_types_distinct :
    WireCrateId.omegaOoutwire ≠ WireCrateId.engineWire := by
  decide

/-- Snapshot of the verified `engine_wdp --bin cosmos_assembly` execution state. -/
structure AssemblyRouteSummary where
  collisionDetected : Bool
  threeWindowIncompatible : Bool
  lggrDefect : Int
  f2Accepted : Bool
  cRefused : Bool
  layer8NoGrant : FirewallDecision
  layer8Grant : FirewallDecision
  owe05 : Owe05Status
  openWdpObligations : Nat
  deriving DecidableEq, BEq, Repr

def cosmosAssemblyLiveSummary : AssemblyRouteSummary :=
  { collisionDetected := true
  , threeWindowIncompatible := true
  , lggrDefect := -1
  , f2Accepted := true
  , cRefused := true
  , layer8NoGrant := (evaluateLayer8 true true false).decision
  , layer8Grant := (evaluateLayer8 true true true).decision
  , owe05 := (operationalGate true).owe05
  , openWdpObligations := 5 }

theorem cosmosAssemblyLiveSummary_sound :
    cosmosAssemblyLiveSummary.collisionDetected = true ∧
    cosmosAssemblyLiveSummary.threeWindowIncompatible = true ∧
    cosmosAssemblyLiveSummary.lggrDefect = -1 ∧
    cosmosAssemblyLiveSummary.f2Accepted = true ∧
    cosmosAssemblyLiveSummary.cRefused = true ∧
    cosmosAssemblyLiveSummary.layer8NoGrant = .routeClosedResidual ∧
    cosmosAssemblyLiveSummary.layer8Grant = .routeRefused ∧
    cosmosAssemblyLiveSummary.owe05 = .openObligation ∧
    cosmosAssemblyLiveSummary.openWdpObligations = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate

/-! ## §6. Axiom Report (Exhaustive, One Entry per Non-Private Declaration) -/

#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.CosmosLayer
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.cosmosLayer_pairwise_distinct
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.Owe05Status
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.AuthorityEffect
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.OperationalCheckResult
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.operationalGate
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.operationalGate_never_closes_owe05
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.operationalGate_not_performed_witnessing
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.operationalGate_authority_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.markFrameBytes
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.MarkCarrierOffer
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.markOfferUnique
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.markOfferCollapsed
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.raw_bytes_mark_underdetermines_unique_fibers
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.StarScale
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.StarLinkKind
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.StarLinkStatus
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.AssemblyLinkLabel
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.StarLink
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.wellFormedLink
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.wellFormedLink_citation_not_derivation
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.implementation_join_ne_mathDerivation
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.openBridge_ne_mathDerivation
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.cosmosAssemblyStarLinks
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.cosmosAssemblyStarLinks_wellFormed
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.DdcLetter
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.CoeffRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.DdcRoute
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.isActiveF2Letter
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.DdcPacket
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.DdcGateVerdict
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.evaluateDdcPacket
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ddc_authority_always_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ddc_non_f2_refused
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ddc_carrier_changing_routes_oracle
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ddc_inactive_letter_refused
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ddc_assembly_f2_packet_accepted
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ddc_assembly_c_packet_refused
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.FirewallDecision
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.GrantRefusalCode
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.Layer8Receipt
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.evaluateLayer8
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.layer8_never_mints_token
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.layer8_never_permits_without_verifier
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.layer8_zero_defect_no_grant_closed_residual
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.layer8_supplied_grant_refused_unavailable
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.PrimeReceipt
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.evaluatePrime
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.prime_never_passes_laws
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.prime_authority_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.prime_grant_refused
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.NoSameness
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.Sameness
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.Nothingness
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.sameness_does_not_entail_eq
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.DemandRecordKind
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.demand_record_kinds_distinct
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.WireCrateId
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.OoutwireEvent
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.WireEvent
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.convertOoutwireEventIfBound
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ooutwire_implicit_bridge_refused
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.ooutwire_and_wire_types_distinct
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.AssemblyRouteSummary
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.cosmosAssemblyLiveSummary
#print axioms AnomalonCosmos.TheLibraryOfBabel.CosmosAssemblyGate.cosmosAssemblyLiveSummary_sound
