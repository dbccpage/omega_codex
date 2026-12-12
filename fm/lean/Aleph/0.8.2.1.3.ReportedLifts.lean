import Aleph.«0.8.2.1.2.ReportedBoundaries»

/-!
# Lift flags, supplied claims, and comparison of residual tuples

A lift record proves its chosen propositions. The rollback rule compares
candidate residual tuples lexicographically. The zero assignment returns
`(0, 0, none)` for every pair of input counters.
-/

namespace ObstructionCore
namespace PrimitiveLiftCandidate

universe u v

variable {α : Type u} {β : Type v}

structure RawClassCarrier
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P) where
  raw : α
  class_eq : PrimitiveDifference.classOf P.toPrimitiveDifference raw = q
  packet : PrimitiveTerminalPacket.TerminalPacket C q

def rawCarrierFromRaw
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (x : α) :
    RawClassCarrier P C
      (PrimitiveDifference.classOf P.toPrimitiveDifference x) where
  raw := x
  class_eq := rfl
  packet := PrimitiveTerminalPacket.packetFor C
    (PrimitiveDifference.classOf P.toPrimitiveDifference x)

theorem rawCarrier_class_eq
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (carrier : RawClassCarrier P C q) :
    PrimitiveDifference.classOf P.toPrimitiveDifference carrier.raw = q :=
  carrier.class_eq

theorem rawCarrier_packet_status_matches
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (carrier : RawClassCarrier P C q) :
    carrier.packet.status = C.terminalize q :=
  PrimitiveTerminalPacket.packet_status_matches_terminalize
    C q carrier.packet

structure LiftCandidate where
  hasSourceObstruction : Bool
  hasNewCarrier : Bool
  hasReplay : Bool
  reducesPhi : Bool
  preservesClosure : Bool

def IsLicensedLiftCandidate (L : LiftCandidate) : Prop :=
  L.hasSourceObstruction = true ∧
    L.hasNewCarrier = true ∧
    L.hasReplay = true ∧
    L.reducesPhi = true ∧
    L.preservesClosure = true

theorem licensed_lift_iff_all_fields_true
    (L : LiftCandidate) :
    IsLicensedLiftCandidate L ↔
      L.hasSourceObstruction = true ∧
      L.hasNewCarrier = true ∧
      L.hasReplay = true ∧
      L.reducesPhi = true ∧
      L.preservesClosure = true :=
  Iff.rfl

theorem licensed_lift_requires_source_obstruction
    (L : LiftCandidate) :
    IsLicensedLiftCandidate L → L.hasSourceObstruction = true :=
  fun h => h.1

theorem licensed_lift_requires_new_carrier
    (L : LiftCandidate) :
    IsLicensedLiftCandidate L → L.hasNewCarrier = true :=
  fun h => h.2.1

theorem licensed_lift_requires_replay
    (L : LiftCandidate) :
    IsLicensedLiftCandidate L → L.hasReplay = true :=
  fun h => h.2.2.1

theorem licensed_lift_requires_residual_reduction
    (L : LiftCandidate) :
    IsLicensedLiftCandidate L → L.reducesPhi = true :=
  fun h => h.2.2.2.1

theorem licensed_lift_requires_closure_preservation
    (L : LiftCandidate) :
    IsLicensedLiftCandidate L → L.preservesClosure = true :=
  fun h => h.2.2.2.2

theorem missing_source_obstruction_blocks_lift
    (L : LiftCandidate)
    (hSource : L.hasSourceObstruction = false) :
    ¬ IsLicensedLiftCandidate L := by
  intro hLicensed
  unfold IsLicensedLiftCandidate at hLicensed
  rw [hSource] at hLicensed
  cases hLicensed.1

theorem missing_new_carrier_blocks_lift
    (L : LiftCandidate)
    (hCarrier : L.hasNewCarrier = false) :
    ¬ IsLicensedLiftCandidate L := by
  intro hLicensed
  unfold IsLicensedLiftCandidate at hLicensed
  rw [hCarrier] at hLicensed
  cases hLicensed.2.1

theorem missing_replay_blocks_lift
    (L : LiftCandidate)
    (hReplay : L.hasReplay = false) :
    ¬ IsLicensedLiftCandidate L := by
  intro hLicensed
  unfold IsLicensedLiftCandidate at hLicensed
  rw [hReplay] at hLicensed
  cases hLicensed.2.2.1

theorem missing_reduction_blocks_lift
    (L : LiftCandidate)
    (hReduction : L.reducesPhi = false) :
    ¬ IsLicensedLiftCandidate L := by
  intro hLicensed
  unfold IsLicensedLiftCandidate at hLicensed
  rw [hReduction] at hLicensed
  cases hLicensed.2.2.2.1

theorem missing_closure_preservation_blocks_lift
    (L : LiftCandidate)
    (hClosure : L.preservesClosure = false) :
    ¬ IsLicensedLiftCandidate L := by
  intro hLicensed
  unfold IsLicensedLiftCandidate at hLicensed
  rw [hClosure] at hLicensed
  cases hLicensed.2.2.2.2

def strictly_improves (p1 g1 : Nat) (x1 : Option Nat) (p2 g2 : Nat) (x2 : Option Nat) : Prop :=
  p2 < p1 ∨
  (p2 = p1 ∧ g2 < g1) ∨
  (p2 = p1 ∧ g2 = g1 ∧ (match x1, x2 with | some v1, some v2 => v2 < v1 | _, _ => False))

instance (x1 x2 : Option Nat) : Decidable (match x1, x2 with | some v1, some v2 => v2 < v1 | _, _ => False) := by
  cases x1 <;> cases x2 <;> simp <;> infer_instance

instance (p1 g1 : Nat) (x1 : Option Nat) (p2 g2 : Nat) (x2 : Option Nat) : Decidable (strictly_improves p1 g1 x1 p2 g2 x2) := by
  unfold strictly_improves
  infer_instance

theorem strictly_improves_irreflexive (p g : Nat) (x : Option Nat) :
    ¬ strictly_improves p g x p g x := by
  intro h
  unfold strictly_improves at h
  rcases h with h1 | h2 | h3
  · exact Nat.lt_irrefl p h1
  · exact Nat.lt_irrefl g h2.2
  · have hx := h3.2.2
    cases hx_opt : x
    · simp [hx_opt] at hx
    · simp [hx_opt] at hx

theorem strictly_improves_transitive
    {p1 g1 p2 g2 p3 g3 : Nat} {x1 x2 x3 : Option Nat}
    (h12 : strictly_improves p1 g1 x1 p2 g2 x2)
    (h23 : strictly_improves p2 g2 x2 p3 g3 x3) :
    strictly_improves p1 g1 x1 p3 g3 x3 := by
  unfold strictly_improves at h12 h23 ⊢
  rcases h12 with hp12 | ⟨heq12, hg12⟩ | ⟨heq12, heqg12, hx12⟩
  · rcases h23 with hp23 | ⟨heq23, hg23⟩ | ⟨heq23, heqg23, hx23⟩
    · left; exact Nat.lt_trans hp23 hp12
    · left; rw [heq23]; exact hp12
    · left; rw [heq23]; exact hp12
  · rcases h23 with hp23 | ⟨heq23, hg23⟩ | ⟨heq23, heqg23, hx23⟩
    · left; rw [heq12] at hp23; exact hp23
    · right; left; constructor
      · rw [heq23, heq12]
      · exact Nat.lt_trans hg23 hg12
    · right; left; constructor
      · rw [heq23, heq12]
      · rw [heqg23]; exact hg12
  · rcases h23 with hp23 | ⟨heq23, hg23⟩ | ⟨heq23, heqg23, hx23⟩
    · left; rw [heq12] at hp23; exact hp23
    · right; left; constructor
      · rw [heq23, heq12]
      · rw [heqg12] at hg23; exact hg23
    · right; right; constructor
      · rw [heq23, heq12]
      · constructor
        · rw [heqg23, heqg12]
        · cases hx1_opt : x1 <;> cases hx2_opt : x2 <;> cases hx3_opt : x3 <;>
            first
            | { simp [hx1_opt, hx2_opt, hx3_opt] at hx12 hx23; done }
            | { simp [hx1_opt, hx2_opt, hx3_opt] at hx12 hx23 ⊢; exact Nat.lt_trans hx23 hx12 }


structure EvaluationResult where
  phi_after : Nat
  gamma_after : Nat
  xi_after : Option Nat

set_option linter.unusedVariables false in
def assignedZeroResult (p_before g_before : Nat) : EvaluationResult where
  phi_after := 0
  gamma_after := 0
  xi_after := none

theorem assignedZeroResult_phi (p_before g_before : Nat) :
    (assignedZeroResult p_before g_before).phi_after = 0 :=
  rfl

theorem assignedZeroResult_fields (p g : Nat) :
    (assignedZeroResult p g).phi_after = 0 ∧
    (assignedZeroResult p g).gamma_after = 0 ∧
    (assignedZeroResult p g).xi_after = none :=
  ⟨rfl, rfl, rfl⟩

def rollback (p_before g_before : Nat) (x_before : Option Nat) (res : EvaluationResult) : EvaluationResult :=
  if strictly_improves p_before g_before x_before res.phi_after res.gamma_after res.xi_after then
    res
  else
    ⟨p_before, g_before, x_before⟩

theorem rollback_fixed_point_of_rejected
    (p_before g_before : Nat) (x_before : Option Nat) (res : EvaluationResult)
    (h_reject : ¬ strictly_improves p_before g_before x_before res.phi_after res.gamma_after res.xi_after) :
    rollback p_before g_before x_before res = ⟨p_before, g_before, x_before⟩ := by
  unfold rollback
  simp [h_reject]

end PrimitiveLiftCandidate
end ObstructionCore

namespace ObstructionCore
namespace PrimitiveLiftCertificate

structure LiftEvidence where
  sourceObstruction : Prop
  newCarrierDeclared : Prop
  replayAvailable : Prop
  residualReduced : Prop
  closurePreserved : Prop

structure LiftCertificate where
  evidence : LiftEvidence
  source_obstruction : evidence.sourceObstruction
  new_carrier : evidence.newCarrierDeclared
  replay : evidence.replayAvailable
  reduction : evidence.residualReduced
  closure : evidence.closurePreserved

def HasLiftCertificate (evidence : LiftEvidence) : Prop :=
  Nonempty { cert : LiftCertificate // cert.evidence = evidence }

/-- For a fixed set of caller-selected claims the record exists exactly when
all five claims hold. An execution interpretation specifies how those claims
describe the source, step and target. -/
theorem hasLift_iff_fields (e : LiftEvidence) :
    HasLiftCertificate e ↔ e.sourceObstruction ∧ e.newCarrierDeclared ∧
      e.replayAvailable ∧ e.residualReduced ∧ e.closurePreserved := by
  constructor
  · rintro ⟨⟨cert, same⟩⟩
    rw [← same]
    exact ⟨cert.source_obstruction, cert.new_carrier, cert.replay, cert.reduction, cert.closure⟩
  · rintro ⟨source, carrier, replay, reduced, preserved⟩
    exact ⟨⟨⟨e, source, carrier, replay, reduced, preserved⟩, rfl⟩⟩

namespace LiftCertificate

def toCandidate (_cert : LiftCertificate) :
    PrimitiveLiftCandidate.LiftCandidate where
  hasSourceObstruction := true
  hasNewCarrier := true
  hasReplay := true
  reducesPhi := true
  preservesClosure := true

end LiftCertificate

theorem liftCertificate_implies_source_obstruction
    (cert : LiftCertificate) :
    cert.evidence.sourceObstruction :=
  cert.source_obstruction

theorem liftCertificate_implies_new_carrier
    (cert : LiftCertificate) :
    cert.evidence.newCarrierDeclared :=
  cert.new_carrier

theorem liftCertificate_implies_replay
    (cert : LiftCertificate) :
    cert.evidence.replayAvailable :=
  cert.replay

theorem liftCertificate_implies_residual_reduction
    (cert : LiftCertificate) :
    cert.evidence.residualReduced :=
  cert.reduction

theorem liftCertificate_implies_closure_preservation
    (cert : LiftCertificate) :
    cert.evidence.closurePreserved :=
  cert.closure

theorem liftCertificate_toCandidate_is_licensed
    (cert : LiftCertificate) :
    PrimitiveLiftCandidate.IsLicensedLiftCandidate cert.toCandidate :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem licensed_boolean_candidate_is_not_certificate
    (L : PrimitiveLiftCandidate.LiftCandidate)
    (_hLicensed : PrimitiveLiftCandidate.IsLicensedLiftCandidate L) :
    ∃ evidence : LiftEvidence, ¬ HasLiftCertificate evidence := by
  let evidence : LiftEvidence := {
    sourceObstruction := True
    newCarrierDeclared := True
    replayAvailable := False
    residualReduced := True
    closurePreserved := True
  }
  refine ⟨evidence, ?_⟩
  intro hCert
  cases hCert with
  | intro cert =>
      have hReplay : evidence.replayAvailable := by
        rw [← cert.property]
        exact cert.val.replay
      exact hReplay

theorem no_lift_certificate_without_replay
    (evidence : LiftEvidence)
    (hNoReplay : ¬ evidence.replayAvailable) :
    ¬ HasLiftCertificate evidence :=
  fun cert => hNoReplay ((hasLift_iff_fields evidence).mp cert).2.2.1

theorem no_lift_certificate_without_reduction
    (evidence : LiftEvidence)
    (hNoReduction : ¬ evidence.residualReduced) :
    ¬ HasLiftCertificate evidence :=
  fun cert => hNoReduction ((hasLift_iff_fields evidence).mp cert).2.2.2.1

theorem no_lift_certificate_without_closure
    (evidence : LiftEvidence)
    (hNoClosure : ¬ evidence.closurePreserved) :
    ¬ HasLiftCertificate evidence :=
  fun cert => hNoClosure ((hasLift_iff_fields evidence).mp cert).2.2.2.2

end PrimitiveLiftCertificate
end ObstructionCore
