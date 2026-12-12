import Aleph.«0.8.2.1.3.ReportedLifts»

/-!
# Bundles of classifier, boundary and lift readouts

The structures combine the declared terminal report with lift flags and optional
witness data. The passage interpretation measures its source and target.
-/

namespace ObstructionCore
namespace PrimitiveSpineSummary

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

structure SpineSummary
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P) where
  terminal_packet : PrimitiveTerminalPacket.TerminalPacket C q
  lift_candidate : PrimitiveLiftCandidate.LiftCandidate

structure SpineSummaryWithCertificate
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P) where
  summary : SpineSummary P C S q
  certificate :
    PrimitiveRepairCertificate.RepairCertificate C S P.zeroClass q

theorem spine_raw_phi_noncongruent_blocks_classifier
    (P : PointedPrimitiveDifference α β)
    (phiRaw : α → Nat)
    (hnot :
      ¬ PrimitiveDifference.InvariantCongruent P.toPrimitiveDifference phiRaw) :
    ¬ (∃ C : ObstructionClassifier (PointedResidualQuotient P),
        ∀ x : α,
          C.Phi (PrimitiveDifference.classOf P.toPrimitiveDifference x) =
            phiRaw x) := by
  intro hClassifier
  rcases hClassifier with ⟨C, hPhi⟩
  exact PrimitiveObstructionPipeline.no_phiQuot_if_not_congruent
    P phiRaw hnot ⟨C.Phi, hPhi⟩

theorem spine_repair_boundary_blocks_noRule
    (input : PrimitiveRepairBoundary.RepairBoundaryInput)
    (hPolicy : input.policyAllowed = true)
    (hRule : input.hasRule = false) :
    PrimitiveRepairBoundary.reportedDecision input ≠
      PrimitiveRepairBoundary.RepairBoundaryStatus.repaired := by
  rw [PrimitiveRepairBoundary.missing_rule_routes_noRule
    input hPolicy hRule]
  exact PrimitiveRepairBoundary.noRule_not_repaired

theorem spine_lift_requires_replay_reduction_closure
    (L : PrimitiveLiftCandidate.LiftCandidate) :
    PrimitiveLiftCandidate.IsLicensedLiftCandidate L →
      L.hasReplay = true ∧
        L.reducesPhi = true ∧
        L.preservesClosure = true := by
  intro hLicensed
  exact ⟨
    PrimitiveLiftCandidate.licensed_lift_requires_replay L hLicensed,
    PrimitiveLiftCandidate.licensed_lift_requires_residual_reduction
      L hLicensed,
    PrimitiveLiftCandidate.licensed_lift_requires_closure_preservation
      L hLicensed⟩

theorem spine_lift_certificate_requires_replay_reduction_closure
    (cert : PrimitiveLiftCertificate.LiftCertificate) :
    cert.evidence.replayAvailable ∧
      cert.evidence.residualReduced ∧
      cert.evidence.closurePreserved :=
  ⟨
    PrimitiveLiftCertificate.liftCertificate_implies_replay cert,
    PrimitiveLiftCertificate.liftCertificate_implies_residual_reduction cert,
    PrimitiveLiftCertificate.liftCertificate_implies_closure_preservation cert⟩

theorem summary_terminal_status_matches
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (summary : SpineSummary P C S q) :
    summary.terminal_packet.status = C.terminalize q :=
  PrimitiveTerminalPacket.packet_status_matches_terminalize
    C q summary.terminal_packet

theorem summaryWithCertificate_implies_exact
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (summary : SpineSummaryWithCertificate P C S q) :
    C.IsExactRepair q :=
  summary.certificate.exact_status

theorem summaryWithCertificate_implies_admissible_witnessed_exact
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (summary : SpineSummaryWithCertificate P C S q) :
    PrimitiveAdmissibleRepair.AdmissibleWitnessedExactRepair
      C S P.zeroClass q :=
  PrimitiveRepairCertificate.certificate_implies_admissible_witnessed_exact
    C S P.zeroClass q summary.certificate

end PrimitiveSpineSummary
end ObstructionCore
