import Aleph.«1.1.0.0.100.LggrIDiagnosticQuotient»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIPacketInsufficiency.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIPacketInsufficiency
open WitnessedDifference LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrILocalQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source PaperAE004
namespace Source
def localRedGlobalRedTriple : EvalTriple :=
  { e1 := false, e2 := false, eg := false }

theorem diagnostic_dashboard_zero_implies_defect_packet_eq
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    defectPacket x = defectPacket y :=
  defect_packet_invariant_on_diagnostic_dashboard x y hxy

theorem defect_packet_eq_does_not_imply_diagnostic_dashboard_zero :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  refine ⟨allGreenTriple, localRedGlobalRedTriple, ?_, ?_⟩
  · rfl
  · change ¬ (sameDiagnosticDashboardDiff allGreenTriple localRedGlobalRedTriple = true)
    decide

theorem same_defect_packet_can_have_different_local_and_global_verdicts :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
      isLocalGreenTriple allGreenTriple ≠
        isLocalGreenTriple localRedGlobalRedTriple ∧
      isGlobalGreenTriple allGreenTriple ≠
        isGlobalGreenTriple localRedGlobalRedTriple := by
  decide

theorem defect_packet_does_not_determine_local_pass_count :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        isLocalGreenTriple x ≠ isLocalGreenTriple y := by
  exact
    ⟨allGreenTriple,
      localRedGlobalRedTriple,
      by decide,
      by decide⟩

theorem defect_packet_does_not_determine_global_verdict :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by
  exact
    ⟨allGreenTriple,
      localRedGlobalRedTriple,
      by decide,
      by decide⟩
end Source
open Source

theorem E13_defect_packet_non_sufficiency :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧
    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=
  same_defect_packet_can_have_different_local_and_global_verdicts

theorem omega_packet_eq_iff_delta_eq (x y : EvaluatorGluingDefect.EvalTriple) :
    omegaPacket x = omegaPacket y ↔ EvaluatorGluingDefect.delta x = EvaluatorGluingDefect.delta y := by
  constructor
  · intro h; exact congrArg DefectPacket.delta h
  · rcases x with ⟨a,b,c⟩
    rcases y with ⟨d,e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem source_packet_eq_iff_omega_kind (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔
      EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by
  rw [source_packet, source_packet, omega_packet_eq_iff_delta_eq]
  exact (EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).symm

theorem omega_packet_not_determine_local :
    ∃ x y : EvaluatorGluingDefect.EvalTriple, omegaPacket x = omegaPacket y ∧
      EvaluatorGluingDefect.loc x ≠ EvaluatorGluingDefect.loc y := by
  obtain ⟨x,y,hd,hl⟩ := EvaluatorGluingDefect.delta_not_determine_local
  exact ⟨x,y,(omega_packet_eq_iff_delta_eq x y).mpr hd,hl⟩

theorem omega_packet_not_determine_global :
    ∃ x y : EvaluatorGluingDefect.EvalTriple, omegaPacket x = omegaPacket y ∧ x.eg ≠ y.eg := by
  obtain ⟨x,y,hd,hg⟩ := EvaluatorGluingDefect.delta_not_determine_global
  exact ⟨x,y,(omega_packet_eq_iff_delta_eq x y).mpr hd,hg⟩

theorem source_verdicts (x : EvalTriple) :
    isLocalGreenTriple x = EvaluatorGluingDefect.loc (toOmega x) ∧
      isGlobalGreenTriple x = (toOmega x).eg := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem omega_exact_witness :
    omegaPacket (toOmega allGreenTriple) = omegaPacket (toOmega localRedGlobalRedTriple) ∧
    EvaluatorGluingDefect.loc (toOmega allGreenTriple) ≠ EvaluatorGluingDefect.loc (toOmega localRedGlobalRedTriple) ∧
    (toOmega allGreenTriple).eg ≠ (toOmega localRedGlobalRedTriple).eg := by
  have h := E13_defect_packet_non_sufficiency
  rw [source_packet,source_packet] at h
  rw [(source_verdicts allGreenTriple).1,(source_verdicts localRedGlobalRedTriple).1,
    (source_verdicts allGreenTriple).2,(source_verdicts localRedGlobalRedTriple).2] at h
  exact h

theorem source_local_no_factor :
    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvalTriple, F (defectPacket x) = isLocalGreenTriple x := by
  intro ⟨F,hF⟩
  obtain ⟨x,y,hp,hl⟩ := defect_packet_does_not_determine_local_pass_count
  exact hl ((hF x).symm.trans ((congrArg F hp).trans (hF y)))

theorem source_global_no_factor :
    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvalTriple, F (defectPacket x) = isGlobalGreenTriple x := by
  intro ⟨F,hF⟩
  obtain ⟨x,y,hp,hg⟩ := defect_packet_does_not_determine_global_verdict
  exact hg ((hF x).symm.trans ((congrArg F hp).trans (hF y)))

theorem omega_local_no_factor :
    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvaluatorGluingDefect.EvalTriple, F (omegaPacket x) = EvaluatorGluingDefect.loc x := by
  intro ⟨F,hF⟩
  obtain ⟨x,y,hp,hl⟩ := omega_packet_not_determine_local
  exact hl ((hF x).symm.trans ((congrArg F hp).trans (hF y)))

theorem omega_global_no_factor :
    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvaluatorGluingDefect.EvalTriple, F (omegaPacket x) = x.eg := by
  intro ⟨F,hF⟩
  obtain ⟨x,y,hp,hg⟩ := omega_packet_not_determine_global
  exact hg ((hF x).symm.trans ((congrArg F hp).trans (hF y)))

end WitnessedDifference.LggrIPacketInsufficiency
