import Aleph.«1.1.0.0.110.LggrIPacketInsufficiency»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIOneBitReconstruction.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIOneBitReconstruction
open WitnessedDifference LggrIPacketInsufficiency LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrILocalQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
namespace Source
def defectPacketWithLocal (t : EvalTriple) : DefectPacket × Bool :=
  (defectPacket t, isLocalGreenTriple t)

def defectPacketWithGlobal (t : EvalTriple) : DefectPacket × Bool :=
  (defectPacket t, isGlobalGreenTriple t)

theorem defect_packet_with_local_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectPacketWithLocal x = defectPacketWithLocal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  change defectPacketWithLocal x = defectPacketWithLocal y ↔ sameDiagnosticDashboardDiff x y = true
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem defect_packet_with_global_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectPacketWithGlobal x = defectPacketWithGlobal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  change defectPacketWithGlobal x = defectPacketWithGlobal y ↔ sameDiagnosticDashboardDiff x y = true
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem defect_packet_plus_local_determines_global
    {x y : EvalTriple}
    (hpacket : defectPacket x = defectPacket y)
    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have hpair : defectPacketWithLocal x = defectPacketWithLocal y := by
    simp [defectPacketWithLocal, hpacket, hlocal]
  have hdiag :=
    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2

theorem defect_packet_plus_global_determines_local
    {x y : EvalTriple}
    (hpacket : defectPacket x = defectPacket y)
    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have hpair : defectPacketWithGlobal x = defectPacketWithGlobal y := by
    simp [defectPacketWithGlobal, hpacket, hglobal]
  have hdiag :=
    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1

theorem defect_packet_with_local_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacketWithLocal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacketWithLocal).2 ?_
  intro x y hxy
  exact
    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy

theorem defect_packet_with_global_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacketWithGlobal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacketWithGlobal).2 ?_
  intro x y hxy
  exact
    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy
end Source
open Source

theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}
    (hPacket : defectPacket x = defectPacket y)
    (hLocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y :=
  defect_packet_plus_local_determines_global hPacket hLocal

def omegaPacketWithLocal (x : EvaluatorGluingDefect.EvalTriple) : DefectPacket × Bool :=
  (omegaPacket x,EvaluatorGluingDefect.loc x)
def omegaPacketWithGlobal (x : EvaluatorGluingDefect.EvalTriple) : DefectPacket × Bool :=
  (omegaPacket x,x.eg)

theorem source_local_pair (x : EvalTriple) :
    defectPacketWithLocal x = omegaPacketWithLocal (toOmega x) :=
  Prod.ext (source_packet x) (LggrIPacketInsufficiency.source_verdicts x).1

theorem source_global_pair (x : EvalTriple) :
    defectPacketWithGlobal x = omegaPacketWithGlobal (toOmega x) :=
  Prod.ext (source_packet x) (LggrIPacketInsufficiency.source_verdicts x).2

theorem omega_packet_plus_local_determines_global {x y : EvaluatorGluingDefect.EvalTriple}
    (hp : omegaPacket x = omegaPacket y) (hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y) :
    x.eg = y.eg :=
  EvaluatorGluingDefect.delta_plus_local_determines_global (congrArg DefectPacket.delta hp) hl

theorem omega_packet_plus_global_determines_local {x y : EvaluatorGluingDefect.EvalTriple}
    (hp : omegaPacket x = omegaPacket y) (hg : x.eg = y.eg) :
    EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y :=
  EvaluatorGluingDefect.delta_plus_global_determines_local (congrArg DefectPacket.delta hp) hg

theorem omega_local_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :
    omegaPacketWithLocal x = omegaPacketWithLocal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by
  constructor
  · intro h
    have hp : omegaPacket x = omegaPacket y := congrArg Prod.fst h
    have hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y := congrArg Prod.snd h
    have hk := (EvaluatorGluingDefect.kind_eq_iff_delta_eq x y).mpr (congrArg DefectPacket.delta hp)
    exact (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mp ⟨hk,hl⟩
  · intro h
    exact Prod.ext (omega_packet_congruent x y h) (congrArg Prod.fst h)

theorem omega_global_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :
    omegaPacketWithGlobal x = omegaPacketWithGlobal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by
  constructor
  · intro h
    have hp : omegaPacket x = omegaPacket y := congrArg Prod.fst h
    have hg : x.eg = y.eg := congrArg Prod.snd h
    have hk := (EvaluatorGluingDefect.kind_eq_iff_delta_eq x y).mpr (congrArg DefectPacket.delta hp)
    exact (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mp ⟨hk,hg⟩
  · intro h
    exact Prod.ext (omega_packet_congruent x y h) (congrArg (fun p : Bool × Bool => p.2) h)

def sourceLocalFactor : SourceQuotient → DefectPacket × Bool :=
  Quotient.lift defectPacketWithLocal (fun x y h => (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h)
def sourceGlobalFactor : SourceQuotient → DefectPacket × Bool :=
  Quotient.lift defectPacketWithGlobal (fun x y h => (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h)
def omegaLocalFactor : OmegaQuotient → DefectPacket × Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid omegaPacketWithLocal
    (fun x y h => (omega_local_pair_iff_diagnostic x y).mpr h)
def omegaGlobalFactor : OmegaQuotient → DefectPacket × Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid omegaPacketWithGlobal
    (fun x y h => (omega_global_pair_iff_diagnostic x y).mpr h)

theorem source_local_factor_mk (x : EvalTriple) :
    sourceLocalFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithLocal x := rfl

theorem source_global_factor_mk (x : EvalTriple) :
    sourceGlobalFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithGlobal x := rfl

theorem omega_local_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :
    omegaLocalFactor (Quotient.mk omegaDiagnosticSetoid x) = omegaPacketWithLocal x := rfl

theorem omega_global_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :
    omegaGlobalFactor (Quotient.mk omegaDiagnosticSetoid x) = omegaPacketWithGlobal x := rfl

theorem local_factor_correspondence (q : SourceQuotient) :
    sourceLocalFactor q = omegaLocalFactor (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  exact source_local_pair

theorem global_factor_correspondence (q : SourceQuotient) :
    sourceGlobalFactor q = omegaGlobalFactor (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  exact source_global_pair

theorem source_local_factor_unique (F : SourceQuotient → DefectPacket × Bool)
    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithLocal x) : F = sourceLocalFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectPacketWithLocal
    (fun x y h => (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF

theorem source_global_factor_unique (F : SourceQuotient → DefectPacket × Bool)
    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithGlobal x) : F = sourceGlobalFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectPacketWithGlobal
    (fun x y h => (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF

theorem source_local_factor_via_omega :
    ∃ F : SourceQuotient → DefectPacket × Bool, ∀ x,
      F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithLocal x :=
  ⟨fun q => omegaLocalFactor (toOmegaQuotient q),fun x => (source_local_pair x).symm⟩

theorem source_global_factor_via_omega :
    ∃ F : SourceQuotient → DefectPacket × Bool, ∀ x,
      F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithGlobal x :=
  ⟨fun q => omegaGlobalFactor (toOmegaQuotient q),fun x => (source_global_pair x).symm⟩

end WitnessedDifference.LggrIOneBitReconstruction
