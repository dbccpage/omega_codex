import Aleph.«1.1.0.0.109.LggrIOneBitReconstruction»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIDefectKindNormalForm.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIDefectKindNormalForm
open WitnessedDifference LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrILocalQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
namespace Source
inductive DefectKind where
  | ngd
  | pgd
  | zdr
deriving DecidableEq, Repr

def defectKind (t : EvalTriple) : DefectKind :=
  if isNGDTriple t then
    DefectKind.ngd
  else if isPGDTriple t then
    DefectKind.pgd
  else
    DefectKind.zdr

def defectKindWithLocal (t : EvalTriple) : DefectKind × Bool :=
  (defectKind t, isLocalGreenTriple t)

def defectKindWithGlobal (t : EvalTriple) : DefectKind × Bool :=
  (defectKind t, isGlobalGreenTriple t)

theorem defect_packet_eq_iff_defect_kind_eq
    (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem defect_kind_with_local_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectKindWithLocal x = defectKindWithLocal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  change defectKindWithLocal x = defectKindWithLocal y ↔ sameDiagnosticDashboardDiff x y = true
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem defect_kind_with_global_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectKindWithGlobal x = defectKindWithGlobal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  change defectKindWithGlobal x = defectKindWithGlobal y ↔ sameDiagnosticDashboardDiff x y = true
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem defect_kind_plus_local_determines_global
    {x y : EvalTriple}
    (hkind : defectKind x = defectKind y)
    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have hpair : defectKindWithLocal x = defectKindWithLocal y := by
    simp [defectKindWithLocal, hkind, hlocal]
  have hdiag :=
    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2

theorem defect_kind_plus_global_determines_local
    {x y : EvalTriple}
    (hkind : defectKind x = defectKind y)
    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have hpair : defectKindWithGlobal x = defectKindWithGlobal y := by
    simp [defectKindWithGlobal, hkind, hglobal]
  have hdiag :=
    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1

theorem defect_kind_with_local_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectKindWithLocal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectKindWithLocal).2 ?_
  intro x y hxy
  exact
    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy

theorem defect_kind_with_global_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectKindWithGlobal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectKindWithGlobal).2 ?_
  intro x y hxy
  exact
    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy
end Source
open Source

theorem E15_defect_packet_eq_iff_defect_kind_eq (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y :=
  defect_packet_eq_iff_defect_kind_eq x y

def toOmegaKind : DefectKind → EvaluatorGluingDefect.DefectKind
  | .ngd => .negative
  | .pgd => .positive
  | .zdr => .zero

def fromOmegaKind : EvaluatorGluingDefect.DefectKind → DefectKind
  | .negative => .ngd
  | .positive => .pgd
  | .zero => .zdr

theorem kind_left_inverse (k : DefectKind) : fromOmegaKind (toOmegaKind k) = k := by
  cases k <;> rfl

theorem kind_right_inverse (k : EvaluatorGluingDefect.DefectKind) : toOmegaKind (fromOmegaKind k) = k := by
  cases k <;> rfl

theorem kind_correspondence (x : EvalTriple) :
    toOmegaKind (defectKind x) = EvaluatorGluingDefect.kindOf (toOmega x) := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem packet_equivalence_via_omega (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y := by
  constructor
  · intro h
    have hk := (LggrIPacketInsufficiency.source_packet_eq_iff_omega_kind x y).mp h
    rw [← kind_correspondence,← kind_correspondence] at hk
    have hh := congrArg fromOmegaKind hk
    simpa only [kind_left_inverse] using hh
  · intro h
    apply (LggrIPacketInsufficiency.source_packet_eq_iff_omega_kind x y).mpr
    rw [← kind_correspondence,← kind_correspondence,h]

def toOmegaPair (p : DefectKind × Bool) : EvaluatorGluingDefect.DefectKind × Bool :=
  (toOmegaKind p.1,p.2)
def fromOmegaPair (p : EvaluatorGluingDefect.DefectKind × Bool) : DefectKind × Bool :=
  (fromOmegaKind p.1,p.2)
def omegaKindWithLocal (x : EvaluatorGluingDefect.EvalTriple) : EvaluatorGluingDefect.DefectKind × Bool :=
  (EvaluatorGluingDefect.kindOf x,EvaluatorGluingDefect.loc x)
def omegaKindWithGlobal (x : EvaluatorGluingDefect.EvalTriple) : EvaluatorGluingDefect.DefectKind × Bool :=
  (EvaluatorGluingDefect.kindOf x,x.eg)

theorem pair_left_inverse (p : DefectKind × Bool) : fromOmegaPair (toOmegaPair p) = p :=
  Prod.ext (kind_left_inverse p.1) rfl

theorem source_local_pair (x : EvalTriple) :
    toOmegaPair (defectKindWithLocal x) = omegaKindWithLocal (toOmega x) :=
  Prod.ext (kind_correspondence x) (LggrIPacketInsufficiency.source_verdicts x).1

theorem source_global_pair (x : EvalTriple) :
    toOmegaPair (defectKindWithGlobal x) = omegaKindWithGlobal (toOmega x) :=
  Prod.ext (kind_correspondence x) (LggrIPacketInsufficiency.source_verdicts x).2

theorem source_local_reconstruction_via_omega {x y : EvalTriple}
    (hk : defectKind x = defectKind y) (hl : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have ko : EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by
    rw [← kind_correspondence,← kind_correspondence,hk]
  have lo := (LggrIPacketInsufficiency.source_verdicts x).1.symm.trans
    (hl.trans (LggrIPacketInsufficiency.source_verdicts y).1)
  have go := EvaluatorGluingDefect.delta_plus_local_determines_global
    ((EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).mp ko) lo
  exact (LggrIPacketInsufficiency.source_verdicts x).2.trans
    (go.trans (LggrIPacketInsufficiency.source_verdicts y).2.symm)

theorem source_global_reconstruction_via_omega {x y : EvalTriple}
    (hk : defectKind x = defectKind y) (hg : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have ko : EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by
    rw [← kind_correspondence,← kind_correspondence,hk]
  have go := (LggrIPacketInsufficiency.source_verdicts x).2.symm.trans
    (hg.trans (LggrIPacketInsufficiency.source_verdicts y).2)
  have lo := EvaluatorGluingDefect.delta_plus_global_determines_local
    ((EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).mp ko) go
  exact (LggrIPacketInsufficiency.source_verdicts x).1.trans
    (lo.trans (LggrIPacketInsufficiency.source_verdicts y).1.symm)

theorem omega_local_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :
    omegaKindWithLocal x = omegaKindWithLocal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by
  constructor
  · intro h
    exact (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro h
    have hh := (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mpr h
    exact Prod.ext hh.1 hh.2

theorem omega_global_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :
    omegaKindWithGlobal x = omegaKindWithGlobal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by
  constructor
  · intro h
    exact (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro h
    have hh := (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mpr h
    exact Prod.ext hh.1 hh.2

def sourceLocalFactor : SourceQuotient → DefectKind × Bool :=
  Quotient.lift defectKindWithLocal (fun x y h => (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h)
def sourceGlobalFactor : SourceQuotient → DefectKind × Bool :=
  Quotient.lift defectKindWithGlobal (fun x y h => (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h)
def omegaLocalFactor : OmegaQuotient → EvaluatorGluingDefect.DefectKind × Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid omegaKindWithLocal
    (fun x y h => (omega_local_pair_iff_diagnostic x y).mpr h)
def omegaGlobalFactor : OmegaQuotient → EvaluatorGluingDefect.DefectKind × Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid omegaKindWithGlobal
    (fun x y h => (omega_global_pair_iff_diagnostic x y).mpr h)

theorem source_local_factor_mk (x : EvalTriple) :
    sourceLocalFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithLocal x := rfl

theorem source_global_factor_mk (x : EvalTriple) :
    sourceGlobalFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithGlobal x := rfl

theorem omega_local_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :
    omegaLocalFactor (Quotient.mk omegaDiagnosticSetoid x) = omegaKindWithLocal x := rfl

theorem omega_global_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :
    omegaGlobalFactor (Quotient.mk omegaDiagnosticSetoid x) = omegaKindWithGlobal x := rfl

theorem local_factor_correspondence (q : SourceQuotient) :
    toOmegaPair (sourceLocalFactor q) = omegaLocalFactor (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  exact source_local_pair

theorem global_factor_correspondence (q : SourceQuotient) :
    toOmegaPair (sourceGlobalFactor q) = omegaGlobalFactor (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  exact source_global_pair

theorem source_local_factor_unique (F : SourceQuotient → DefectKind × Bool)
    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithLocal x) : F = sourceLocalFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectKindWithLocal
    (fun x y h => (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF

theorem source_global_factor_unique (F : SourceQuotient → DefectKind × Bool)
    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithGlobal x) : F = sourceGlobalFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectKindWithGlobal
    (fun x y h => (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF

theorem source_local_factor_via_omega :
    ∃ F : SourceQuotient → DefectKind × Bool, ∀ x,
      F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithLocal x := by
  refine ⟨fun q => fromOmegaPair (omegaLocalFactor (toOmegaQuotient q)),?_⟩
  intro x
  change fromOmegaPair (omegaKindWithLocal (toOmega x)) = defectKindWithLocal x
  rw [← source_local_pair,pair_left_inverse]

theorem source_global_factor_via_omega :
    ∃ F : SourceQuotient → DefectKind × Bool, ∀ x,
      F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithGlobal x := by
  refine ⟨fun q => fromOmegaPair (omegaGlobalFactor (toOmegaQuotient q)),?_⟩
  intro x
  change fromOmegaPair (omegaKindWithGlobal (toOmega x)) = defectKindWithGlobal x
  rw [← source_global_pair,pair_left_inverse]

end WitnessedDifference.LggrIDefectKindNormalForm
