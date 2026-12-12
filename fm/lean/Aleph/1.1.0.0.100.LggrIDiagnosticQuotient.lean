import Aleph.«1.1.0.0.107.LggrINgdExposure»
import Aleph.«1.1.0.0.105.LggrILocalQuotient»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIDiagnosticQuotient.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIDiagnosticQuotient
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source LggrILocalQuotient.Source PaperAE004
namespace OmegaCore
universe u v w
export WitnessedDifference.LggrILocalQuotient.OmegaCore (PrimitiveDifference)
namespace PrimitiveDifference
export WitnessedDifference.LggrILocalQuotient.OmegaCore.PrimitiveDifference
  (ZeroRel zeroSetoid ResidualQuotient classOf InvariantCongruent)
variable {α : Type u} {β : Type v} {γ : Type w}
theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ :=
  OmegaCodex.ZeroEquivalence.unary_descends_iff (zeroSetoid P) φ
end PrimitiveDifference
end OmegaCore
namespace Source
structure DefectPacket where
  delta : Int
  ngd : Bool
  pgd : Bool
  zdr : Bool
  egd : Bool
deriving DecidableEq

def sameDiagnosticDashboardDiff (x y : EvalTriple) : Bool :=
  (isLocalGreenTriple x == isLocalGreenTriple y) &&
    (isGlobalGreenTriple x == isGlobalGreenTriple y)

def diagnosticDashboardPrimitiveDifference :
    OmegaCore.PrimitiveDifference EvalTriple Bool where
  δ := sameDiagnosticDashboardDiff
  Zero := fun b => b = true
  zero_refl := by
    intro x
    rcases x with ⟨x1, x2, xg⟩
    cases x1 <;> cases x2 <;> cases xg <;> decide
  zero_symm := by
    intro x y hxy
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases hxy <;> decide
  zero_trans := by
    intro x y z hxy hyz
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    rcases z with ⟨z1, z2, zg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases z1 <;> cases z2 <;> cases zg <;>
      cases hxy <;> cases hyz <;> decide

def defectPacket (t : EvalTriple) : DefectPacket :=
  { delta := tripleEvaluatorDefect t
    ngd := isNGDTriple t
    pgd := isPGDTriple t
    zdr := isZDRTriple t
    egd := isEGDTriple t }

theorem diagnostic_dashboard_zero_iff_same_local_and_global
    (x y : EvalTriple) :
    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔
      isLocalGreenTriple x = isLocalGreenTriple y ∧
        isGlobalGreenTriple x = isGlobalGreenTriple y := by
  change sameDiagnosticDashboardDiff x y = true ↔ _
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;> decide

theorem diagnostic_dashboard_refines_local_dashboard
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    localDashboardPrimitiveDifference.ZeroRel x y := by
  revert hxy
  change sameDiagnosticDashboardDiff x y = true → sameLocalGreenDiff x y = true
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;> decide

theorem diagnostic_dashboard_separates_all_green_and_lggr :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  change ¬ (sameDiagnosticDashboardDiff allGreenTriple lggrTriple = true)
  decide

theorem defect_packet_invariant_on_diagnostic_dashboard :
    OmegaCore.PrimitiveDifference.InvariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket := by
  intro x y
  change sameDiagnosticDashboardDiff x y = true → _
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;> decide

theorem defect_packet_factors_through_diagnostic_dashboard_quotient :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacket x := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket).2
      defect_packet_invariant_on_diagnostic_dashboard
end Source
open Source

theorem E12_diagnostic_dashboard_factors :
    ∃ F : diagnosticDashboardPrimitiveDifference.ResidualQuotient → DefectPacket,
      ∀ t : EvalTriple, F (diagnosticDashboardPrimitiveDifference.classOf t) = defectPacket t :=
  defect_packet_factors_through_diagnostic_dashboard_quotient


def omegaDiagnosticSetoid : Setoid EvaluatorGluingDefect.EvalTriple where
  r := fun x y => EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def omegaPacket (t : EvaluatorGluingDefect.EvalTriple) : DefectPacket :=
  ⟨EvaluatorGluingDefect.delta t, EvaluatorGluingDefect.ngd t,
   EvaluatorGluingDefect.pgd t, EvaluatorGluingDefect.zdr t, EvaluatorGluingDefect.nz t⟩

theorem source_packet (t : EvalTriple) : defectPacket t = omegaPacket (toOmega t) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem source_relation (x y : EvalTriple) :
    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔
      omegaDiagnosticSetoid.r (toOmega x) (toOmega y) := by
  change sameDiagnosticDashboardDiff x y = true ↔ EvaluatorGluingDefect.diagClass (toOmega x) = EvaluatorGluingDefect.diagClass (toOmega y)
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem omega_packet_congruent :
    OmegaCodex.ZeroEquivalence.UnaryCongruent omegaDiagnosticSetoid omegaPacket := by
  intro x y h
  have hd := EvaluatorGluingDefect.delta_determined_by_diag_class h
  have hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y := congrArg Prod.fst h
  have hg : x.eg = y.eg := congrArg Prod.snd h
  simp only [omegaPacket, EvaluatorGluingDefect.ngd, EvaluatorGluingDefect.pgd,
    EvaluatorGluingDefect.zdr, EvaluatorGluingDefect.nz, hd, hl, hg]

abbrev SourceQuotient := OmegaCore.PrimitiveDifference.ResidualQuotient diagnosticDashboardPrimitiveDifference
abbrev OmegaQuotient := Quotient omegaDiagnosticSetoid

def toOmegaQuotient : SourceQuotient → OmegaQuotient :=
  Quotient.lift (fun x => Quotient.mk omegaDiagnosticSetoid (toOmega x))
    (fun x y h => Quotient.sound ((source_relation x y).mp h))

def fromOmegaQuotient : OmegaQuotient → SourceQuotient :=
  Quotient.lift (fun x => OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (WitnessedDifference.LggrILocalQuotient.fromOmega x))
    (by
      intro x y h
      apply Quotient.sound
      apply (source_relation _ _).mpr
      simpa only [WitnessedDifference.LggrILocalQuotient.to_fromOmega] using h)

theorem quotient_to_mk (x : EvalTriple) :
    toOmegaQuotient (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) =
      Quotient.mk omegaDiagnosticSetoid (toOmega x) := rfl

theorem quotient_from_mk (x : EvaluatorGluingDefect.EvalTriple) :
    fromOmegaQuotient (Quotient.mk omegaDiagnosticSetoid x) =
      OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (WitnessedDifference.LggrILocalQuotient.fromOmega x) := rfl

theorem quotient_left_inverse (q : SourceQuotient) : fromOmegaQuotient (toOmegaQuotient q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (WitnessedDifference.LggrILocalQuotient.fromOmega (toOmega x)) = _
  rw [WitnessedDifference.LggrILocalQuotient.from_toOmega]
  rfl

theorem quotient_right_inverse (q : OmegaQuotient) : toOmegaQuotient (fromOmegaQuotient q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change Quotient.mk omegaDiagnosticSetoid (toOmega (WitnessedDifference.LggrILocalQuotient.fromOmega x)) = _
  rw [WitnessedDifference.LggrILocalQuotient.to_fromOmega]

def sourceFactor : SourceQuotient → DefectPacket :=
  Quotient.lift defectPacket defect_packet_invariant_on_diagnostic_dashboard

def omegaFactor : OmegaQuotient → DefectPacket :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid omegaPacket omega_packet_congruent

theorem source_factor_mk (x : EvalTriple) :
    sourceFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacket x := rfl

theorem omega_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :
    omegaFactor (Quotient.mk omegaDiagnosticSetoid x) = omegaPacket x := rfl

theorem factor_correspondence (q : SourceQuotient) : sourceFactor q = omegaFactor (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact source_packet x

theorem source_factor_unique (F : SourceQuotient → DefectPacket)
    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacket x) :
    F = sourceFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference)
    defectPacket defect_packet_invariant_on_diagnostic_dashboard F hF

theorem omega_factor_unique (F : OmegaQuotient → DefectPacket)
    (hF : ∀ x, F (Quotient.mk omegaDiagnosticSetoid x) = omegaPacket x) : F = omegaFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique omegaDiagnosticSetoid omegaPacket omega_packet_congruent F hF

theorem omega_packet_descends : OmegaCodex.ZeroEquivalence.UnaryDescends omegaDiagnosticSetoid omegaPacket :=
  (OmegaCodex.ZeroEquivalence.unary_descends_iff _ _).mpr omega_packet_congruent

theorem source_factor_via_omega :
    ∃ F : SourceQuotient → DefectPacket,
      ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacket x :=
  ⟨fun q => omegaFactor (toOmegaQuotient q),fun x => (source_packet x).symm⟩

end WitnessedDifference.LggrIDiagnosticQuotient
