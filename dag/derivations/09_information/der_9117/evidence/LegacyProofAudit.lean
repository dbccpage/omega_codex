import WitnessedDifference.LggrINgdExposure
import WitnessedDifference.LggrILocalQuotient
namespace E13LegacyProofAudit
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
namespace OmegaCore
universe u v w z
structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)


namespace PrimitiveDifference

variable {α : Type u} {β : Type v} {γ η : Type w} {κ : Type z}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_refl (P : PrimitiveDifference α β) :
    ∀ x : α, P.ZeroRel x x :=
  P.zero_refl

theorem zeroRel_symm (P : PrimitiveDifference α β) :
    ∀ {x y : α}, P.ZeroRel x y → P.ZeroRel y x :=
  fun {x y} => P.zero_symm x y

theorem zeroRel_trans (P : PrimitiveDifference α β) :
    ∀ {x y z : α}, P.ZeroRel x y → P.ZeroRel y z → P.ZeroRel x z :=
  fun {x y z} => P.zero_trans x y z

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := zeroRel_refl P
  symm := zeroRel_symm P
  trans := zeroRel_trans P

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := zeroRel_equivalence P

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient (zeroSetoid P)

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk (zeroSetoid P) x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (hxy : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound hxy


def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y


theorem invariantFactor_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    P.InvariantCongruent φ := by
  intro x y hxy
  calc
    φ x = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y


def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (by
      intro x y hxy
      exact hcongr x y hxy)

theorem invariantFactor_classOf
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) (x : α) :
    P.invariantFactor φ hcongr (P.classOf x) = φ x :=
  rfl

theorem invariantFactor_unique
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    F = P.invariantFactor φ hcongr := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change F (P.classOf x) = P.invariantFactor φ hcongr (P.classOf x)
  rw [hF x, invariantFactor_classOf P φ hcongr x]

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩
end PrimitiveDifference
end OmegaCore

def allGreenTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := true }

def lggrTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := false }

def sameLocalGreenDiff (x y : EvalTriple) : Bool :=
  isLocalGreenTriple x == isLocalGreenTriple y

def localDashboardPrimitiveDifference :
    OmegaCore.PrimitiveDifference EvalTriple Bool where
  δ := sameLocalGreenDiff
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

def tripleEvaluatorDefect (t : EvalTriple) : Int :=
  deltaEval t.e1 t.e2 t.eg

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
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem diagnostic_dashboard_refines_local_dashboard
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    localDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      localDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      sameLocalGreenDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hxy ⊢

theorem diagnostic_dashboard_separates_all_green_and_lggr :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  intro h
  simp [
    OmegaCore.PrimitiveDifference.ZeroRel,
    diagnosticDashboardPrimitiveDifference,
    sameDiagnosticDashboardDiff,
    allGreenTriple,
    lggrTriple,
    isLocalGreenTriple,
    isGlobalGreenTriple,
    localProduct,
    b2i
  ] at h

theorem defect_packet_invariant_on_diagnostic_dashboard :
    OmegaCore.PrimitiveDifference.InvariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket := by
  intro x y hxy
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      defectPacket,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hxy ⊢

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

theorem E12_diagnostic_dashboard_factors :
    ∃ F : diagnosticDashboardPrimitiveDifference.ResidualQuotient → DefectPacket,
      ∀ t : EvalTriple, F (diagnosticDashboardPrimitiveDifference.classOf t) = defectPacket t :=
  defect_packet_factors_through_diagnostic_dashboard_quotient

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
  · intro h
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      allGreenTriple,
      localRedGlobalRedTriple,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at h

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

theorem E13_defect_packet_non_sufficiency :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧
    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=
  same_defect_packet_can_have_different_local_and_global_verdicts
#print axioms diagnostic_dashboard_zero_implies_defect_packet_eq
#print axioms defect_packet_eq_does_not_imply_diagnostic_dashboard_zero
#print axioms same_defect_packet_can_have_different_local_and_global_verdicts
#print axioms defect_packet_does_not_determine_local_pass_count
#print axioms defect_packet_does_not_determine_global_verdict
#print axioms E13_defect_packet_non_sufficiency
end E13LegacyProofAudit
