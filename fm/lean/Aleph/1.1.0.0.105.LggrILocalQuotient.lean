import Aleph.«1.1.0.0.96.LggrICountGap»
import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrILocalQuotient.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! Exact E4 source kernel/proofs and an invertible adapter to current Omega. -/
namespace WitnessedDifference.LggrILocalQuotient
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source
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


end PrimitiveDifference
end OmegaCore

namespace Source
open PaperAE004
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

theorem local_dashboard_zero_identifies_all_green_and_lggr :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  rfl

theorem global_classifier_not_invariant_on_local_dashboard_zero :
    ¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference isGlobalGreenTriple := by
  intro hcongr
  have hbad := hcongr allGreenTriple lggrTriple
    local_dashboard_zero_identifies_all_green_and_lggr
  change true = false at hbad
  cases hbad

theorem evaluator_defect_not_invariant_on_local_dashboard_zero :
    ¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference tripleEvaluatorDefect := by
  intro hcongr
  have hbad := hcongr allGreenTriple lggrTriple
    local_dashboard_zero_identifies_all_green_and_lggr
  change (0 : Int) = -1 at hbad
  cases hbad

theorem global_classifier_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          OmegaCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Bool,
        ∀ x : EvalTriple,
          F (OmegaCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            isGlobalGreenTriple x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact global_classifier_not_invariant_on_local_dashboard_zero
    (OmegaCore.PrimitiveDifference.invariantFactor_requires_congruence
      localDashboardPrimitiveDifference isGlobalGreenTriple F hF)

theorem evaluator_defect_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          OmegaCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Int,
        ∀ x : EvalTriple,
          F (OmegaCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            tripleEvaluatorDefect x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact evaluator_defect_not_invariant_on_local_dashboard_zero
    (OmegaCore.PrimitiveDifference.invariantFactor_requires_congruence
      localDashboardPrimitiveDifference tripleEvaluatorDefect F hF)


end Source
open Source

theorem E4_local_dashboard_does_not_carry_global_or_delta :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
    (¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference isGlobalGreenTriple) ∧
    (¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference tripleEvaluatorDefect) :=
  ⟨local_dashboard_zero_identifies_all_green_and_lggr,
   global_classifier_not_invariant_on_local_dashboard_zero,
   evaluator_defect_not_invariant_on_local_dashboard_zero⟩


/-- The current Omega carrier uses the conjunction verdict as its only key. -/
def omegaLocalSetoid : Setoid EvaluatorGluingDefect.EvalTriple where
  r := fun x y => EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def fromOmega (t : EvaluatorGluingDefect.EvalTriple) : EvalTriple := ⟨t.e1,t.e2,t.eg⟩

theorem from_toOmega (t : EvalTriple) : fromOmega (toOmega t) = t := by cases t; rfl

theorem to_fromOmega (t : EvaluatorGluingDefect.EvalTriple) : toOmega (fromOmega t) = t := by cases t; rfl

theorem zero_relation_correspondence (x y : EvalTriple) :
    localDashboardPrimitiveDifference.ZeroRel x y ↔ omegaLocalSetoid.r (toOmega x) (toOmega y) := by
  change (isLocalGreenTriple x == isLocalGreenTriple y) = true ↔ _
  simp only [beq_iff_eq,LggrICountGap.source_local]
  exact Iff.rfl

abbrev SourceQuotient := OmegaCore.PrimitiveDifference.ResidualQuotient localDashboardPrimitiveDifference
abbrev OmegaQuotient := Quotient omegaLocalSetoid

def toOmegaQuotient : SourceQuotient → OmegaQuotient :=
  Quotient.lift (fun x => Quotient.mk omegaLocalSetoid (toOmega x))
    (fun x y h => Quotient.sound ((zero_relation_correspondence x y).mp h))

def fromOmegaQuotient : OmegaQuotient → SourceQuotient :=
  Quotient.lift (fun x => OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference (fromOmega x))
    (by
      intro x y h
      apply Quotient.sound
      apply (zero_relation_correspondence _ _).mpr
      simpa only [to_fromOmega] using h)

theorem quotient_to_mk (x : EvalTriple) :
    toOmegaQuotient (OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference x) =
      Quotient.mk omegaLocalSetoid (toOmega x) := rfl

theorem quotient_from_mk (x : EvaluatorGluingDefect.EvalTriple) :
    fromOmegaQuotient (Quotient.mk omegaLocalSetoid x) =
      OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference (fromOmega x) := rfl

theorem quotient_left_inverse (q : SourceQuotient) : fromOmegaQuotient (toOmegaQuotient q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference (fromOmega (toOmega x)) = _
  rw [from_toOmega]
  rfl

theorem quotient_right_inverse (q : OmegaQuotient) : toOmegaQuotient (fromOmegaQuotient q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change Quotient.mk omegaLocalSetoid (toOmega (fromOmega x)) = _
  rw [to_fromOmega]

theorem descent_correspondence {γ : Type} (φ : EvalTriple → γ) :
    (∃ F : SourceQuotient → γ, ∀ x, F (OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference x) = φ x) ↔
      OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid (fun x => φ (fromOmega x)) := by
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨fun q => F (fromOmegaQuotient q),fun x => hF (fromOmega x)⟩
  · rintro ⟨F,hF⟩
    refine ⟨fun q => F (toOmegaQuotient q),?_⟩
    intro x
    have h := hF (toOmega x)
    change F (Quotient.mk omegaLocalSetoid (toOmega x)) = φ x
    simpa only [from_toOmega] using h

theorem global_readout_correspondence (t : EvalTriple) :
    isGlobalGreenTriple t = EvaluatorGluingDefect.gpass (toOmega t) := LggrICountGap.source_global t

theorem delta_readout_correspondence (t : EvalTriple) :
    tripleEvaluatorDefect t = EvaluatorGluingDefect.delta (toOmega t) := LggrICountGap.source_delta t

theorem omega_exact_witness :
    omegaLocalSetoid.r (toOmega allGreenTriple) (toOmega lggrTriple) ∧
    EvaluatorGluingDefect.gpass (toOmega allGreenTriple) ≠ EvaluatorGluingDefect.gpass (toOmega lggrTriple) ∧
    EvaluatorGluingDefect.delta (toOmega allGreenTriple) ≠ EvaluatorGluingDefect.delta (toOmega lggrTriple) :=
  ⟨(zero_relation_correspondence _ _).mp local_dashboard_zero_identifies_all_green_and_lggr,by decide,by decide⟩

theorem omega_global_no_factor :
    ¬ OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid EvaluatorGluingDefect.gpass :=
  OmegaCodex.ZeroEquivalence.unary_no_factor_of_witness _ _ omega_exact_witness.1 omega_exact_witness.2.1

theorem omega_delta_no_factor :
    ¬ OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid EvaluatorGluingDefect.delta :=
  OmegaCodex.ZeroEquivalence.unary_no_factor_of_witness _ _ omega_exact_witness.1 omega_exact_witness.2.2

def omegaLocalReadout : OmegaQuotient → Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaLocalSetoid EvaluatorGluingDefect.loc (fun _ _ h => h)

def sourceLocalReadout : SourceQuotient → Bool :=
  Quotient.lift isLocalGreenTriple (by intro x y h; exact beq_iff_eq.mp h)

def classForLocal (b : Bool) : OmegaQuotient := Quotient.mk omegaLocalSetoid ⟨b,true,false⟩

theorem source_local_readout_mk (x : EvalTriple) :
    sourceLocalReadout (OmegaCore.PrimitiveDifference.classOf localDashboardPrimitiveDifference x) = isLocalGreenTriple x := rfl

theorem local_readout_correspondence (q : SourceQuotient) :
    sourceLocalReadout q = omegaLocalReadout (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact LggrICountGap.source_local x

theorem omega_local_descends :
    OmegaCodex.ZeroEquivalence.UnaryDescends omegaLocalSetoid EvaluatorGluingDefect.loc :=
  (OmegaCodex.ZeroEquivalence.unary_descends_iff _ _).mpr (fun _ _ h => h)

theorem class_readout_left_inverse (b : Bool) : omegaLocalReadout (classForLocal b) = b := by cases b <;> rfl

theorem class_readout_right_inverse (q : OmegaQuotient) : classForLocal (omegaLocalReadout q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  apply Quotient.sound
  change (EvaluatorGluingDefect.loc x && true) = EvaluatorGluingDefect.loc x
  cases EvaluatorGluingDefect.loc x <;> rfl

theorem exact_two_class_boundary : classForLocal false ≠ classForLocal true := by
  intro h
  have hh := congrArg omegaLocalReadout h
  change false = true at hh
  cases hh

end WitnessedDifference.LggrILocalQuotient
