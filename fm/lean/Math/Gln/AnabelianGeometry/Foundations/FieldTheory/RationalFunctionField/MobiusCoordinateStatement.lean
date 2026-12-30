import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def MoebiusCoordinateClosure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Subfield (HE.Cl (RatFunc (ZMod p)))),
    (∀ x ∈ F, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) → ∀ a b c d : F, a * d ≠ b * c →
    ∃ φ : HE.Cl (RatFunc F) ≃+* HE.Cl (RatFunc (ZMod p)),
      (∀ x : F, φ (algebraMap F (HE.Cl (RatFunc F)) x) = x) ∧
      φ (HE.ratFuncVariableInClosure (F := F)) = ((a : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + (b : HE.Cl (RatFunc (ZMod p)))) /
        ((c : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + (d : HE.Cl (RatFunc (ZMod p)))) ∧
      ∃ Φ : HE.GK (RatFunc F) ≃*
          (IntermediateField.adjoin (RatFunc (ZMod p)) (F : Set (HE.Cl (RatFunc (ZMod p))))).fixingSubgroup,
        Continuous Φ ∧ Continuous Φ.symm ∧
        ∀ (σ : HE.GK (RatFunc F)) (x : HE.Cl (RatFunc F)), φ (σ x) = (Φ σ : HE.GK (RatFunc (ZMod p))) (φ x)

def AlgebraicClosureTransport : Prop :=
  ∀ (E E' : Type) [Field E] [Field E'] (M : IntermediateField E (HE.Cl E)) (e : E' ≃+* M),
    ∃ φ : HE.Cl E' ≃+* HE.Cl E, (∀ x : E', φ (algebraMap E' (HE.Cl E') x) = (e x : HE.Cl E)) ∧
      ∃ Φ : HE.GK E' ≃* M.fixingSubgroup, Continuous Φ ∧ Continuous Φ.symm ∧
        ∀ (σ : HE.GK E') (x : HE.Cl E'), φ (σ x) = (Φ σ : HE.GK E) (φ x)

end G
end PadicSections
