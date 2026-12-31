import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def NonOrdinaryPlaceRepresentation (l p : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (C : Type) (_ : Field C)
    (_ : Algebra (RatFunc F) C), FiniteDimensional (RatFunc F) C ∧ IsGalois (RatFunc F) C ∧
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l V ∧
  ∃ s₀ s₁ : ValuationSubring (RatFunc F), s₀ ≠ ⊤ ∧ s₁ ≠ ⊤ ∧ s₀ ≠ s₁ ∧
    (∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ →
      w.comap (algebraMap (RatFunc F) (HE.Cl C)) = s₀ → ¬ OrdAt l v j V w) ∧
    (∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ →
      w.comap (algebraMap (RatFunc F) (HE.Cl C)) = s₁ → OrdAt l v j V w)

def ConstantExtensionCoordinateDescent : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
    (∀ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1 → NonOrdinaryPlaceRepresentation l p v) → NonOrdinaryPlaceCoverAt l p

def OddCharacteristicRepresentation : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ v : Valuation (EllAdicAlgClosure 2) NNReal, v (p : EllAdicAlgClosure 2) < 1 → NonOrdinaryPlaceRepresentation 2 p v

def CharacteristicTwoRepresentation : Prop :=
  ExistsNonordinaryPlace → ∀ v : Valuation (EllAdicAlgClosure 3) NNReal, v (2 : EllAdicAlgClosure 3) < 1 → NonOrdinaryPlaceRepresentation 3 2 v

theorem HH1At_two_and_HH1At_three_two (hD : ConstantExtensionCoordinateDescent) (hO : OddCharacteristicRepresentation) (hT : CharacteristicTwoRepresentation) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → NonOrdinaryPlaceCoverAt 2 p) ∧ (ExistsNonordinaryPlace → NonOrdinaryPlaceCoverAt 3 2) := by
  refine ⟨fun p hp hp2 => hD 2 p hp (Ne.symm hp2) (hO p hp hp2), fun h => ?_⟩
  exact hD 3 2 Nat.prime_two (by decide) (fun v hv => hT h v (by exact_mod_cast hv))

end FunctionFieldLFunctionRoots
end G
end PadicSections
