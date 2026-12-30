import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FiniteFields.FinitenessDuality

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open B MultiplicityOne₂ Kal UltralimitFunctionField Matrix Polynomial

variable {l g : ℕ} [Fact l.Prime]
def TorsionCupDuality : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (g : ℕ) (x : J g → F) (ab : F → T0 l g), IsSurfacePresentation₂ l x ab →
  ∀ (β : MulAut F) (R : Matrix (J g) (J g) ℤ_[l]), Continuous β → (∀ f, ab (β f) = R *ᵥ ab f) → ∃ v : ℤ_[l], IsUnit v ∧
    ∀ t : Tor l (T0 l g), ∀ z ∈ TwistedContinuousCocycles₂ ab t, ∀ z' ∈ TwistedContinuousCocycles₂ ab t⁻¹, Cup (Kal.tw R t) (fun j => z (β (x j))) (fun j => z' (β (x j))) =
      algebraMap ℤ_[l] (Kb l) v * Cup t (fun j => z (x j)) (fun j => z' (x j))

def TorsionCupDualityOf : Prop := FreeGroupAuxiliaryProperty → CompactLiftGroup → TorsionCupDuality

end OuterAction₂
end G
end PadicSections
