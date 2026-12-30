import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedDescent.MaximalProLGalois
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

section
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

theorem valuationSubringGaloisImage_eq_galoisAction (g : proLGeometricGroup ka K l) (V : ValuationSubring (proL ka K l)) :
    valuationSubringGaloisImage g V = glAct g V := rfl

theorem valuationSubringGaloisImage_top (g : proLGeometricGroup ka K l) : valuationSubringGaloisImage g ⊤ = ⊤ := by
  ext x; simp [valuationSubringGaloisImage]

theorem valuationSubringGaloisImage_ne_top (g : proLGeometricGroup ka K l) (V : ValuationSubring (proL ka K l)) (hV : V ≠ ⊤) :
    valuationSubringGaloisImage g V ≠ ⊤ := by
  intro h
  apply hV
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  have : g x ∈ valuationSubringGaloisImage g V := by rw [h]; exact ValuationSubring.mem_top _
  simpa [valuationSubringGaloisImage] using this

end

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

theorem extendedPlaceMatching_top (be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l) : extendedPlaceMatching be ⊤ = ⊤ := by
  simp [extendedPlaceMatching]

theorem extendedPlaceMatching_valuationSubringGaloisImage (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (be : proLNontrivialPlace ka₂ K₂ l ≃ proLNontrivialPlace ka₁ K₁ l)
    (hb : IsInertiaEquivariantMatching al be) (g : proLGeometricGroup ka₂ K₂ l) (V : ValuationSubring (proL ka₂ K₂ l)) :
    extendedPlaceMatching be (valuationSubringGaloisImage g V) = valuationSubringGaloisImage (al g) (extendedPlaceMatching be V) := by
  by_cases hV : V = ⊤
  · subst hV
    rw [valuationSubringGaloisImage_top, extendedPlaceMatching_top, valuationSubringGaloisImage_top]
  · have h₂ : valuationSubringGaloisImage g V ≠ ⊤ := valuationSubringGaloisImage_ne_top g V hV
    have h₁ : valuationSubringGaloisImage (al g) (be ⟨V, hV⟩).1 ≠ ⊤ := valuationSubringGaloisImage_ne_top _ _ (be ⟨V, hV⟩).2
    have := hb.2 g ⟨V, hV⟩ h₂ h₁
    simp only [extendedPlaceMatching, Equiv.coe_fn_mk, h₂, hV, dite_false]
    rw [show (⟨valuationSubringGaloisImage g V, h₂⟩ : proLNontrivialPlace ka₂ K₂ l) = ⟨glAct g V, h₂⟩ from rfl, this]
    rfl

end

end G
end PadicSections

end
