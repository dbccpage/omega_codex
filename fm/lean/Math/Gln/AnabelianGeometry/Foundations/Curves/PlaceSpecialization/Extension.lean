import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.GenericPointSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.GenericPointConjugacy

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem placeDivisorEleventhStatement_of (hJR : CurveWithFormFifthStatement) : PlaceDivisorEleventhStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L P hkL hP
  exact ⟨fun s₀ Q hs₀ => exists_specialization_generic_point hJR hp hU C hC L P hkL hP s₀ Q hs₀,
    fun σ₀ Q hL hQ => exists_automorphism_generic_point hp hU C hC L P hP σ₀ Q hL hQ⟩

end PadicSections.G.ThetaVarieties
