import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.CompositionAndInverse

noncomputable section

open Classical

namespace PadicSections.G.ExistenceFromParts

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ModelCopyAndTwist PadicSections.G.TwistComposition

theorem frobenius_twist_existence_of_parts (hMd : ExistsModelCopy) (hTw : TwM) : FrobeniusTwistExistence := by
  intro p k Ω _ _ _ hp hUm C hC i
  obtain ⟨C', θ, hC', hθ⟩ := hMd p k Ω hp hUm C hC
  obtain ⟨⟨C₁, j, hC₁, hj⟩, ⟨C₂, j₂, hC₂, hj₂⟩⟩ := hTw p k Ω hp hUm C' hC' i
  obtain ⟨θ', hθ'⟩ := exists_inverse_frobeniusTwist_zero hθ
  refine ⟨⟨C₁, j.comp θ, hC₁, ?_⟩, ⟨C₂, θ'.comp j₂, hC₂, ?_⟩⟩
  · have := tw_comp hθ hj
    rwa [zero_add] at this
  · have := tw_comp hj₂ hθ'
    rwa [add_zero] at this

end PadicSections.G.ExistenceFromParts
