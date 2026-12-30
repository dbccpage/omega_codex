import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniInertiaCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniFromCharacters

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem conj_lift_fixes_characters_on_kernel (hIo : TowerEmbeddingExists) (hEta : GenericPointPlaceUnique) (hFun : BaseChangeCurveIsFunctionField) :
    LiftConjPreservesCharOnJ := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk hCI S hS io hio si τ hτ χ hχ j hj
    g' hgg
  have := isIntegral_extendedTower k L A F AA l S
  have hk := keepsBaseField_of_isTowerLift hB.2.2.2.2.2.2 io hio si τ hτ
  let c := GaloisConjMulEquiv τ hk
  have hc : Continuous c := galoisConjMulEquiv_cont τ hk
  have hg' : g' = c j := AlgEquiv.ext fun x => hgg x
  rw [hg']
  have hcχ : IsOpen ((χ.comp c.toMonoidHom).ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
    have : ((χ.comp c.toMonoidHom).ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) =
        c ⁻¹' (χ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by ext; exact Iff.rfl
    rw [this]; exact hχ.preimage hc
  have hjg := mem_closure_generic_inertia hIo hFun l hB hAA hAlg hl hlk S hS.1 io hio j hj
  refine eqOn_topologicalClosure_of_isOpen_ker (χ.comp c.toMonoidHom) χ hcχ hχ _ (fun x hx => ?_) j hjg
  simp only [Set.mem_iUnion] at hx
  obtain ⟨W, hW, hxW⟩ := hx
  exact towerLift_conj_preserves_char_inertia hEta hFun l hB hAA hAlg hl hlk S io hio si τ hτ hk χ hχ W hW x hxW

end G
end PadicSections
