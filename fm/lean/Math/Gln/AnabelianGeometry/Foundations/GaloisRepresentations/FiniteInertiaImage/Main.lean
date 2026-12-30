import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.NonscalarCase
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.ScalarCase
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.FiniteImage
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Main02

namespace PadicSections
namespace G

theorem hurwitz_finiteness_of_affineLine_tame_trivial (hH : HurwitzAffineLineTameCoversTrivial) : FiniteInertiaAtInftyCriterion := by
  intro l p _ hp hp2 hlp F _ _ _ E _ _ _ _ _ V hV htau w hw hwi
  by_cases hns : ∃ π, IsWildInertia π w ∧ ∀ c : E, (V π : Matrix (Fin 2) (Fin 2) E) ≠ c • 1
  · exact finiteInertiaImage_nonscalar_case l p hp F E V tame_relation_at_infinity w hw hwi
      (wildInertia_finite_image l p hp hlp F E V hV.1 hV.2.1 w hw) hns
  · exfalso
    refine wildInertiaInfty_scal l p hp F E V hV htau hH w hw hwi fun π hπ => ?_
    by_contra h
    exact hns ⟨π, hπ, fun c hc => h ⟨c, hc⟩⟩

end G
end PadicSections
