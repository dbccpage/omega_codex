import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.NonscalarCase
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.ScalarCase
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.FiniteImage
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Main02

namespace PadicSections
namespace G

theorem unramifiedRepCharTwo_of_hurwitz (hH : HurwitzAffineLineTameCoversTrivial) : UnramifiedRepCharTwo := by
  intro l _ hl F _ _ _ E _ _ _ _ _ V hV htau w hw hwi
  by_cases hns : ∃ π, IsWildInertia π w ∧ ∀ c : E, (V π : Matrix (Fin 2) (Fin 2) E) ≠ c • 1
  · exact finiteInertiaImage_nonscalar_case l 2 Nat.prime_two F E V tame_relation_at_infinity w hw hwi
      (wildInertia_finite_image l 2 Nat.prime_two hl F E V hV.1 hV.2.1 w hw) hns
  · exfalso
    exact wildInertiaInfty_scal l 2 Nat.prime_two F E V hV htau hH w hw hwi fun π hπ =>
      Classical.byContradiction fun h => hns ⟨π, hπ, fun c hc => h ⟨c, hc⟩⟩

end G
end PadicSections
