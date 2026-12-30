import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.AffineCombination

namespace PadicSections
namespace G
namespace ZarhinThetaJacobians

theorem thetaMultiplier_quadratic_and_normalisingRoot_affine : Qq := by
  intro p K k Ω _ _ _ _ _ _ _ hp _ h T hT
  exact ⟨fun a y hy => PadicSections.G.CharacterMembership.cx_nsmul_eq_pow_sq hT a y hy,
    fun a X b q q' hX hb hab => PadicSections.G.CharacterMembership.isNormalisingRoot_smul_add hT hp a X b q q' hX hb hab⟩

end ZarhinThetaJacobians
end G
end PadicSections
