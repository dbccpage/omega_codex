import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.CoefficientFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.FamilyPolynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.FunctionField

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem artinSchreier_fibres_exist : ArtinSchreierFibresExist := by
  intro p hp hp2 F _ _ _ hF t₀
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Irreducible (artinSchreierRatFuncPoly (AlgebraicClosure F) p
      (binomialFamilyPoly (Fintype.card F - 1) t₀))) :=
    ⟨irreducible_artinSchreier_binomialFamilyPoly p hp hp2 _ _ (by rw [hF]) t₀⟩
  refine ⟨AdjoinRoot (artinSchreierRatFuncPoly (AlgebraicClosure F) p (binomialFamilyPoly (Fintype.card F - 1) t₀)),
    inferInstance, inferInstance, artinSchreierZ _ p _, artinSchreierY _ p _, scaleShiftAction p F t₀,
    ⟨isFunField_artinSchreierAdjoinRoot hp.two_le, exists_isGenus_artinSchreierAdjoinRoot hp.two_le, ?_, mem_adjoin_artinSchreierZ_artinSchreierY,
      fun h => ⟨?_, ?_⟩⟩, fun t₁ ht₁ => ?_⟩
  · rw [artinSchreierY_pow_sub_self, of_algebraMap_eq_aeval_artinSchreierZ]
    show aeval _ (X ^ (2 * (Fintype.card F - 1)) + C t₀ * X ^ (Fintype.card F - 1)) = _
    rw [map_add, map_mul, map_pow, map_pow, aeval_X, aeval_C]
  · have e : ∀ x, scaleShiftAction p F t₀ h x = scaleShiftRingHom p F t₀ h x := fun x => rfl
    rw [e]
    unfold scaleShiftRingHom
    rw [artinSchreierScaleShiftEnd_z]
  · have e : ∀ x, scaleShiftAction p F t₀ h x = scaleShiftRingHom p F t₀ h x := fun x => rfl
    rw [e]
    unfold scaleShiftRingHom
    rw [artinSchreierScaleShiftEnd_y]
  · have hφ : ∀ a : AlgebraicClosure F,
        iterateFrobeniusEquiv (AlgebraicClosure F) p 2 a = a ^ Fintype.card F := by
      intro a; rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, hF]
    have hf : (binomialFamilyPoly (Fintype.card F - 1) t₀).map
        ((iterateFrobeniusEquiv (AlgebraicClosure F) p 2 : AlgebraicClosure F ≃+* AlgebraicClosure F) :
          AlgebraicClosure F →+* AlgebraicClosure F) = binomialFamilyPoly (Fintype.card F - 1) t₀ :=
      map_X_pow_two_mul_add_C_mul_X_pow _ t₀ (by
        change iterateFrobeniusEquiv (AlgebraicClosure F) p 2 t₀ = t₀
        rw [hφ, ← ht₁, ← map_pow, FiniteField.pow_card]) _
    refine ⟨ArtinSchreierCoeffConstAut₂ p _ _ hf, fun a => ?_, artinSchreierCoeffEquiv_fixes_z p _ _ hf, artinSchreierCoeffEquiv_fixes_y p _ _ hf⟩
    change ArtinSchreierCoeffEquiv₂ p _ _ hf _ = _
    rw [artinSchreierCoeffEquiv_algebraMap, hφ]

end G
end PadicSections
