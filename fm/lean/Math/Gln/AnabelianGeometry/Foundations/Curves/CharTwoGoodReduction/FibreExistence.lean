import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.FibreStatement
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.FibreFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.FibreGroupAction
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Irreducible

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem kloostermanFibreExists_holds : KloostermanFibreExists := by
  intro F _ _ _ hF a₀ _
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible (artinSchreierPolyRatFunc (AlgebraicClosure F) 2 (kloostermanRatFunc a₀))) := ⟨irreducible_artinSchreierPoly_kloosterman a₀⟩
  have hc : CharP (AdjoinRoot (artinSchreierPolyRatFunc (AlgebraicClosure F) 2 (kloostermanRatFunc a₀))) 2 := charP_artinSchreier_adjoinRoot
  refine ⟨AdjoinRoot (artinSchreierPolyRatFunc (AlgebraicClosure F) 2 (kloostermanRatFunc a₀)), inferInstance, inferInstance,
    artinSchreierCoordZ _ 2 _, artinSchreierCoordY _ 2 _, kloostermanFibreDeckAction F a₀ hF,
    ⟨isFunField_artinSchreier le_rfl, exists_isGenus_artinSchreier le_rfl, fun h0 => transcendental_artinSchreierCoordZ (h0 ▸ isAlgebraic_zero), ?_,
      fun a => mem_adjoin_artinSchreierCoords a, fun h => ⟨kloostermanFibreDeckAction_z F a₀ hF h, kloostermanFibreDeckAction_y F a₀ hF h⟩⟩,
    fun a₁ ha₁ => ?_⟩
  · have hr := artinSchreierCoordY_pow_sub (K := AlgebraicClosure F) (p := 2) (f := kloostermanRatFunc a₀)
    rw [CharTwo.sub_eq_add] at hr
    rw [hr]
    have e : AdjoinRoot.of (artinSchreierPolyRatFunc (AlgebraicClosure F) 2 (kloostermanRatFunc a₀)) (kloostermanRatFunc a₀) =
        AdjoinRoot.of (artinSchreierPolyRatFunc (AlgebraicClosure F) 2 (kloostermanRatFunc a₀)) (RatFunc.X ^ 21 +
          (algebraMap (AlgebraicClosure F) (RatFunc (AlgebraicClosure F)) a₀ / RatFunc.X) ^ 21) := rfl
    rw [e, map_add, map_pow, map_pow, map_div₀]
    rfl
  · set φ := iterateFrobeniusEquiv (AlgebraicClosure F) 2 6 with hφdef
    have hφ : ∀ a : AlgebraicClosure F, φ a = a ^ Fintype.card F := by
      intro a; rw [hφdef, iterateFrobeniusEquiv_apply, iterateFrobenius_def, hF]; norm_num
    have h0 : φ a₀ = a₀ := by
      rw [hφ, ← ha₁, ← map_pow, FiniteField.pow_card]
    have hg : ratFuncCoeffMap (φ : AlgebraicClosure F →+* AlgebraicClosure F) (kloostermanRatFunc a₀) = kloostermanRatFunc a₀ :=
      kloostermanRatFunc_phi _ _ h0
    have hg' : ratFuncCoeffMap (φ.symm : AlgebraicClosure F →+* AlgebraicClosure F) (kloostermanRatFunc a₀) =
        kloostermanRatFunc a₀ :=
      kloostermanRatFunc_phi _ _ (φ.symm_apply_eq.2 h0.symm)
    refine ⟨artinSchreierCoeffConstAut φ hg hg', fun a => ?_, artinSchreierCoeffEquiv_z φ hg hg', artinSchreierCoeffEquiv_y φ hg hg'⟩
    change artinSchreierCoeffEquiv φ hg hg' _ = _
    rw [artinSchreierCoeffEquiv_const, hφ]

end G
end PadicSections
