import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Derivation

namespace PadicSections
namespace V

open B

theorem laurentExpansion_at_places : LaurentExpansionExists := fun k F _ _ _ _ hF V t ht =>
  placeExpansionExists_holds k F ‹_› hF V t ht

theorem laurentExpansion_auxiliary_holds : ExpansionOfDerivative := by
  intro k F _ _ _ _ hF V t φ hφ h
  have hΩ : Module.finrank F (KaehlerDifferential k F) = 1 := (CBaseT_base k F hF).2.2.2.2.2.2
  let _ : Algebra F (LaurentSeries k) := φ.toRingHom.toAlgebra
  have : IsScalarTower k F (LaurentSeries k) := ⟨fun c f m => by
    show φ (c • f) * m = c • (φ f * m)
    have hc : algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
      rw [HahnSeries.algebraMap_apply']; simp
    rw [Algebra.smul_def c f, map_mul, φ.commutes, hc, ← HahnSeries.C_mul_eq_smul, mul_assoc]⟩
  let δ : Derivation k F (LaurentSeries k) := (Y.LaurentDerivation (K := k)).compAlgebraMap F
  have hδ : ∀ x : F, δ x = Y.LaurentDerivativeFun (φ x) := fun x => rfl
  let L := δ.liftKaehlerDifferential
  have hL : ∀ x : F, L (KaehlerDifferential.D k F x) = Y.LaurentDerivativeFun (φ x) := fun x => by
    rw [Derivation.liftKaehlerDifferential_comp_D, hδ]
  have hLt : L (KaehlerDifferential.D k F t) = 1 := by
    rw [hL, hφ.2.1]; exact Y.laurentDerivativeFun_X
  have ht0 : KaehlerDifferential.D k F t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hLt; exact zero_ne_one hLt
  obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' _ ht0).1 hΩ (KaehlerDifferential.D k F h)
  refine ⟨u, hu.symm, fun n => ?_⟩
  have e := congrArg L hu
  rw [map_smul, hLt, hL] at e
  have e2 : φ u = Y.LaurentDerivativeFun (φ h) := by
    rw [← e, Algebra.smul_def, mul_one]; rfl
  rw [e2, Y.laurentDerivativeFun_coeff]

theorem laurent_expansion_of_base_facts : LaurentExpansionOfBaseFacts := fun _ => ⟨laurentExpansion_at_places, laurentExpansion_auxiliary_holds⟩

end V
end PadicSections
