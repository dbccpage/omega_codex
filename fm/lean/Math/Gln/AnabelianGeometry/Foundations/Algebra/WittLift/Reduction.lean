import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FactsRed

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel TeichmullerLiftProperties

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k)) (κ : ℕ)

abbrev truncatedWittPolynomialReduction : (WittLevelRing om q (κ + 1))[X] →+* (WittLevelRing om q κ)[X] :=
  Polynomial.mapRingHom (TruncatedWittModel.red _ _ κ)

theorem red_mk (w : ConstructionWittRing om q) :
    TruncatedWittModel.red _ _ κ (Ideal.Quotient.mk _ w) = (Ideal.Quotient.mk _ w : WittLevelRing om q κ) := by
  unfold TruncatedWittModel.red
  exact Ideal.Quotient.factor_mk _ _

theorem unit_E :
    IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (truncatedWittPolynomialReduction om q κ (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a)))) := by
  classical
  have hE : IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) := IsLocalization.Away.algebraMap_isUnit _
  have hfac : ∀ b ∈ TeichmullerLiftedPoints om q κ Fs, IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X - C b)) := by
    intro b hb
    have hmul : algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)) =
        algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X - C b) *
          algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X * ∏ a ∈ (TeichmullerLiftedPoints om q κ Fs).erase b, (X - C a)) := by
      rw [← map_mul]
      congr 1
      rw [← Finset.mul_prod_erase _ _ hb]
      ring
    rw [hmul] at hE
    exact isUnit_of_mul_isUnit_left hE
  have hX : IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) X) := by
    rw [map_mul] at hE
    exact isUnit_of_mul_isUnit_left hE
  rw [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod,
    map_mul, map_prod]
  refine hX.mul (IsUnit.prod_iff.mpr (fun a ha => ?_))
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, red_mk]
  exact hfac _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)

def truncatedWittLocalizationReduction : A0k om q (κ + 1) Fs →+* A0k om q κ Fs :=
  IsLocalization.Away.lift _ (g := (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)).comp (truncatedWittPolynomialReduction om q κ))
    (unit_E om q Fs κ)

theorem localizationReduction_algebraMap (P : (WittLevelRing om q (κ + 1))[X]) :
    truncatedWittLocalizationReduction om q Fs κ (algebraMap _ _ P) = algebraMap _ (A0k om q κ Fs) (truncatedWittPolynomialReduction om q κ P) := by
  unfold truncatedWittLocalizationReduction
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem polynomialReduction_liftP (c : k[X]) : truncatedWittPolynomialReduction om q κ (coefficientwiseWittLift om q (κ + 1) c) = coefficientwiseWittLift om q κ c := by
  unfold coefficientwiseWittLift
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, red_mk]

theorem Fk_succ_map_red0 : (LevelPolynomialLift om q (κ + 1) Fs Fb).map (truncatedWittLocalizationReduction om q Fs κ) = LevelPolynomialLift om q κ Fs Fb := by
  unfold LevelPolynomialLift
  rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Polynomial.map_monomial, localizationReduction_algebraMap, polynomialReduction_liftP]

def truncatedWittAdjoinRootReduction : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (truncatedWittLocalizationReduction om q Fs κ)) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, Fk_succ_map_red0]
    exact AdjoinRoot.eval₂_root _)

theorem redex_holds : RedEx := by
  intro p _ k _ om q Fs Fb κ
  refine ⟨truncatedWittAdjoinRootReduction om q Fs Fb κ, ?_, ?_, ?_⟩
  · intro c
    rw [AdjoinRoot.algebraMap_eq', AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
      RingHom.comp_apply]
    unfold truncatedWittAdjoinRootReduction
    rw [AdjoinRoot.lift_of, RingHom.comp_apply]
    congr 1
    rw [IsScalarTower.algebraMap_apply (WittLevelRing om q (κ + 1)) (WittLevelRing om q (κ + 1))[X] (A0k om q (κ + 1) Fs),
      IsScalarTower.algebraMap_apply (WittLevelRing om q κ) (WittLevelRing om q κ)[X] (A0k om q κ Fs), localizationReduction_algebraMap]
    congr 1
    simp [Polynomial.coe_mapRingHom]
  · unfold truncatedWittAdjoinRootReduction yk
    rw [AdjoinRoot.lift_of, RingHom.comp_apply, localizationReduction_algebraMap]
    simp [Polynomial.coe_mapRingHom]
  · unfold truncatedWittAdjoinRootReduction levelAdjoinedRoot
    rw [AdjoinRoot.lift_root]

end FactsRed
end G
end PadicSections
