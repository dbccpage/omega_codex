import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IntegralCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LatticeActionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries
  Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime]

def actionMatrixModPow {h : ℕ} (n : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) : Matrix (Fin h) (Fin h) (ZMod (p ^ n)) :=
  (Matrix.of (latticeActionMatrixEntry p act σ)).map (PadicInt.toZModPow n)

section

variable {h : ℕ} (n : ℕ) {act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)}
  (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
include hA

theorem actionMatrixModPow_mul (σ τ : padicInertiaSubgroup p) :
    actionMatrixModPow n act (σ * τ) = actionMatrixModPow n act τ * actionMatrixModPow n act σ := by
  unfold actionMatrixModPow
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.latticeActionMatrix_mul act hA σ τ, Matrix.map_mul]

theorem actionMatrixModPow_one : actionMatrixModPow n act 1 = 1 := by
  unfold actionMatrixModPow
  have h1 : Matrix.of (latticeActionMatrixEntry p act 1) = 1 := congruenceLevelSet_mat_one (act := act) 1 rfl hA
  rw [h1, Matrix.map_one _ (map_zero _) (map_one _)]

theorem actionMatrixModPow_inv_mul (σ : padicInertiaSubgroup p) :
    actionMatrixModPow n act σ⁻¹ * actionMatrixModPow n act σ = 1 := by
  rw [← actionMatrixModPow_mul n hA, mul_inv_cancel, actionMatrixModPow_one n hA]

theorem actionMatrixModPow_mul_inv (σ : padicInertiaSubgroup p) :
    actionMatrixModPow n act σ * actionMatrixModPow n act σ⁻¹ = 1 := by
  rw [← actionMatrixModPow_mul n hA, inv_mul_cancel, actionMatrixModPow_one n hA]

end

section

variable {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
include hζ

theorem matrixTorsionPoint_pt (A : Matrix (Fin h) (Fin h) ℤ_[p]) (k : Fin h → ZMod (p ^ n)) :
    matrixTorsionPoint n A (levelTorsionPoint ζ k) = levelTorsionPoint ζ ((A.map (PadicInt.toZModPow n)) *ᵥ k) := by
  funext i
  unfold matrixTorsionPoint levelTorsionPoint
  congr 1
  simp only [add_sub_cancel]
  rw [Matrix.mulVec, dotProduct, rootOfUnityChar_sum hζ]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [rootOfUnityChar_pow_val hζ, Matrix.map_apply, mul_comm]

theorem levelTorsionValues_sub (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (f : padicIntMvPowerSeries p h) :
    levelTorsionValues n ζ (latticeActionSubst p act σ f) = fun k => levelTorsionValues n ζ f (actionMatrixModPow n act σ *ᵥ k) := by
  funext k
  unfold levelTorsionValues
  rw [ev_sub_tors act σ (isTorsionPointOfLevel_levelTorsionPoint hζ k) f, matrixTorsionPoint_pt hζ]
  rfl

theorem discreteFourierCoeff_comp {M M' : Matrix (Fin h) (Fin h) (ZMod (p ^ n))} (h1 : M * M' = 1)
    (h2 : M' * M = 1) (V : (Fin h → ZMod (p ^ n)) → ℂ_[p]) (a : Fin h → ZMod (p ^ n)) :
    discreteFourierCoeff ζ (fun k => V (M *ᵥ k)) a = discreteFourierCoeff ζ V (a ᵥ* M') := by
  unfold discreteFourierCoeff
  congr 1
  let eq : (Fin h → ZMod (p ^ n)) ≃ (Fin h → ZMod (p ^ n)) :=
    ⟨fun k => M *ᵥ k, fun k => M' *ᵥ k,
      fun k => by simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec],
      fun k => by simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]⟩
  refine Fintype.sum_equiv eq _ _ (fun k => ?_)
  simp only [eq, Equiv.coe_fn_mk]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]

theorem levelTorsionValues_add (f g : padicIntMvPowerSeries p h) :
    levelTorsionValues n ζ (f + g) = levelTorsionValues n ζ f + levelTorsionValues n ζ g := by
  funext k
  unfold levelTorsionValues
  rw [Pi.add_apply, ← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k), ← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k),
    ← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k), map_add]

theorem levelTorsionValues_sub' (f g : padicIntMvPowerSeries p h) :
    levelTorsionValues n ζ (f - g) = levelTorsionValues n ζ f - levelTorsionValues n ζ g := by
  funext k
  unfold levelTorsionValues
  rw [Pi.sub_apply, ← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k), ← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k),
    ← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k), map_sub]

end

theorem discreteFourierCoeff_add {h n : ℕ} (ζ : ℂ_[p]) (V W : (Fin h → ZMod (p ^ n)) → ℂ_[p])
    (a : Fin h → ZMod (p ^ n)) :
    discreteFourierCoeff ζ (V + W) a = discreteFourierCoeff ζ V a + discreteFourierCoeff ζ W a := by
  unfold discreteFourierCoeff
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_mul]

theorem discreteFourierCoeff_sub {h n : ℕ} (ζ : ℂ_[p]) (V W : (Fin h → ZMod (p ^ n)) → ℂ_[p])
    (a : Fin h → ZMod (p ^ n)) :
    discreteFourierCoeff ζ (V - W) a = discreteFourierCoeff ζ V a - discreteFourierCoeff ζ W a := by
  unfold discreteFourierCoeff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [Pi.sub_apply, sub_mul]

theorem discreteFourierCoeff_zero {h n : ℕ} (ζ : ℂ_[p]) (a : Fin h → ZMod (p ^ n)) :
    discreteFourierCoeff ζ 0 a = 0 := by
  unfold discreteFourierCoeff
  simp

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
