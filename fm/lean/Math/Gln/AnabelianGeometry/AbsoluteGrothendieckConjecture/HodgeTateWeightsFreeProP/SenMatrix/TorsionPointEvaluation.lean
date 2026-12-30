import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.EvaluationLinear
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.TorsionPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GramBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.MultiplicativeGroupExample.Main

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem torsionRadius_lt_one (n : ℕ) : torsionPointRadius p n < 1 := by
  unfold torsionPointRadius
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine Real.rpow_lt_one_of_one_lt_of_neg hp ?_
  have h1 : (0 : ℝ) < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  exact div_neg_of_neg_of_pos (by norm_num) h1

theorem torsionRadius_pos (n : ℕ) : 0 < torsionPointRadius p n := by
  unfold torsionPointRadius
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact Real.rpow_pos_of_pos hp _

theorem pow_toZModPow_val_eq_pow_of_dvd_sub {x : ℂ_[p]} {n m : ℕ} (hx : x ^ (p ^ n) = 1) {b : ℤ_[p]}
    (hb : (p : ℤ_[p]) ^ n ∣ b - (m : ℤ_[p])) : x ^ (PadicInt.toZModPow n b).val = x ^ m := by
  have hk : b - (m : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton.2 hb
  have e : PadicInt.toZModPow n b = (m : ZMod (p ^ n)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hk
    exact hk
  rw [e, ZMod.val_natCast, ← pow_eq_pow_mod m hx]

theorem smul_torsionPoint_eq_of_isTrivialModPow {h n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {z : Fin h → ℂ_[p]}
    (hz : isLevelTorsionPoint p n z) {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) (k : Fin h) :
    σ • z k = z k := by
  have e := inertiaCyclotomicChar_cyc n (1 + z k) (hz k) σ
  have e1 : (1 + z k) ^ (PadicInt.toZModPow n (inertiaCyclotomicChar p σ : ℤ_[p])).val = (1 + z k) ^ 1 :=
    pow_toZModPow_val_eq_pow_of_dvd_sub (hz k) (by rw [Nat.cast_one]; exact hσ.1)
  rw [e1, pow_one] at e
  have e2 : (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (1 + z k) = 1 + z k := e
  rw [map_add, map_one] at e2
  exact add_left_cancel e2

theorem matrixTorsionPoint_eq_of_isTrivialModPow {h n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {z : Fin h → ℂ_[p]}
    (hz : isLevelTorsionPoint p n z) {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) :
    matrixTorsionPoint n (a σ) z = z := by
  classical
  funext k
  unfold matrixTorsionPoint
  have e : ∀ j, (1 + z j) ^ (PadicInt.toZModPow n (a σ k j)).val =
      (1 + z j) ^ (if k = j then 1 else 0) := by
    intro j
    refine pow_toZModPow_val_eq_pow_of_dvd_sub (hz j) ?_
    have h2 := hσ.2 k j
    rw [Matrix.one_apply] at h2
    split_ifs at h2 ⊢ <;> simpa using h2
  simp only [e, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_eq Finset.univ k (fun j => 1 + z j)]
  simp

theorem evalPadicIntSeries_eq_torsionEvalRingHom {h n : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p n z) (f : padicIntMvPowerSeries p h) :
    evalPadicIntSeries p z f = torsionPointEvalRingHom z hz f := by
  rw [torsionPointEvalRingHom_apply hz]
  unfold evalPadicIntSeries padicSeriesTaylorCoeff
  refine tsum_congr fun J => ?_
  simp

theorem torsionEvalRingHom_galoisSubstSeries {h n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {z : Fin h → ℂ_[p]}
    (hz : isLevelTorsionPoint p n z) {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) (k : Fin h) :
    torsionPointEvalRingHom z hz (galoisSubstSeries p a σ k) = z k := by
  have e := eval_galoisSubst_X_eq_matrixTorsionPoint a σ hz k
  unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst at e
  rw [subst_X (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst a σ), ← torsionPointEvalRingHom_apply hz, matrixTorsionPoint_eq_of_isTrivialModPow hz hσ] at e
  exact e

theorem tsum_coeff_mul_prod_pow_eq_fibreMatrix_mul {h R n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {z : Fin h → ℂ_[p]}
    (hz : isLevelTorsionPoint p n z) {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) (i j : Fin R)
    (M : Fin h →₀ ℕ) :
    ∑' L : Fin h →₀ ℕ, (rankOneBaseCp p).ι (twistedSubstEntryCoeff p a U σ i j L M) * ∏ k, z k ^ L k =
      fibreMatrix p U z σ i j * ∏ k, z k ^ M k := by
  have e := evalPadicIntSeries_eq_torsionEvalRingHom hz (U σ i j * ∏ k, galoisSubstSeries p a σ k ^ M k)
  rw [map_mul, map_prod] at e
  simp only [map_pow, torsionEvalRingHom_galoisSubstSeries hz hσ] at e
  unfold fibreMatrix
  rw [evalPadicIntSeries_eq_torsionEvalRingHom hz, ← e]
  rfl

theorem norm_rankOneBaseCp_iota_le_one (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ ≤ 1 := by
  have hI : ‖(rankOneBaseCp p).ι x‖ = ‖x‖ := by
    show ‖(AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq ((x : ℤ_[p]) : ℚ_[p])‖ = _
    rw [(AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq_norm, PadicInt.norm_def]
  rw [hI]
  exact PadicInt.norm_le_one x

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
