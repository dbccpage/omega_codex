import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.Coordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct (T P rt' P_step prod_rootCoordinate_eq P_top T_P T_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cont_T (i : ℕ) : Continuous fun u : Fin n → (Ad k)ˣ => T u i := by
  unfold T; split
  · exact continuous_apply _
  · exact continuous_const
theorem continuous_torusLogNorm (hl : IdeleLogNormProperties k) (i : ℕ) : Continuous fun u : Fin n → (Ad k)ˣ => torusLogNorm u i :=
  hl.cont.comp (cont_T i)
theorem cont_Sq (hl : IdeleLogNormProperties k) (j : ℕ) : Continuous fun u : Fin n → (Ad k)ˣ => PartialSumSucc (torusLogNorm u) j :=
  continuous_finsetSum _ fun i _ => continuous_torusLogNorm hl i
theorem continuous_torusLogNorm_coordinate (hl : IdeleLogNormProperties k) (j : ℕ) : Continuous fun u : Fin n → (Ad k)ˣ => mm (torusLogNorm u) j :=
  (continuous_torusLogNorm hl 0).add (continuous_finsetSum _ fun i _ => (continuous_torusLogNorm hl i).div_const _)

theorem Sq_mul (hl : IdeleLogNormProperties k) (s t : Fin n → (Ad k)ˣ) (j : ℕ) : PartialSumSucc (torusLogNorm (s * t)) j = PartialSumSucc (torusLogNorm s) j + PartialSumSucc (torusLogNorm t) j := by
  unfold PartialSumSucc; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => torusLogNorm_mul hl s t i

theorem mul_zr_neg_mul_zr_cancel (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) (x : ℝ) : a * zr k (-x) * zr k x = a := by
  rw [mul_assoc, ← logNormSection_add hl, neg_add_cancel, logNormSection_zero hl, mul_one]
theorem mul_zr_mul_zr_neg_cancel (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) (x : ℝ) : a * zr k x * zr k (-x) = a := by
  rw [mul_assoc, ← logNormSection_add hl, add_neg_cancel, logNormSection_zero hl, mul_one]

variable (k) in
def torusCoordinateEquiv (hl : IdeleLogNormProperties k) (p : ℕ) : (Fin n → (Ad k)ˣ) ≃ₜ* (Fin n → (Ad k)ˣ) where
  toFun := fw k p
  invFun := bw k p
  left_inv t := by
    funext j
    simp only [bw]
    split_ifs with hp h0
    · simp [fw, h0, show 0 < p by omega]
    · have e1 : fw k p t j = t j * zr k (-(PartialSumSucc (torusLogNorm t) j.val / (j.val + 1))) := by simp [fw, hp, h0]
      have e2 : mm (torusLogNorm (fw k p t)) j.val = PartialSumSucc (torusLogNorm t) j.val / (j.val + 1) := by
        rw [mm_congr_of_eq_on_le (v := lam (torusLogNorm t)) (fun i hi => torusLogNorm_forward hl p t i (by omega) (by omega)), mm_lam_eq_Sq_div]
      rw [e1, e2, mul_zr_neg_mul_zr_cancel hl]
    · have e : P (fw k p t) j.val = P (rt' t) j.val := by
        unfold P; refine prod_congr rfl fun j' hj' => ?_
        simp at hj'; simp [fw, show ¬ j'.val < p by omega]
      rw [e, prod_rootCoordinate_eq t (n - j.val) j.val (by omega)]; simp [T]
  right_inv u := by
    funext j
    simp only [fw]
    split_ifs with hp h0
    · simp [bw, h0, show 0 < p by omega]
    · have e1 : bw k p u j = u j * zr k (mm (torusLogNorm u) j.val) := by simp [bw, hp, h0]
      have e2 : PartialSumSucc (torusLogNorm (bw k p u)) j.val = (j.val + 1) * mm (torusLogNorm u) j.val := by
        rw [Sq_congr (v := coordsOfReduced (torusLogNorm u)) (fun i hi => torusLogNorm_backward hl p u i (by omega) (by omega)), Sq_coordsOfReduced_eq_mul_mm]
      rw [e1, e2, mul_div_cancel_left₀ _ (by positivity), mul_zr_mul_zr_neg_cancel hl]
    · have e1 : bw k p u j = P u j.val := by simp [bw, hp]
      have e2 : T (bw k p u) (j.val + 1) = P u (j.val + 1) := by
        unfold T; split
        · next h => simp [bw, show ¬ j.val + 1 < p by omega]
        · next h => rw [P_top _ _ (by omega)]
      simp only [rt', e1, e2, P_step u j, mul_inv_cancel_right]
  map_mul' s t := by
    funext j
    simp only [fw, Pi.mul_apply]
    split_ifs with hp h0
    · rfl
    · rw [Sq_mul hl, show -((PartialSumSucc (torusLogNorm s) j.val + PartialSumSucc (torusLogNorm t) j.val) / (j.val + 1)) =
        -(PartialSumSucc (torusLogNorm s) j.val / (j.val + 1)) + -(PartialSumSucc (torusLogNorm t) j.val / (j.val + 1)) by ring, logNormSection_add hl]
      exact mul_mul_mul_comm _ _ _ _
    · simp only [rt', T_mul, Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := by
    refine continuous_pi fun j => ?_
    simp only [fw]
    split_ifs
    · exact continuous_apply j
    · exact (continuous_apply j).mul (hl.zr'.1.comp ((cont_Sq hl j.val).div_const _).neg)
    · exact (continuous_apply j).mul (Continuous.inv (cont_T _))
  continuous_invFun := by
    refine continuous_pi fun j => ?_
    simp only [bw]
    split_ifs
    · exact continuous_apply j
    · exact (continuous_apply j).mul (hl.zr'.1.comp (continuous_torusLogNorm_coordinate hl j.val))
    · unfold P; exact continuous_finsetProd _ fun j _ => continuous_apply j

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
