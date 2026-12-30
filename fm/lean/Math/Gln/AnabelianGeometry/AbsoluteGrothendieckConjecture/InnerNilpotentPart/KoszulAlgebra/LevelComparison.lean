import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.AugmentationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.FourierInversion

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.SenOperatorDepthTwo.E
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_grid_groupRingEvalAtRoots_le {h k l : ℕ} {ω : ℂ_[p]} (hω : ω ^ p ^ k = 1) (c : (Fin h → ZMod (p ^ l)) → ℂ_[p]) {B : ℝ}
    (hc : ∀ a, ‖c a‖ ≤ B) :
    ‖∑ t : Fin h → ZMod (p ^ k), groupRingEvalAtRoots p c (fun m => ω ^ (t m).val)‖ ≤ B * ((p : ℝ)⁻¹) ^ (h * k) := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (hc 0)
  unfold groupRingEvalAtRoots
  rw [Finset.sum_comm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_
  rw [← Finset.mul_sum, norm_mul]
  refine mul_le_mul (hc a) ?_ (norm_nonneg _) hB
  rw [← Fintype.prod_sum (fun m (b : ZMod (p ^ k)) => (ω ^ b.val) ^ (a m).val), norm_prod, mul_comm h k, pow_mul]
  refine (Finset.prod_le_prod₀ (g := fun _ => ((p : ℝ)⁻¹) ^ k) (fun _ _ => norm_nonneg _) fun m _ => ?_).trans (by simp)
  have := sum_zmod_root_of_unity_orthogonality p k (one_pow _) (u := ω ^ (a m).val)
    (by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow])
  simp only [one_pow, inv_one, one_mul] at this
  simp only [← pow_mul, mul_comm _ (a m).val] at this ⊢
  rw [this]
  split_ifs
  · rw [Nat.cast_pow, norm_pow, complexPadic_norm_p]
  · rw [norm_zero]; positivity

theorem levelComparison_nq_of_prime (p : ℕ) [Fact p.Prime] : AdjacentLevelsCloseAtOne p := by
  intro h k c c' B hc hc' he
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_prime_pow_complexPadic (p := p) k
  have h1 := norm_sum_grid_groupRingEvalAtRoots_le hω.pow_eq_one c hc
  have h2 := norm_sum_grid_groupRingEvalAtRoots_le hω.pow_eq_one c' hc'
  have e : ∑ t : Fin h → ZMod (p ^ k), groupRingEvalAtRoots p c (fun m => ω ^ (t m).val) -
      ∑ t : Fin h → ZMod (p ^ k), groupRingEvalAtRoots p c' (fun m => ω ^ (t m).val) = ∑ a, c a - ∑ a, c' a := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp [groupRingEvalAtRoots]
    · intro t _ ht
      refine sub_eq_zero.2 (he _ (fun m => by
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) fun h0 => ht (funext fun m => ?_))
      have h3 : ω ^ (t m).val = 1 := congrFun h0 m
      exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (hω.dvd_of_pow_eq_one _ h3) (ZMod.val_lt _))
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [← e, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
