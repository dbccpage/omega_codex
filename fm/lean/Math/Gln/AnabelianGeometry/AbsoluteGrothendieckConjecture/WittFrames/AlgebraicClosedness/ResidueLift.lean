import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.AlgebraicClosedness.Basic

namespace AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
noncomputable section
open Polynomial

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

theorem spectralNorm_mul_eq (x y : L) : spectralNorm K L (x * y) = spectralNorm K L x * spectralNorm K L y := by
  simpa [spectralAlgNorm_def] using spectralAlgNorm_mul (K := K) (L := L) x y

theorem spectralNorm_sub_le_max (x y : L) :
    spectralNorm K L (x - y) ≤ max (spectralNorm K L x) (spectralNorm K L y) := by
  rw [sub_eq_add_neg, ← spectralNorm_neg (K := K) (Algebra.IsAlgebraic.isAlgebraic y)]
  exact isNonarchimedean_spectralNorm x (-y)

theorem spectralNorm_sub_comm (x y : L) : spectralNorm K L (x - y) = spectralNorm K L (y - x) := by
  rw [← neg_sub, spectralNorm_neg (K := K) (Algebra.IsAlgebraic.isAlgebraic _)]

theorem res_lift {k : Type} [Field k] [IsAlgClosed k] (ι : k →+* K) (hι : ∀ a : k, ‖ι a‖ ≤ 1)
    (hR : ResOnto ι) (β : L) (hβ : spectralNorm K L β ≤ 1) :
    ∃ c : K, spectralNorm K L (β - algebraMap K L c) < 1 := by
  have hi : IsIntegral K β := (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
  set m := minpoly K β with hm_def
  have hm : m.Monic := minpoly.monic hi
  have hcoef : ∀ n : ℕ, ‖m.coeff n‖ ≤ 1 := (spectralValue_le_one_iff hm).mp hβ
  set d := m.natDegree with hd
  have hdpos : 0 < d := minpoly.natDegree_pos hi
  choose e he using fun n : ℕ => hR (m.coeff n) (hcoef n)
  set Q : k[X] := ∑ i ∈ Finset.range (d + 1), C (e i) * X ^ i with hQ
  have hQd : Q.coeff d = e d := by
    simp [hQ]
  have hed : e d ≠ 0 := by
    intro h0
    have := he d
    rw [h0, map_zero, sub_zero, hd, hm.coeff_natDegree, norm_one] at this
    exact lt_irrefl _ this
  have hQdeg : Q.degree ≠ 0 := by
    intro h0
    have h1 := Polynomial.eq_C_of_degree_eq_zero h0
    have h2 : Q.coeff d = 0 := by
      rw [h1, coeff_C, if_neg hdpos.ne']
    exact hed (hQd ▸ h2)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q hQdeg
  have hQa : ∑ i ∈ Finset.range (d + 1), ι (e i) * ι a ^ i = 0 := by
    have := congrArg ι ha.eq_zero
    simpa [hQ, Polynomial.eval_finsetSum, map_sum] using this
  set c := ι a with hc
  have hmc : ‖m.eval c‖ < 1 := by
    have h1 : m.eval c = ∑ i ∈ Finset.range (d + 1), (m.coeff i - ι (e i)) * c ^ i := by
      rw [eval_eq_sum_range, ← hd]
      simp only [sub_mul, Finset.sum_sub_distrib, hQa, sub_zero]
    rw [h1]
    apply norm_sum_lt_of_forall_lt _ _ one_pos
    intro i _
    rw [norm_mul, norm_pow]
    calc ‖m.coeff i - ι (e i)‖ * ‖c‖ ^ i ≤ ‖m.coeff i - ι (e i)‖ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact pow_le_one₀ (norm_nonneg _) (hι a)
      _ < 1 := by rw [mul_one]; exact he i
  refine ⟨c, ?_⟩
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L, minpoly.sub_algebraMap, coeff_zero_eq_eval_zero,
    eval_comp]
  simp only [eval_add, eval_X, eval_C, zero_add]
  have hi2 : IsIntegral K (β - algebraMap K L c) :=
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have hpos : (0 : ℝ) < 1 / ((minpoly K (β - algebraMap K L c)).natDegree : ℝ) := by
    have := minpoly.natDegree_pos hi2
    positivity
  rw [minpoly.sub_algebraMap, ← hm_def] at hpos
  rw [← hm_def]
  exact Real.rpow_lt_one (norm_nonneg _) hmc hpos

end

end
end AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
