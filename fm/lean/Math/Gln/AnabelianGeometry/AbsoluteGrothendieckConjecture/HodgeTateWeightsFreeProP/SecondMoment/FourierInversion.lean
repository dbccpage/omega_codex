import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.RootOfUnitySums

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries Polynomial Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_prod_root_sub_one_pow_le {d n : ℕ} {ζ : Fin d → ℂ_[p]}
    (hζ : ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])))
    (M : Fin d →₀ ℕ) :
    ‖∏ k, (ζ k - 1) ^ M k‖ ≤ (p : ℝ) ^ d * ∏ k, torsionPointRadius p n ^ M k := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hc : (p : ℝ) ^ d = ∏ _k : Fin d, (p : ℝ) := by simp
  rw [norm_prod, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
  have hk : ζ k ^ (p ^ n) = 1 := (mem_nthRootsFinset hN 1).1 (Fintype.mem_piFinset.1 hζ k)
  exact (norm_root_sub_one_pow_le_inv_pow_div p n (M k) hk).trans (inv_pow_div_le_mul_rho_pow p n (M k))

theorem norm_root_sum_le_mul_levelRadius_pow (n m a : ℕ) :
    ‖((p : ℂ_[p]) ^ n)⁻¹ * ∑ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), (ζ - 1) ^ m * (ζ ^ a)⁻¹‖ ≤
      (p : ℝ) * torsionPointRadius p n ^ m :=
  (S1_norm p n m a).trans (inv_pow_div_le_mul_rho_pow p n m)

theorem root_sum_prod_eq_mul_prod_root_sum {d n : ℕ} (M : Fin d →₀ ℕ) (a : Fin d → ℕ) (c : ℂ_[p]) :
    ((p : ℂ_[p]) ^ (n * d))⁻¹ *
        ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
          c * (∏ k, (ζ k - 1) ^ M k) * ∏ k, (ζ k ^ a k)⁻¹ =
      c * ∏ k, (((p : ℂ_[p]) ^ n)⁻¹ *
        ∑ x ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), (x - 1) ^ M k * (x ^ a k)⁻¹) := by
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, ← pow_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem Four_thm : fourierInversionCoeffBound p := by
  intro d n f P hf hP a
  set ρ := torsionPointRadius p n
  set S := Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))
  have hR : IsRestricted (fun _ : Fin d => ρ) f := hf
  have hwt : ∀ M : Fin d →₀ ℕ, M.prod ((fun _ : Fin d => ρ) · ^ ·) = ∏ k, ρ ^ M k :=
    fun M => Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  have hpd : (0 : ℝ) ≤ (p : ℝ) ^ d := by positivity
  have hsum : ∀ ζ ∈ S, Summable (fun M : Fin d →₀ ℕ => coeff M f * ∏ k, (ζ k - 1) ^ M k) := by
    intro ζ hζ
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun M : Fin d →₀ ℕ => (p : ℝ) ^ d * (‖coeff M f‖ *
        M.prod ((fun _ : Fin d => ρ) · ^ ·))) cofinite (𝓝 0) := by
      simpa using hR.const_mul ((p : ℝ) ^ d)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) ht
    rw [norm_mul, hwt, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_prod_root_sub_one_pow_le p hζ M) (norm_nonneg _)
  have hbdd : HasGaussNorm (fun x : ℂ_[p] => ‖x‖) (fun _ : Fin d => ρ) f :=
    hR.bddAbove_range_of_cofinite
  have hcoef : ∀ M : Fin d →₀ ℕ, ‖coeff M f‖ * ∏ k, ρ ^ M k ≤ P := fun M => by
    rw [← hwt]
    exact (le_gaussNorm _ _ f hbdd M).trans hP
  have heq : ((p : ℂ_[p]) ^ (n * d))⁻¹ *
      ∑ ζ ∈ S, evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ a k)⁻¹ =
      ∑' M : Fin d →₀ ℕ, coeff M f * ∏ k, (((p : ℂ_[p]) ^ n)⁻¹ *
        ∑ x ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), (x - 1) ^ M k * (x ^ a k)⁻¹) := by
    unfold evalCpPowerSeries
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun ζ hζ => (hsum ζ hζ).mul_right _), ← tsum_mul_left]
    refine tsum_congr fun M => ?_
    rw [← root_sum_prod_eq_mul_prod_root_sum p M a (coeff M f)]
  rw [heq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by
    have := (norm_nonneg (coeff 0 f)).trans (by simpa using hcoef 0)
    positivity) fun M => ?_
  rw [norm_mul, norm_prod]
  calc ‖coeff M f‖ * ∏ k, ‖((p : ℂ_[p]) ^ n)⁻¹ *
        ∑ x ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), (x - 1) ^ M k * (x ^ a k)⁻¹‖
      ≤ ‖coeff M f‖ * ∏ k : Fin d, ((p : ℝ) * ρ ^ M k) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_root_sum_le_mul_levelRadius_pow p n (M k) (a k)
    _ = (p : ℝ) ^ d * (‖coeff M f‖ * ∏ k, ρ ^ M k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    _ ≤ (p : ℝ) ^ d * P := mul_le_mul_of_nonneg_left (hcoef M) hpd

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
