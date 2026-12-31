import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Vanishing.RemainderCoefficientBound
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_zc_eq_norm₂ (a : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p a‖ = ‖a‖ := by
  rw [show GaussFieldAbelConverse.zc p a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) from rfl, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap,
    PadicInt.padic_norm_e_of_padicInt]

theorem norm_tsum_le_of_forall_norm_le₂ {ι : Type*} {x : ι → ℂ_[p]} (hs : Summable x) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ d, ‖x d‖ ≤ C) : ‖∑' d, x d‖ ≤ C := by
  have ht : Tendsto (fun s : Finset ι => ∑ b ∈ s, x b) atTop (𝓝 (∑' d, x d)) := by
    have := hs.hasSum; unfold HasSum at this; rwa [SummationFilter.unconditional_filter] at this
  exact le_of_tendsto' ht.norm fun s => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => hx d

theorem eval_eq_tsum_coeff_mul_prod_sub_one_pow {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    evA p ζ f = ∑' J : Fin h →₀ ℕ, MvPowerSeries.coeff J f * ∏ i, (ζ i - 1) ^ (J i) := by
  rw [evA, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show shift p ζ f 0 = _
  unfold shift
  congr 1
  funext J
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem norm_term_le_prime_pow_mul_coeff_mul_radius {h : ℕ} (k : ℕ) (f : padicComplexPowerSeries p h) (J : Fin h →₀ ℕ) (y : Fin h → ZMod (p ^ k)) :
    ‖MvPowerSeries.coeff J f * ∏ i, GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val)‖ ≤
      (p : ℝ) ^ h * (‖MvPowerSeries.coeff J f‖ * J.prod (fun _ e => torsionPointRadius p k ^ e)) := by
  rw [norm_mul, norm_prod, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h1 : ∏ i, ‖GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val)‖ ≤ ∏ i : Fin h, ((p : ℝ) * torsionPointRadius p k ^ (J i)) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_zc_eq_norm₂]
    exact (norm_coeff_subOnePowRemainder_le k (J i) _).trans (inv_prime_pow_div_le_mul_radius_pow k (J i))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  calc ‖MvPowerSeries.coeff J f‖ * ∏ i, ‖GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val)‖
      ≤ ‖MvPowerSeries.coeff J f‖ * ((p : ℝ) ^ h * ∏ i, torsionPointRadius p k ^ (J i)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (p : ℝ) ^ h * (‖MvPowerSeries.coeff J f‖ * ∏ i, torsionPointRadius p k ^ (J i)) := by ring

theorem characterBasisValues_holds : GroupBasisCoefficientBound p := by
  intro h
  refine ⟨(p : ℝ) ^ h, ?_⟩
  intro k f K hf _ hK
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hR : MvPowerSeries.IsRestricted (fun _ : Fin h => torsionPointRadius p k) f := hf
  have hG : MvPowerSeries.HasGaussNorm (fun a : ℂ_[p] => ‖a‖) (fun _ : Fin h => torsionPointRadius p k) f :=
    Filter.Tendsto.bddAbove_range_of_cofinite hR
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ h := by positivity
  have hK0 : 0 ≤ K := (MvPowerSeries.gaussNorm_nonneg _ _ f (fun a => norm_nonneg a)).trans hK
  have hts : ∀ y : Fin h → ZMod (p ^ k), Summable fun J : Fin h →₀ ℕ =>
      MvPowerSeries.coeff J f * ∏ i, GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val) := by
    intro y
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    refine squeeze_zero_norm (fun J => norm_term_le_prime_pow_mul_coeff_mul_radius k f J y) ?_
    have := hR.const_mul ((p : ℝ) ^ h)
    rw [mul_zero] at this
    exact this
  refine ⟨fun y => ∑' J : Fin h →₀ ℕ,
    MvPowerSeries.coeff J f * ∏ i, GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val), ?_, ?_⟩
  · intro y
    refine norm_tsum_le_of_forall_norm_le₂ (hts y) (mul_nonneg hp0 hK0) fun J => (norm_term_le_prime_pow_mul_coeff_mul_radius k f J y).trans ?_
    exact mul_le_mul_of_nonneg_left ((MvPowerSeries.le_gaussNorm _ _ f hG J).trans hK) hp0
  · intro ζ hζ
    have hζ' : ∀ i, ζ i ^ p ^ k = 1 := hζ
    rw [eval_eq_tsum_coeff_mul_prod_sub_one_pow, finsum_eq_sum_of_fintype]
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun y _ => (hts y).mul_right _)]
    congr 1
    funext J
    symm
    calc ∑ y : Fin h → ZMod (p ^ k), MvPowerSeries.coeff J f *
          (∏ i, GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val)) * ∏ i, ζ i ^ (y i).val
        = MvPowerSeries.coeff J f * ∑ y : Fin h → ZMod (p ^ k),
            ∏ i, (GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff (y i).val) * ζ i ^ (y i).val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, ← Finset.prod_mul_distrib]
      _ = MvPowerSeries.coeff J f * ∏ i, ∑ a : ZMod (p ^ k),
            GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff a.val) * ζ i ^ a.val := by
          rw [Fintype.prod_sum (fun i (a : ZMod (p ^ k)) => GaussFieldAbelConverse.zc p ((subOnePowRemainder p k (J i)).coeff a.val) * ζ i ^ a.val)]
      _ = _ := by
          congr 1
          exact Finset.prod_congr rfl fun i _ => sum_powerRemainder_of_pow_eq_one k (J i) (hζ' i)

end
end AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
