import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Algebra.Module.ZLattice.Covolume
import Gln.ForMathlib.NumberTheory.HeckeCharacters.Poisson

open Complex MeasureTheory Module
open scoped Real

namespace Science.HeckeL

open Science.HeckeCharacters

private theorem exists_fourier_decay {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℂ} {N : ℕ}
    (hF : ContDiff ℝ N F) (hc : HasCompactSupport F) : ∃ C : ℝ, ∀ ξ : ι → ℝ,
      ‖ξ‖ ^ N * ‖∫ y, cexp (-(2 * π * I * ∑ i, (ξ i : ℂ) * y i)) * F y‖ ≤ C := by
  classical
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (ContinuousLinearMap.proj i)
  have hL (v w : ι → ℝ) : L v w = ∑ i, v i * w i := by simp [L]
  have hint : ∀ (k n : ℕ), (k : ℕ∞) ≤ (0 : ℕ∞) → (n : ℕ∞) ≤ (N : ℕ∞) →
      Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) := fun k n _ hn => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_norm.pow k).mul
        (hF.continuous_iteratedFDeriv (by exact_mod_cast hn)).norm
    · exact (hc.iteratedFDeriv n).norm.mul_left
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ v w : ι → ℝ, |L v w| ^ N *
      ‖VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ F w‖ ≤
        ‖v‖ ^ N * B := by
    have := fun v w => VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le L (K := 0)
      (N := N) (μ := volume) (by exact_mod_cast hF) hint (k := 0) (n := N) le_rfl le_rfl v w
    simp only [norm_iteratedFDeriv_zero, mul_assoc] at this
    exact ⟨_, this⟩
  have e (ξ : ι → ℝ) : VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ F ξ =
      ∫ y, cexp (-(2 * π * I * ∑ i, (ξ i : ℂ) * y i)) * F y := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (Real.fourierChar (-(L y ξ))) • F y = _
    simp only [hL, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast
    simp only [mul_comm (y _ : ℂ)]
    ring
  refine ⟨|B|, fun ξ => ?_⟩
  rcases isEmpty_or_nonempty ι with h | h
  · have := hB ξ ξ
    rw [Subsingleton.elim ξ 0] at this ⊢
    rw [e] at this
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using this.trans (by simpa using le_abs_self B)
    · simp [hN.ne']
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖ξ i‖
    have h1 : ‖ξ‖ ≤ ‖ξ i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
    have h2 := hB (Pi.single i 1) ξ
    rw [hL, e, Pi.norm_single, norm_one, one_pow, one_mul, Finset.sum_eq_single i
      (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, one_mul] at h2
    refine le_trans ?_ (h2.trans (le_abs_self B))
    gcongr
    exact h1

private theorem exists_pi_sum_le {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℂ}
    (hF : ContDiff ℝ (Fintype.card ι + 1 : ℕ) F) (hc : HasCompactSupport F) : ∃ C : ℝ,
      ∀ (a : ι → ℝ) (t : ℝ), 1 ≤ t →
        ‖∑' m : ι → ℤ, F (t⁻¹ • (a + fun i => (m i : ℝ))) - t ^ Fintype.card ι * ∫ y, F y‖ ≤
          C / t := by
  classical
  set n := Fintype.card ι
  obtain ⟨B, hB⟩ := exists_fourier_decay hF hc
  have hsum := summable_norm_intCast_rpow (ι := ι) (b := (n + 1 : ℕ)) (by simp [n])
  refine ⟨B * ∑' m : ι → ℤ, ‖fun i => (m i : ℝ)‖ ^ (-((n + 1 : ℕ) : ℝ)), fun a t ht => ?_⟩
  have t0 : 0 < t := by linarith
  let G : (ι → ℝ) → ℂ := fun y => F (t⁻¹ • y)
  have hG : Continuous G := hF.continuous.comp (continuous_const_smul _)
  have hGc : HasCompactSupport G := hc.comp_smul (inv_ne_zero t0.ne')
  let c : (ι → ℤ) → ℂ := fun m => ∫ y, cexp (-(2 * π * I * ∑ i, (m i : ℂ) * y i)) * G y
  have hc1 (m : ι → ℤ) : c m = t ^ n *
      ∫ y, cexp (-(2 * π * I * ∑ i, ((t • fun i => (m i : ℝ)) i : ℂ) * y i)) * F y := by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (ι → ℝ))
      (fun y => cexp (-(2 * π * I * ∑ i, ((t • fun i => (m i : ℝ)) i : ℂ) * y i)) * F y) t0.le
    rw [finrank_fintype_fun_eq_card, real_smul, ofReal_pow] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
    simp only [G, Pi.smul_apply, smul_eq_mul]
    congr 4
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  have hc2 (m : ι → ℤ) (hm : m ≠ 0) :
      ‖c m‖ ≤ B * ‖fun i => (m i : ℝ)‖ ^ (-((n + 1 : ℕ) : ℝ)) / t := by
    have h0 : 0 < ‖fun i => (m i : ℝ)‖ :=
      norm_pos_iff.2 fun h => hm (funext fun i => by simpa using congrFun h i)
    have := hB (t • fun i => (m i : ℝ))
    rw [norm_smul, Real.norm_of_nonneg t0.le] at this
    rw [hc1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg t0.le, Real.rpow_neg h0.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring
  have hcs : Summable c := by
    refine ((hsum.mul_left B).div_const t).of_norm_bounded_eventually ?_
    filter_upwards [(Set.finite_singleton (0 : ι → ℤ)).compl_mem_cofinite] with m hm
    exact hc2 m hm
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
    have h1 : Continuous fun x : ι → ℝ => ‖G x‖ * (1 + ‖x‖) ^ (n + 1) := by fun_prop
    obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support hGc.norm.mul_right
    refine ⟨C, fun x => ?_⟩
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact (le_abs_self _).trans (hC x)
  have hP := tsum_eq_tsum_fourier_pi hG (b := (n + 1 : ℕ)) (by simp [n]) hC hcs a
  change ‖∑' m : ι → ℤ, G (a + fun i => (m i : ℝ)) - _‖ ≤ _
  rw [hP]
  have hn (m : ι → ℤ) : ‖cexp (2 * π * I * ∑ i, (m i : ℂ) * a i)‖ = 1 := by
    rw [show 2 * π * I * ∑ i, (m i : ℂ) * a i = ((2 * π * ∑ i, (m i : ℝ) * a i : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  have hs2 : Summable fun m : ι → ℤ => c m * cexp (2 * π * I * ∑ i, (m i : ℂ) * a i) :=
    .of_norm (by simpa only [norm_mul, hn, mul_one] using hcs.norm)
  change ‖∑' m : ι → ℤ, c m * cexp (2 * π * I * ∑ i, (m i : ℂ) * a i) - _‖ ≤ _
  rw [hs2.tsum_eq_add_tsum_ite 0, hc1 0]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, exp_zero,
    mul_one, Pi.smul_apply, smul_eq_mul, ofReal_zero, neg_zero, one_mul, add_sub_cancel_left]
  rw [← tsum_mul_left, ← tsum_div_const]
  refine tsum_of_norm_bounded ((hsum.mul_left B).div_const t).hasSum fun m => ?_
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  split_ifs with hm
  · rw [norm_zero]; positivity
  · rw [norm_mul, hn, mul_one]; exact hc2 m hm

theorem exists_lattice_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {f : E → ℂ}
    (hf : ContDiff ℝ (finrank ℝ E + 1 : ℕ) f) (hc : HasCompactSupport f) : ∃ C : ℝ,
      ∀ (a : E) (t : ℝ), 1 ≤ t →
        ‖∑' v : L, f (t⁻¹ • (a + v)) - t ^ finrank ℝ E * (∫ x, f x ∂μ) / ZLattice.covolume L μ‖ ≤
          C / t := by
  classical
  let b₀ := Module.Free.chooseBasis ℤ L
  let b := b₀.ofZLatticeBasis ℝ
  have hn : finrank ℝ E = Fintype.card (Module.Free.ChooseBasisIndex ℤ L) :=
    finrank_eq_card_basis b
  let e := b.equivFunL.symm
  have he (x) : e x = ∑ i, x i • b i := b.equivFun_symm_apply x
  obtain ⟨C, hC⟩ := exists_pi_sum_le (F := fun y => f (e y)) (hn ▸ hf.comp e.contDiff)
    (hc.comp_homeomorph e.toHomeomorph)
  refine ⟨C, fun a t ht => ?_⟩
  have h1 : ∫ y, f (e y) = (∫ x, f x ∂μ) / ZLattice.covolume L μ := by
    have h2 : Measure.map e volume = b.addHaar := by
      rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def,
        Basis.map_addHaar]
      congr
      ext i
      simp [he, Pi.single_apply]
    have h3 : μ = μ b.parallelepiped • b.addHaar := by
      rw [Basis.addHaar_def]; exact Measure.addHaarMeasure_unique μ _
    have h4 : ZLattice.covolume L μ = μ.real b.parallelepiped := by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b₀ μ),
        measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ μ)]
      rfl
    have h5 := (ZLattice.covolume_pos L μ).ne'
    rw [show ∫ y, f (e y) = _ from (e.toHomeomorph.measurableEmbedding.integral_map f).symm,
      eq_div_iff (by exact_mod_cast h5), h4]
    conv_rhs => rw [h3, integral_smul_measure]
    change (∫ x, f x ∂(Measure.map e volume)) * _ = _
    rw [h2, real_smul, mul_comm]
    rfl
  have := hC (e.symm a) t ht
  simp only [map_smul, map_add, ContinuousLinearEquiv.apply_symm_apply] at this
  rw [h1, ← hn, ← mul_div_assoc] at this
  rw [← b₀.equivFun.symm.toEquiv.tsum_eq]
  convert this using 5 with m
  rw [he]
  simp [b, Int.cast_smul_eq_zsmul]

end Science.HeckeL
