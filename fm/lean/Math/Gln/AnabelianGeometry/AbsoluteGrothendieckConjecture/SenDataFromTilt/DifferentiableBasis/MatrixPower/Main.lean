import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Derivative

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {J : Type} [Nonempty J]

theorem continuous_algebraMap_padic_padicComplex : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
  AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1
    (fun x => by rw [one_mul, padicComplex_norm_algebraMap])

theorem continuous_nullColScalarMatrix : Continuous (fun c : ℂ_[p] => (nullColScalarMatrix c : nullColMatrix ℂ_[p] J)) :=
  AddMonoidHomClass.continuous_of_bound (scalarMatrixHom (p := p) (J := J)) 1
    (fun x => by rw [one_mul]; exact norm_nullColScalarMatrix_le_norm x)

def binomialDiffCoeff (k : ℕ) (a : ℤ_[p]) : ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p] ((Ring.choose (a - 1) k : ℤ_[p]) : ℚ_[p]) -
    algebraMap ℚ_[p] ℂ_[p] ((Ring.choose (-1 : ℤ_[p]) k : ℤ_[p]) : ℚ_[p])) / ((k + 1 : ℕ) : ℂ_[p])

theorem binomialDiffCoeff_cont (k : ℕ) : Continuous (binomialDiffCoeff (p := p) k) := by
  unfold binomialDiffCoeff
  refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
  exact continuous_algebraMap_padic_padicComplex.comp (continuous_subtype_val.comp
    ((PadicInt.continuous_choose k).comp (continuous_id.sub continuous_const)))

theorem binomialDiffCoeff_zero (k : ℕ) : binomialDiffCoeff (p := p) k 0 = 0 := by
  unfold binomialDiffCoeff; rw [zero_sub, sub_self, zero_div]

theorem binomialDiffCoeff_le (k : ℕ) (a : ℤ_[p]) : ‖binomialDiffCoeff (p := p) k a‖ ≤ (k : ℝ) + 1 := by
  unfold binomialDiffCoeff
  refine norm_div_natCast_succ_le _ ?_ k
  have h1 := IsUltrametricDist.norm_add_le_max
    (algebraMap ℚ_[p] ℂ_[p] ((Ring.choose (a - 1) k : ℤ_[p]) : ℚ_[p]))
    (-(algebraMap ℚ_[p] ℂ_[p] ((Ring.choose (-1 : ℤ_[p]) k : ℤ_[p]) : ℚ_[p])))
  rw [← sub_eq_add_neg, norm_neg] at h1
  exact h1.trans (max_le (alg_le_one _) (alg_le_one _))

theorem matrixPadicPow_diffQuotient_sub_log_eq_tsum (Y : nullColMatrix ℂ_[p] J) (hT : ‖Y - 1‖ < 1) (a : ℤ_[p]) (ha : a ≠ 0) :
    nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y a - 1) - matrixLogSeries (Y - 1) =
      ∑' k : ℕ, nullColScalarMatrix (binomialDiffCoeff (p := p) k a) * (Y - 1) ^ (k + 1) := by
  set T := Y - 1 with hTdef
  have hι := fun x => padicScalarMatrixHom_le_one (p := p) (J := J) x
  have hc : ((a : ℚ_[p]) : ℂ_[p]) ≠ 0 := by
    intro h0
    have h1 : (a : ℚ_[p]) = 0 := (algebraMap ℚ_[p] ℂ_[p]).injective (by rw [map_zero]; exact h0)
    exact ha (PadicInt.coe_eq_zero.mp h1)
  rw [matrixPadicPow_eq_binomialSeriesEval, binomialSeriesEval_sub_one _ hι hT]
  have hS1 : Summable (fun k : ℕ => padicScalarMatrixHom (Ring.choose a (k + 1)) * T ^ (k + 1)) :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hT).comp_injective (add_left_injective 1))
      (fun k => norm_ringChoose_mul_pow_le _ hι T a (k + 1))
  have hS2 : Summable (fun k : ℕ => nullColScalarMatrix (logSeriesCoeff (p := p) k) * T ^ (k + 1)) := by
    refine Summable.of_norm_bounded (summable_succ_mul_pow_succ (norm_nonneg T) hT) (fun k => ?_)
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_nullColScalarMatrix_le_norm _).trans ?_) (norm_pow_le _ _)
      (norm_nonneg _) (by positivity))
    exact norm_div_natCast_succ_le _ (alg_le_one _) k
  rw [← hS1.tsum_mul_left, matrixLogSeries, ← (hS1.mul_left _).tsum_sub hS2]
  refine tsum_congr (fun k => ?_)
  have e1 : (nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ : nullColMatrix ℂ_[p] J) *
      (padicScalarMatrixHom (Ring.choose a (k + 1)) * T ^ (k + 1)) - nullColScalarMatrix (logSeriesCoeff (p := p) k) * T ^ (k + 1) =
      scalarMatrixHom ((((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
        algebraMap ℚ_[p] ℂ_[p] ((Ring.choose a (k + 1) : ℤ_[p]) : ℚ_[p]) - logSeriesCoeff (p := p) k) *
        T ^ (k + 1) := by
    rw [map_sub, map_mul, sub_mul, mul_assoc]; rfl
  rw [e1]
  congr 1
  show (nullColScalarMatrix _ : nullColMatrix ℂ_[p] J) = nullColScalarMatrix _
  congr 1
  let φ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hid := congrArg φ (choose_id a k)
  rw [map_mul, map_mul, map_natCast] at hid
  have hk : ((k + 1 : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hc' : φ a ≠ 0 := hc
  change (φ a)⁻¹ * φ (Ring.choose a (k + 1)) - φ (Ring.choose (-1) k) / ((k + 1 : ℕ) : ℂ_[p]) =
    (φ (Ring.choose (a - 1) k) - φ (Ring.choose (-1) k)) / ((k + 1 : ℕ) : ℂ_[p])
  have hA : φ (Ring.choose a (k + 1)) = φ a * φ (Ring.choose (a - 1) k) / ((k + 1 : ℕ) : ℂ_[p]) := by
    rw [eq_div_iff hk, mul_comm]; exact hid
  rw [hA, mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ hc', one_mul, div_sub_div_same]

theorem tendsto_matrixPadicPow_diffQuotient_log (Y : nullColMatrix ℂ_[p] J) (hT : ‖Y - 1‖ < 1) :
    Tendsto (fun a : ℤ_[p] => ‖nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y a - 1) -
      matrixLogSeries (Y - 1)‖) (𝓝[≠] 0) (𝓝 0) := by
  set T := Y - 1 with hTdef
  have hsum : Tendsto (fun a : ℤ_[p] => ∑' k : ℕ, nullColScalarMatrix (binomialDiffCoeff (p := p) k a) * T ^ (k + 1))
      (𝓝[≠] 0) (𝓝 (∑' _k : ℕ, (0 : nullColMatrix ℂ_[p] J))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_succ_mul_pow_succ (norm_nonneg T) hT)
      (fun k => ?_) (Eventually.of_forall fun a k => ?_)
    · have h1 : Tendsto (fun a : ℤ_[p] => binomialDiffCoeff (p := p) k a) (𝓝[≠] 0) (𝓝 0) := by
        have := (binomialDiffCoeff_cont (p := p) k).tendsto 0
        rw [binomialDiffCoeff_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := ((continuous_nullColScalarMatrix (p := p) (J := J)).tendsto 0).comp h1
      have h3 := h2.mul_const (T ^ (k + 1))
      have e0 : (nullColScalarMatrix (0 : ℂ_[p]) : nullColMatrix ℂ_[p] J) = 0 := map_zero (scalarMatrixHom (p := p) (J := J))
      rw [e0, zero_mul] at h3
      exact h3
    · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_nullColScalarMatrix_le_norm _).trans (binomialDiffCoeff_le k a))
        (norm_pow_le _ _) (norm_nonneg _) (by positivity))
  rw [tsum_zero] at hsum
  have hn := hsum.norm
  rw [norm_zero] at hn
  refine hn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [matrixPadicPow_diffQuotient_sub_log_eq_tsum Y hT a ha]

theorem matrixPadicPowProps_holds : matrixPadicPowProps p := by
  intro J _ Y hY
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hT : ‖Y - 1‖ < 1 := lt_of_le_of_lt hY (inv_lt_one_of_one_lt₀ hp1)
  have hι := fun x => padicScalarMatrixHom_le_one (p := p) (J := J) x
  have hιc := padicScalarMatrixHom_cont (p := p) (J := J)
  have hfun : matrixPadicPow p Y = binomialSeriesEval padicScalarMatrixHom (Y - 1) := rfl
  refine ⟨fun n => ?_, fun a b => ?_, ?_, fun a => ?_,
    matrixLogSeries (Y - 1), matrixLogSeries_norm _ hY, tendsto_matrixPadicPow_diffQuotient_log Y hT⟩
  · rw [hfun, binomialSeriesEval_nat, add_sub_cancel]
  · rw [hfun]; exact binomialSeriesEval_add _ hι hιc hT a b
  · rw [hfun]; exact binomialSeriesEval_cont _ hι hιc hT
  · rw [hfun]; exact binomialSeriesEval_norm _ hι hT a

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
