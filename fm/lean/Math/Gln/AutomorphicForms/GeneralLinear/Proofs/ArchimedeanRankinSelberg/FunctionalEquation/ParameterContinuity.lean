import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.ParabolicInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.FunctionalEquation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionRemoval
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem continuous_modulus_rpow (s : ℝ) : Continuous fun t : 𝕜ˣ => md t.val ^ s :=
  (modulus_continuous₄.comp Units.continuous_val).rpow_const fun t => Or.inl (md_pos t.ne_zero).ne'

theorem kernelDecay_of_hasCompactSupport (k : 𝕜ˣ → ℂ) (hk : Continuous k) (hc : HasCompactSupport k) : IsRapidDecayAtZeroAndInfinity k := by
  refine ⟨hk, fun σ => ?_⟩
  have h1 : Continuous fun t : 𝕜ˣ => k t * ((md t.val ^ (-σ) : ℝ) : ℂ) := hk.mul (continuous_ofReal.comp (continuous_modulus_rpow _))
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support hc.mul_right
  refine ⟨C, fun t => ?_⟩
  have h := hC t
  have hp := md_pos t.ne_zero
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.rpow_neg hp.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hp _)] at h
  exact h

theorem eq_of_integral_conj_sub_mul_eq {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (b : X → ℝ) (hb : Continuous b) (bc : HasCompactSupport b) (b0 : ∀ u, 0 ≤ b u) (x : X) (b1 : b x = 1) (A B : X → ℂ) (hA : Continuous A) (hB : Continuous B)
    (e : ∫ u, (b u : ℂ) * conj (A u - B u) * A u ∂ν = ∫ u, (b u : ℂ) * conj (A u - B u) * B u ∂ν) : A x = B x := by
  have bC : HasCompactSupport fun u : X => ((b u : ℝ) : ℂ) := bc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have kc : Continuous fun u => (b u : ℂ) * conj (A u - B u) := (continuous_ofReal.comp hb).mul (continuous_conj.comp (hA.sub hB))
  have ks : HasCompactSupport fun u => (b u : ℂ) * conj (A u - B u) := bC.mul_right
  have i1 : Integrable (fun u => (b u : ℂ) * conj (A u - B u) * A u) ν := (kc.mul hA).integrable_of_hasCompactSupport ks.mul_right
  have i2 : Integrable (fun u => (b u : ℂ) * conj (A u - B u) * B u) ν := (kc.mul hB).integrable_of_hasCompactSupport ks.mul_right
  have e2 : ∫ u, ((b u * ‖A u - B u‖ ^ 2 : ℝ) : ℂ) ∂ν = 0 := by
    rw [← sub_eq_zero, ← integral_sub i1 i2] at e
    rw [← e]
    congr 1; funext u
    rw [← mul_sub, mul_assoc, Complex.conj_mul']
    push_cast; ring
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at e2
  have hc : Continuous fun u => b u * ‖A u - B u‖ ^ 2 := hb.mul ((hA.sub hB).norm.pow 2)
  have hs : HasCompactSupport fun u => b u * ‖A u - B u‖ ^ 2 := bc.mul_right
  have hn : (0 : X → ℝ) ≤ fun u => b u * ‖A u - B u‖ ^ 2 := by
    intro u
    show (0 : ℝ) ≤ b u * ‖A u - B u‖ ^ 2
    exact mul_nonneg (b0 u) (pow_nonneg (norm_nonneg _) _)
  rcases eq_or_ne (A x) (B x) with h | hne
  · exact h
  · exfalso
    have hx : (fun u => b u * ‖A u - B u‖ ^ 2) x ≠ 0 := by
      show b x * ‖A x - B x‖ ^ 2 ≠ 0
      rw [b1, one_mul]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
    exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := ν) hs hn hx).ne' e2

theorem vanish (hu : UnitsIntegralIsHaar) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (A B : 𝕜ˣ → ℂ)
    (hA : Continuous A) (hB : Continuous B) (a : 𝕜ˣ)
    (h : ∀ k, IsRapidDecayAtZeroAndInfinity k → UnitsIntegral μ (fun u => k u * A (a / u)) = UnitsIntegral μ (fun u => k u * B (a / u))) : A a = B a := by
  obtain ⟨bs, ν, hν, hI⟩ := hu 𝕜 μ hμ
  have lc : LocallyCompactSpace 𝕜ˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  obtain ⟨b, b1, -, bc, b01⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : 𝕜ˣ))) isClosed_empty (Set.disjoint_empty _)
  have hA' : Continuous fun u : 𝕜ˣ => A (a / u) := hA.comp (continuous_const.div' continuous_id)
  have hB' : Continuous fun u : 𝕜ˣ => B (a / u) := hB.comp (continuous_const.div' continuous_id)
  have bC : HasCompactSupport fun u : 𝕜ˣ => ((b u : ℝ) : ℂ) := bc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have e := h (fun u => (b u : ℂ) * conj (A (a / u) - B (a / u)))
    (kernelDecay_of_hasCompactSupport _ ((continuous_ofReal.comp b.continuous).mul (continuous_conj.comp (hA'.sub hB'))) bC.mul_right)
  rw [(hI _).2, (hI _).2] at e
  have := eq_of_integral_conj_sub_mul_eq ν b b.continuous bc (fun u => (b01 u).1) 1 (b1 (Set.mem_singleton _)) _ _ hA' hB' e
  simpa using this

theorem cont [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (P : GL (Fin n) 𝕜 → ℂ) (δ : GL (Fin n) 𝕜 → 𝕜ˣ) (κ : 𝕜ˣ → ℂ) (τ C : ℝ)
    (hP : IGc μ (fun x => P x * ((md (δ x).val ^ τ : ℝ) : ℂ))) (hκ : Continuous κ) (hκb : ∀ t, ‖κ t‖ ≤ C * md t.val ^ τ)
    (hI : ∀ a : 𝕜ˣ, IGc μ (fun x => P x * κ (a * δ x))) : Continuous fun a : 𝕜ˣ => GeneralLinearIntegral μ (fun x => P x * κ (a * δ x)) := by
  have fc : FirstCountableTopology 𝕜ˣ := Units.isEmbedding_val₀.isInducing.firstCountableTopology
  have h1 : Continuous fun a : 𝕜ˣ => ∫ x, ex0 (fun x => P x * κ (a * δ x)) x / md (of x).det ^ n * ((md a.val ^ (-τ) : ℝ) : ℂ) ∂muM μ n n := by
    refine continuous_of_dominated (bound := fun x => C * ‖ex0 (fun x => P x * ((md (δ x).val ^ τ : ℝ) : ℂ)) x / md (of x).det ^ n‖)
      (fun a => ((hI a).mul_const _).aestronglyMeasurable) (fun a => Eventually.of_forall fun x => ?_) (hP.norm.const_mul C)
      (Eventually.of_forall fun x => ?_)
    · by_cases hx : IsUnit (of x)
      · rw [extendByZero_of_isUnit₂ _ hx, extendByZero_of_isUnit₂ _ hx]
        have pa := md_pos a.ne_zero
        have pd := md_pos (δ hx.unit).ne_zero
        have hb := hκb (a * δ hx.unit)
        rw [Units.val_mul, modulus_mul_distrib, Real.mul_rpow pa.le pd.le] at hb
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg pa.le _), Real.norm_of_nonneg (Real.rpow_nonneg pd.le _)]
        rw [Real.rpow_neg pa.le]
        have pp := Real.rpow_pos_of_pos pa τ
        calc ‖P hx.unit‖ * ‖κ (a * δ hx.unit)‖ / ‖(md (of x).det : ℂ) ^ n‖ * (md a.val ^ τ)⁻¹
            ≤ ‖P hx.unit‖ * (C * (md a.val ^ τ * md (δ hx.unit).val ^ τ)) / ‖(md (of x).det : ℂ) ^ n‖ * (md a.val ^ τ)⁻¹ := by gcongr
          _ = C * (‖P hx.unit‖ * md (δ hx.unit).val ^ τ / ‖(md (of x).det : ℂ) ^ n‖) := by field_simp
      · rw [extendByZero_of_not_isUnit₃ _ hx, extendByZero_of_not_isUnit₃ _ hx]; simp
    · by_cases hx : IsUnit (of x)
      · simp only [extendByZero_of_isUnit₂ _ hx]
        exact ((continuous_const.mul (hκ.comp (continuous_mul_const (δ hx.unit)))).div_const _).mul (continuous_ofReal.comp (continuous_modulus_rpow _))
      · simp only [extendByZero_of_not_isUnit₃ _ hx, zero_div, zero_mul]; exact continuous_const
  have h2 : (fun a : 𝕜ˣ => GeneralLinearIntegral μ (fun x => P x * κ (a * δ x))) = fun a : 𝕜ˣ =>
      (∫ x, ex0 (fun x => P x * κ (a * δ x)) x / md (of x).det ^ n * ((md a.val ^ (-τ) : ℝ) : ℂ) ∂muM μ n n) * ((md a.val ^ τ : ℝ) : ℂ) := by
    funext a
    have pa := md_pos a.ne_zero
    rw [integral_mul_const, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add pa]
    simp [GeneralLinearIntegral]
  rw [h2]
  exact h1.mul (continuous_ofReal.comp (continuous_modulus_rpow _))

end GeneralLinearForms.Proofs₂.ConvolutionRemoval
