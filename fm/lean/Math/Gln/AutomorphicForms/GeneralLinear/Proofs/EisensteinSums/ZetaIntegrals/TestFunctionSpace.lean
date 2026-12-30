import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions

theorem mp2 (d : ℝ) (hd : d ≠ 0) (z : ℂ) : cc d ^ 2 * mp d z = mp d (z + 2) := by
  have h1 : md d = |d| := by simp [md, dd]
  have h2 : cc d = (d : ℂ) := by simp [cc]
  have hp : 0 < |d| := abs_pos.mpr hd
  have h3 : ((d : ℂ)) ^ 2 = exp (2 * (Real.log |d| : ℝ)) := by
    have : (2 : ℂ) * (Real.log |d| : ℝ) = ((2 * Real.log |d| : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp, two_mul, Real.exp_add, Real.exp_log hp, abs_mul_abs_self]
    push_cast; ring
  unfold mp
  rw [h1, h2, h3, ← Complex.exp_add]
  congr 1; ring

theorem cpt {n : ℕ} (β Ψ : 𝓢(Mx n ℝ, ℂ)) (hβ : Cpt β) (h : tsupport Ψ ⊆ tsupport β) : Cpt Ψ :=
  ⟨Ψ.continuous, hβ.2.1.of_isClosed_subset (isClosed_tsupport _) h, h.trans hβ.2.2⟩

theorem one (hD : ArchimedeanModels.DeterminantOperatorFourierTransform) (μ : Measure ℝ) (n : ℕ) (β : 𝓢(Mx n ℝ, ℂ)) (hμ : μ.IsAddHaarMeasure) (hβ : Cpt β) :
    ∃ Ψ : 𝓢(Mx n ℝ, ℂ), Cpt Ψ ∧ ∀ y, MatrixFourierTransform₂ μ Ψ y = ((-(2 * Real.pi * I)) ^ n) ^ 2 * (cc (of y).det ^ 2 * MatrixFourierTransform₂ μ β y) := by
  obtain ⟨⟨Ψ1, _, s1, f1⟩, _⟩ := hD ℝ μ n β hμ
  obtain ⟨⟨Ψ2, _, s2, f2⟩, _⟩ := hD ℝ μ n Ψ1 hμ
  refine ⟨Ψ2, cpt β Ψ2 hβ (s2.trans s1), fun y => ?_⟩
  rw [f2, f1]; ring

theorem main : ArchimedeanModels.DeterminantOperatorFourierTransform → GeneralLinearForms.EisensteinSums.ExistsTestFunctionVanishingSingular := by
  intro hD μ ι _ n β hμ hβ
  choose Ψ hc hf using fun i => one hD μ n (β i) hμ (hβ i)
  have hC : ((-(2 * Real.pi * I)) ^ n) ^ 2 ≠ 0 := by
    apply pow_ne_zero; apply pow_ne_zero
    simp [Real.pi_ne_zero]
  refine ⟨Ψ, ∏ _i : ι, ((-(2 * Real.pi * I)) ^ n) ^ 2, Finset.prod_ne_zero_iff.mpr fun _ _ => hC, hc, ?_, ?_⟩
  · intro i y hy
    rw [hf, hy]; simp [cc]
  · intro m s
    unfold ArchimedeanZetaIntegral₃
    rw [← integral_const_mul]
    congr 1; funext X
    unfold ZIi
    by_cases h : ∀ i, IsUnit (of (X i))
    · have hp : (∏ i, MatrixFourierTransform₂ μ (Ψ i) (X i)) * ∏ i, mp (of (X i)).det (s - ((n : ℂ) + 1) / 2)
          = (∏ _i : ι, ((-(2 * Real.pi * I)) ^ n) ^ 2) * ((∏ i, MatrixFourierTransform₂ μ (β i) (X i)) * ∏ i, mp (of (X i)).det (s + 2 - ((n : ℂ) + 1) / 2)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hd : (of (X i)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (h i)).ne_zero
        rw [hf, show s + 2 - ((n : ℂ) + 1) / 2 = s - ((n : ℂ) + 1) / 2 + 2 by ring, ← mp2 _ hd]
        ring
      linear_combination (if h : ∀ i, IsUnit (of (X i)) then m fun i => (h i).unit else 0) * hp
    · simp [h]

end GeneralLinearForms.Proofs₂.TestFunctionSpace
