import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.ConvolutionIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation GeneralLinearForms.Proofs₂.TateRankOneMatrixForm
variable {𝕜 : Type} [RCLike 𝕜]

lemma core (hch : ModulusCharacterKernelRules) (hhu : UnitsIntegralIsHaar) (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) (hkd : FactorKernelDecayContourShift) (htk : TateWeakFunctionalEquation) (hfc : WeakEquationConvolution) (hz1 : St_z1) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)
    (hμ : IsSelfDualMeasure μ) (l : ℕ) (x : CharacterEntry) (j : ℤ) (kL : 𝕜ˣ → ℂ) (hkL : IsRapidDecayAtZeroAndInfinity kL) (α : 𝕜 → ℂ) (a₀ : 𝓢(Mx 1 𝕜, ℂ)) (tr : ∀ τ, MatrixFourierTransform₂ μ a₀ τ = α (τ 0 0))
    (h1 : Continuous α) (h2 : HasCompactSupport α) (h3 : (0 : 𝕜) ∉ tsupport α) (P : GL (Fin l) 𝕜 → ℂ)
    (hP : ∀ M : ℝ, ∃ τ, M ≤ τ ∧ IGc μ (fun h => P h * ((md (dt h).val ^ τ : ℝ) : ℂ))) (a : 𝕜ˣ) :
    GeneralLinearIntegral μ (fun m₁ : GL (Fin 1) 𝕜 => a₀ m₁.val * ch x (dt m₁) * GeneralLinearIntegral μ (fun h => P h * cvU μ (fun t => leftFactorKernel j t / ch x t) kL (a * dt m₁ * dt h))) =
      UnitsIntegral μ (fun τ => α τ.val * md τ.val / ch x τ * GeneralLinearIntegral μ (fun h => P h * cvU μ kL (fun t => rightFactorKernel j t / ch x t) (a / τ * dt h))) := by
  have := hμ.1
  obtain ⟨-, -, -, chr, chadd, -, -, kd⟩ := hch 𝕜
  obtain ⟨kaLd, kaRd, -⟩ := hkd 𝕜 j
  obtain ⟨τ, hτ, hPτ⟩ := hP (1 - x.2.re)
  have K1 : IsRapidDecayAtZeroAndInfinity (cvU μ (fun t => leftFactorKernel j t / ch x t) kL) := (hcv 𝕜 μ hμ.1 _ _ ((kd _ kaLd).2.1 x) hkL).2.1
  have K2 : IsRapidDecayAtZeroAndInfinity (cvU μ kL (fun t => rightFactorKernel j t / ch x t)) := (hcv 𝕜 μ hμ.1 _ _ hkL ((kd _ kaRd).2.1 x)).2.1
  obtain ⟨C1, hC1⟩ := K1.2 τ
  obtain ⟨C2, hC2⟩ := K2.2 τ
  have hk : IUc μ (fun u : 𝕜ˣ => a₀ (c u⁻¹.val) * ch x u⁻¹ * ((md u.val ^ (-τ) : ℝ) : ℂ)) := by
    have z := ((hz1 𝕜 μ hμ.1 (ScalarSchwartzOfMatrixOne a₀)).1 (x + ((0 : ℤ), ((τ : ℝ) : ℂ))) (by simp; linarith))
    have z2 := (IU_comp_inv hhu μ hμ.1 _).2 z
    have e : (fun u : 𝕜ˣ => a₀ (c u⁻¹.val) * ch x u⁻¹ * ((md u.val ^ (-τ) : ℝ) : ℂ)) =
        fun u : 𝕜ˣ => (fun t : 𝕜ˣ => ScalarSchwartzOfMatrixOne a₀ t.val * ch (x + ((0 : ℤ), ((τ : ℝ) : ℂ))) t) u⁻¹ := by
      funext u
      beta_reduce
      rw [rankOneSchwartz_apply, chadd, ch0, Units.val_inv_eq_inv_val, modulus_inv₃, Real.inv_rpow (modulus_nonneg₆ _), Real.rpow_neg (modulus_nonneg₆ _)]
      ring
    rw [e]; exact z2
  have S1 := swap μ l P dt (fun x => (of x).det) (det_meas l) (fun x h => ConvolutionFunctionalEquation.detUnit_unit_val x h) (fun u : 𝕜ˣ => a₀ (c u⁻¹.val) * ch x u⁻¹) _ a τ C1 hPτ hk K1.1 hC1
  have S2 := swap μ l P dt (fun x => (of x).det) (det_meas l) (fun x h => ConvolutionFunctionalEquation.detUnit_unit_val x h) _ _ a τ C2 hPτ
    (integrable_kernel_mul_modulus_rpow hch hcv μ hμ.1 _ (kernelDecay_mul_modulus_div_char hch x α h1 h2 h3) (-τ)) K2.1 hC2
  have st : cvU μ (fun u => a₀ (c u⁻¹.val) * ch x u⁻¹) (cvU μ (fun t => leftFactorKernel j t / ch x t) kL) =
      cvU μ (fun τ => α τ.val * md τ.val / ch x τ) (cvU μ kL fun t => rightFactorKernel j t / ch x t) :=
    funext fun b => star hch hhu hcv hkd htk hfc μ hμ x j kL hkL α a₀ tr b
  rw [← S2, ← st, S1, ← (IU_comp_inv hhu μ hμ.1 _).1]
  apply glIntegral_fin_one_eq_unitsIntegral
  intro m
  have : (m.val : Mx 1 𝕜) = c (dt m).val := by rw [TateRankOneMatrixForm.detUnit_fin_one_val]; exact (c_eq _).symm
  rw [inv_inv, div_inv_eq_mul, ← this]

end GeneralLinearForms.Proofs₂.DescentLeftSide
