import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.ExchangeOfIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.MellinTransformFubini GeneralLinearForms.Proofs₂.MellinTransformInterpolation

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → ArchimedeanWhittakerIntegrals.St_Mc → ArchimedeanWhittakerIntegrals.ConvolutionMellinTransform → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.St_hg → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ExistsRadialKernelOfMellin → MellinDerivativeUnderIntegral → ModerateGrowthSplitting →
    SchwartzDetKernelIntegrable → MellinKernelFubini → ZetaDerivativeAsKernelOperator := by
  intro hc hkl hgi hMb hMc hMa hfm hhg hhu hkin K1 K2 K3 K4 𝕜 _ _ _ μ n L Ψ s₀ m sd
  have hμ := sd.1
  obtain ⟨bu, νU, hU, hνU⟩ := hhu 𝕜 μ hμ
  obtain ⟨ν, hH, hRi, hIi, hν⟩ := hhg 𝕜 μ hμ n
  obtain ⟨c, c0, hkl⟩ := hkl 𝕜 μ hμ
  obtain ⟨k₀, kd0, -, mk0⟩ := hkin 𝕜 μ (fun s => exp (s ^ 2)) hμ stripDecay_exp
  obtain ⟨kdL, kdR, hMel, -⟩ := hkl 0 k₀ kd0 L
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ sd n Ψ
  obtain ⟨mm, mp, mc, hch, -, -, -, hkd⟩ := hc 𝕜
  generalize hkL : leftListKernel μ 0 k₀ L = kL at kdL hMel
  generalize hkR : rightListKernel μ 0 k₀ L = kR at kdR hMel
  have kdR' : IsRapidDecayAtZeroAndInfinity fun t : 𝕜ˣ => kR (1 / t) := (hkd kR kdR).2.2.2.1 1
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun s => c ^ L.length * ((L : Multiset CharacterEntry).map fun x => exp ((s + x.2) ^ 2)).prod * exp (s ^ 2) := ⟨_, rfl⟩
  have dY : Differentiable ℂ Y := by
    rw [hY]; exact ((pe (L : Multiset CharacterEntry)).1.const_mul _).mul (differentiable_id.pow 2).cexp
  have Y0 : ∀ s, Y s ≠ 0 := fun s => by
    rw [hY]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ c0) ((pe (L : Multiset CharacterEntry)).2 s)) (exp_ne_zero _)
  obtain ⟨coef, hcoef⟩ : ∃ coef : ℕ → ℂ, coef = fun i => (m.choose i : ℂ) * iteratedDeriv i (fun s => (Y s)⁻¹) s₀ := ⟨_, rfl⟩
  obtain ⟨χ₁, χ₂, r1, r2, hχ⟩ := K2 𝕜 (fun a => ∑ i ∈ Finset.range (m + 1), coef i * auxiliaryCompatibilityDatum (m - i) s₀ a) (m + ⌈|(-s₀.re)|⌉₊)
    (∑ i ∈ Finset.range (m + 1), ‖coef i‖) (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_logCharacter hc _ _)) fun t => by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_logCharacter_le hc (Nat.sub_le _ _) s₀ t) (norm_nonneg _)
  have rK1 : IsRapidDecayAtInfinity fun t : 𝕜ˣ => UnitsIntegral μ fun a => χ₁ a * kL (a * t⁻¹) := by
    have := (hMa 𝕜 μ hμ χ₁ kL r1 kdL).2.1
    simpa only [mul_comm] using this
  have rK2 : IsRapidDecayAtInfinity fun t : 𝕜ˣ => UnitsIntegral μ fun a => χ₂ a⁻¹ * kR (1 / (a * t⁻¹)) := by
    have := (hMa 𝕜 μ hμ (fun a => χ₂ a⁻¹) (fun t => kR (1 / t)) r2 kdR').2.1
    simpa only [mul_comm] using this
  have km1 := K3 𝕜 μ n Ψ (fun t => UnitsIntegral μ fun a => χ₁ a * kL (a * t)) (((n : ℝ) - 1) / 2) hμ rK1
  have km2 := K3 𝕜 μ n Ψ' (fun t => UnitsIntegral μ fun a => χ₂ a⁻¹ * kR (1 / (a * t))) (((n : ℝ) + 1) / 2) hμ rK2
  refine ⟨_, kernelCondition_add hν km1 (kernelCondition_inv hν km2), fun H _ j w gg g E σ dE hE => ?_⟩
  obtain ⟨lg, fe⟩ := gg
  replace fe := fe 0 k₀ kd0
  rw [hkL, hkR] at fe
  have cw : Continuous fun x => w (g * j x) := by obtain ⟨r, hr⟩ := lg; exact (hr g).1
  have cw' : Continuous fun x : GL (Fin n) 𝕜 => w (g * j x⁻¹) := cw.comp continuous_inv
  have cS : ∀ Φ : 𝓢(Mx n 𝕜, ℂ), Continuous fun x : GL (Fin n) 𝕜 => Φ x.val := fun Φ => by
    have h : Continuous fun x : GL (Fin n) 𝕜 => (x.val : Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val
    exact Φ.continuous.comp h
  have d0 : ∀ x : GL (Fin n) 𝕜, 0 < md (dt x).val := fun x => mp _ (dt x).ne_zero
  have cp : ∀ e : ℝ, Continuous fun x : GL (Fin n) 𝕜 => ((md (dt x).val ^ e : ℝ) : ℂ) := fun e =>
    continuous_ofReal.comp (cm.rpow_const fun x => Or.inl (d0 x).ne')
  obtain ⟨σL, iL'⟩ := allσ ν (fun x => Ψ x.val * w (g * j x)) (fun x => md (dt x).val) d0 (((n : ℝ) - 1) / 2)
    (fun e => (((cS Ψ).mul cw).mul (cp e)).aestronglyMeasurable) fun ρ => by
      obtain ⟨σ', p, h, -⟩ := hgi 𝕜 μ hμ n H j w lg ρ Ψ g
      exact ⟨σ', p, (hν _).1.1 h⟩
  obtain ⟨σR, iR'⟩ := allσ ν (fun x => Ψ' x.val * w (g * j x⁻¹)) (fun x => md (dt x).val) d0 (((n : ℝ) + 1) / 2)
    (fun e => (((cS Ψ').mul cw').mul (cp e)).aestronglyMeasurable) fun ρ => by
      obtain ⟨σ', p, -, h, -⟩ := hgi 𝕜 μ hμ n H j w lg ρ Ψ' g
      exact ⟨σ', p, (hν _).1.1 h⟩
  obtain ⟨cA, hcA⟩ : ∃ cA : 𝕜ˣ → ℂ, cA = fun a => ∫ x, Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * kL (a * dt x) ∂ν := ⟨_, rfl⟩
  have hfe : ∀ a, cA a = ∫ y, Ψ' y.val * w (g * j y⁻¹) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) * kR (a * (dt y)⁻¹) ∂ν := fun a => by
    have := fe a Ψ g
    rw [(hν _).2, (hν _).2] at this
    rw [hcA]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (this.trans (integral_congr_ae (.of_forall fun x => ?_)))
    · simp only; ring
    · simp only [div_eq_mul_inv]; rw [show Ψ' x.val = MatrixFourierTransform₂ μ Ψ x.val from hΨ' _]; ring
  have mdt : Measurable (dt : GL (Fin n) 𝕜 → 𝕜ˣ) := continuous_detUnit₄.measurable
  have hL := fun σ (h : σL < σ) => hMc 𝕜 μ hμ _ ν dt _ kL mdt kdL σ (iL' σ h)
  have hR := fun σ (h : σ < -σR) => hMc 𝕜 μ hμ _ ν (fun y => (dt y)⁻¹) (fun y => Ψ' y.val * w (g * j y⁻¹) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) kR
    mdt.inv kdR σ (by
      have := iR' (-σ) (by linarith)
      refine this.congr (.of_forall fun y => ?_)
      simp only [modulus_val_inv]
      rw [Real.inv_rpow (d0 y).le, Real.rpow_neg (d0 y).le])
  have kdA : IsRapidDecayAtZeroAndInfinity cA := by
    refine ⟨by rw [hcA]; exact (hL (σL + 1) (by linarith)).1, fun τ => ?_⟩
    obtain ⟨C1, h1⟩ := (hL (max τ (σL + 1)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))).2.1
    obtain ⟨C2, h2⟩ := (hR (min τ (-σR - 1)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))).2.1
    refine ⟨|C1| + |C2|, fun a => ?_⟩
    have h2a := h2 a
    rw [← hfe a] at h2a
    have h1a := h1 a
    rw [← show cA a = _ from congrFun hcA a] at h1a
    exact interp (mp _ a.ne_zero) (le_max_left _ _) (min_le_left _ _) h1a h2a
  have hME : ∀ s : ℂ, max σ σL < s.re → UnitsMellinTransform μ cA (0, s) = Y s * E s := fun s hs => by
    have e1 := ((hL s.re ((le_max_right _ _).trans_lt hs)).2.2 (0, s) rfl).2
    rw [← hcA, (hMel s).1, entireLeftFactor_eq_prod, mk0] at e1
    rw [e1, ← hE s ((le_max_left _ _).trans_lt hs), hY, GodementJacquetIntegralLeft, (hν _).2]
    have : ∫ x, Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * ch (0, s) (dt x) ∂ν =
        ∫ y, Ψ y.val * w (g * j y) * ch (0, s) (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) ∂ν :=
      integral_congr_ae (.of_forall fun x => by simp only; ring)
    rw [this]; ring
  rw [leib dE (hMb 𝕜 μ hμ cA kdA 0).1 dY Y0 _ hME m s₀]
  have sL := side K4 hμ ν (fun x => Ψ x.val) (fun x => w (g * j x)) kL χ₁ _ σL kdL r1 iL'
  have sR := side K4 hμ ν (fun x => Ψ' x.val) (fun x => w (g * j x⁻¹)) (fun t => kR (1 / t)) (fun a => χ₂ a⁻¹) _ σR kdR' r2 iR'
  have eR : (fun a : 𝕜ˣ => χ₂ a⁻¹ * ∫ x, Ψ' x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) * kR (1 / (a * dt x)) ∂ν) =
      fun a => χ₂ a⁻¹ * cA a⁻¹ := funext fun a => by
    rw [hfe]; simp only [one_div, mul_inv]
  rw [eR] at sR
  have eL : (fun a : 𝕜ˣ => χ₁ a * ∫ x, Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * kL (a * dt x) ∂ν) =
      fun a => χ₁ a * cA a := by rw [hcA]
  rw [eL] at sL
  have fin := fin1 νU hνU cA χ₁ χ₂ m coef (fun i => auxiliaryCompatibilityDatum i s₀) sL.2.1 sR.2.1 (fun i => (K1 𝕜 μ cA i s₀ hμ kdA).1) hχ
  have e3 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * iteratedDeriv i (fun s => (Y s)⁻¹) s₀ * iteratedDeriv (m - i) (fun s => UnitsMellinTransform μ cA (0, s)) s₀ =
      ∑ i ∈ Finset.range (m + 1), coef i * UnitsIntegral μ fun a => cA a * auxiliaryCompatibilityDatum (m - i) s₀ a :=
    Finset.sum_congr rfl fun i _ => by rw [(K1 𝕜 μ cA (m - i) s₀ hμ kdA).2, hcoef]; rfl
  rw [e3, ← fin, ← sL.2.2, ← sR.2.2, ArchimedeanModels.Rb, (hν _).2]
  have i2 := sR.1.comp_inv
  simp only [inv_inv] at i2
  rw [← integral_inv_eq_self (fun x => Ψ' x.val * (UnitsIntegral μ fun a => χ₂ a⁻¹ * kR (1 / (a * dt x))) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) * w (g * j x⁻¹)) ν]
  simp only [inv_inv]
  rw [← integral_add sL.1 i2]
  exact integral_congr_ae (.of_forall fun x => by simp only; ring)

end GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
