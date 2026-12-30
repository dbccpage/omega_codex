import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.TwoBlockConvolution

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.MellinTransformFubini

variable {𝕜 : Type} [RCLike 𝕜]

lemma zero_lt_modulus_unit (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _

lemma char_zero_real_eq_modulus_rpow (σ : ℝ) (t : 𝕜ˣ) : ch ((0 : ℤ), (σ : ℂ)) t = ((md t.val ^ σ : ℝ) : ℂ) := by
  unfold ArchimedeanWhittaker.ch
  simp only [zpow_zero, one_mul]
  rw [Real.rpow_def_of_pos (zero_lt_modulus_unit t), ofReal_exp]
  push_cast
  rw [mul_comm]

lemma hw (σ ρ₁ ρ₂ : ℝ) (t₁ t₂ : 𝕜ˣ) : ((md t₁.val ^ (σ + ρ₁) * md t₂.val ^ (σ + ρ₂) : ℝ) : ℂ) =
    ch ((0 : ℤ), (σ : ℂ)) t₁ * ch ((0 : ℤ), (σ : ℂ)) t₂ * ((md t₁.val ^ ρ₁ : ℝ) * (md t₂.val ^ ρ₂ : ℝ)) := by
  rw [char_zero_real_eq_modulus_rpow, char_zero_real_eq_modulus_rpow, Real.rpow_add (zero_lt_modulus_unit t₁), Real.rpow_add (zero_lt_modulus_unit t₂)]
  push_cast; ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ]
  (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] (hk : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)

include hk in
lemma side2 (hch : ModulusCharacterKernelRules) (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) (hgi : GLProductIntegralConvergence) {i l : ℕ} (Y : Mx i 𝕜 × Mx l 𝕜 → ℂ) (hY : IsContinuousRapidlyDecreasing₂ Y)
    (θ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (hθ : HasModerateGrowthTwoVariables θ) (e : Bool) (ρ₁ ρ₂ : ℝ) {P₁ P₂ : 𝕜ˣ → ℂ} (h₁ : IsRapidDecayAtZeroAndInfinity P₁) (h₂ : IsRapidDecayAtZeroAndInfinity P₂) (a : 𝕜ˣ) :
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => Y (m₁.val, m₂.val) * θ (if e then m₁⁻¹ else m₁) (if e then m₂⁻¹ else m₂) *
      cvU μ P₁ P₂ (a * (dt m₁ * dt m₂)) * ((md (dt m₁).val ^ ρ₁ : ℝ) * (md (dt m₂).val ^ ρ₂ : ℝ))) =
    ∫ u, GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => Y (m₁.val, m₂.val) * θ (if e then m₁⁻¹ else m₁) (if e then m₂⁻¹ else m₂) *
      (P₁ (u * dt m₁) * P₂ (a / u * dt m₂)) * ((md (dt m₁).val ^ ρ₁ : ℝ) * (md (dt m₂).val ^ ρ₂ : ℝ))) ∂ν := by
  obtain ⟨σ, hσ⟩ := hgi 𝕜 μ inferInstance i l Y θ hY hθ ρ₁ ρ₂
  have hF := hσ σ σ le_rfl le_rfl e e
  have D := (hch 𝕜).2.2.2.1 ((0 : ℤ), (σ : ℂ))
  have hm : ∀ t u : 𝕜ˣ, ch ((0 : ℤ), (σ : ℂ)) (t * u) = ch ((0 : ℤ), (σ : ℂ)) t * ch ((0 : ℤ), (σ : ℂ)) u := fun t u => (D.2.2 t u).1
  have hne : ∀ t : 𝕜ˣ, ch ((0 : ℤ), (σ : ℂ)) t ≠ 0 := fun t => (D.2.2 t 1).2.1
  have hinv : ∀ t : 𝕜ˣ, ch ((0 : ℤ), (σ : ℂ)) t⁻¹ = (ch ((0 : ℤ), (σ : ℂ)) t)⁻¹ := fun t => (D.2.2 t 1).2.2.1
  have k₁ := ((hch 𝕜).2.2.2.2.2.2.2 P₁ h₁).2.1 ((0 : ℤ), (σ : ℂ))
  have k₂ := ((hch 𝕜).2.2.2.2.2.2.2 P₂ h₂).2.1 ((0 : ℤ), (σ : ℂ))
  have hcl := (hcv 𝕜 μ inferInstance P₁ P₂ h₁ h₂).2.2.2.2.1 ((0 : ℤ), (σ : ℂ))
  have S := side μ ν hk hch hcv (ch ((0 : ℤ), (σ : ℂ)) a) k₁ k₂ a _ hF
  refine Eq.trans ?_ (S.trans ?_)
  · congr 1; funext m₁; congr 1; funext m₂
    rw [hw, ← hcl, hm, hm]
    have := hne a; have := hne (dt m₁); have := hne (dt m₂)
    field_simp
  · congr 1; funext u; congr 1; funext m₁; congr 1; funext m₂
    rw [hw, hm, hm, div_eq_mul_inv a u, hm, hinv]
    have := hne a; have := hne (dt m₁); have := hne (dt m₂); have := hne u
    field_simp

omit [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] in
lemma unitsConv_comp_inv (hhu : UnitsIntegralIsHaar) (hμ : μ.IsAddHaarMeasure) (Q₁ Q₂ : 𝕜ˣ → ℂ) (s : 𝕜ˣ) :
    cvU μ (fun t => Q₁ (1 / t)) (fun t => Q₂ (1 / t)) s = cvU μ Q₁ Q₂ s⁻¹ := by
  unfold cvU
  rw [← (GeneralLinearForms.Proofs₂.DescentLeftSide.IU_comp_inv hhu μ hμ (fun v => Q₁ v * Q₂ (s⁻¹ / v))).1]
  congr 1; funext u
  show Q₁ (1 / u) * Q₂ (1 / (s / u)) = _
  rw [one_div, one_div, inv_div, inv_div_inv]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → DoubleFourierSchwartzInversion → GLProductIntegralConvergence → WeakEquationTwoVariables → ArchimedeanRankinSelberg.St_two := by
  intro hch hhu hcv hpfd hgi htwo 𝕜 _ _ _ μ hμ i l θ P₁ Q₁ P₂ Q₂ hθ hP₁ hQ₁ hP₂ hQ₂ hE₁ hE₂ X a
  have := hμ.1
  obtain ⟨hB, ν, hν, hk⟩ := hhu 𝕜 μ hμ.1
  obtain ⟨Z, hZ, -⟩ := hpfd 𝕜 μ hμ i l X
  have L := side2 μ ν hk hch hcv hgi X (decay_of_schwartzMap X) θ hθ false (((i : ℝ) - 1) / 2) (((l : ℝ) - 1) / 2) hP₁ hP₂ a
  have q₁ := ((hch 𝕜).2.2.2.2.2.2.2 Q₁ hQ₁).2.2.2.1 1
  have q₂ := ((hch 𝕜).2.2.2.2.2.2.2 Q₂ hQ₂).2.2.2.1 1
  have R := side2 μ ν hk hch hcv hgi Z (decay_of_schwartzMap Z) θ hθ true (((i : ℝ) + 1) / 2) (((l : ℝ) + 1) / 2) q₁ q₂ a⁻¹
  simp only [Bool.false_eq_true, if_false] at L
  simp only [if_true] at R
  refine L.trans (Eq.trans ?_ (R.symm.trans ?_))
  · simp only [htwo 𝕜 μ hμ i l θ P₁ Q₁ P₂ Q₂ hθ hP₁ hQ₁ hP₂ hQ₂ hE₁ hE₂ X]
    rw [← (hk _).2, ← (GeneralLinearForms.Proofs₂.DescentLeftSide.IU_comp_inv hhu μ hμ.1 _).1, (hk _).2]
    congr 1; funext u; congr 1; funext m₁; congr 1; funext m₂
    have a1 : u⁻¹ / dt m₁ = 1 / (u * dt m₁) := by simp [div_eq_mul_inv, mul_comm]
    have a2 : a / u⁻¹ / dt m₂ = 1 / (a⁻¹ / u * dt m₂) := by simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [hZ, a1, a2]
  · congr 1; funext m₁; congr 1; funext m₂
    rw [hZ, unitsConv_comp_inv μ hhu hμ.1, mul_inv, inv_inv, ← div_eq_mul_inv]

end GeneralLinearForms.Proofs₂.TwoBlockFunctionalEquation
