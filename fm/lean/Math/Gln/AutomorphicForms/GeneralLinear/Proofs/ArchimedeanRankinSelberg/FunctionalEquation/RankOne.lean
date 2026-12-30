import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationRankOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.mpr t.ne_zero) _
theorem modulus_unit_inv (t : 𝕜ˣ) : md (t⁻¹).val = (md t.val)⁻¹ := by simp [md]
theorem detUnit_mul_rank_one {n : ℕ} (x y : GL (Fin n) 𝕜) : dt (x * y) = dt x * dt y := by simp [dt]
theorem dinv {n : ℕ} (x : GL (Fin n) 𝕜) : dt x⁻¹ = (dt x)⁻¹ := by simp [dt]

theorem groupIntegral_mul_const₃ [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  congr 1; funext x
  unfold ex0
  split_ifs <;> ring

theorem continuous_detUnit₃ {n : ℕ} : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) := by
  rw [Units.continuous_iff]
  constructor
  · exact Units.continuous_val.matrix_det
  · have : (fun x : GL (Fin n) 𝕜 => ((dt x)⁻¹ : 𝕜ˣ).val) = fun x => (x⁻¹).val.det := by
      funext x; rw [← dinv]; rfl
    show Continuous fun x : GL (Fin n) 𝕜 => ((dt x)⁻¹ : 𝕜ˣ).val
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_det

theorem rpow_le_pow_ceil_abs (m D σ : ℝ) (hm : 0 < m) (hD : 1 ≤ D) (h1 : m ≤ D) (h2 : m⁻¹ ≤ D) : m ^ σ ≤ D ^ ⌈|σ|⌉₊ := by
  have h3 : m ^ σ ≤ D ^ |σ| := by
    rcases le_or_gt 0 σ with h | h
    · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow hm.le h1 h
    · rw [abs_of_neg h, ← inv_inv m, Real.inv_rpow (inv_pos.mpr hm).le, ← Real.rpow_neg (inv_pos.mpr hm).le]
      exact Real.rpow_le_rpow (inv_pos.mpr hm).le h2 (by linarith)
  refine le_trans h3 ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hD (Nat.le_ceil _)

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.TateWeakFunctionalEquation → ArchimedeanWhittakerIntegrals.WeakEquationConvolution → RankOneCharacterWeakEquation := by
  intro hch hkd hcv htk hfc 𝕜 _ _ _ μ hμ x c
  obtain ⟨-, -, -, hc4, -, -, -, hc8⟩ := hch 𝕜
  have hmul : ∀ t u : 𝕜ˣ, ch x (t * u) = ch x t * ch x u := fun t u => ((hc4 x).2.2 t u).1
  have hne : ∀ t : 𝕜ˣ, ch x t ≠ 0 := fun t => ((hc4 x).2.2 t t).2.1
  have hinv : ∀ t : 𝕜ˣ, ch x t⁻¹ = (ch x t)⁻¹ := fun t => ((hc4 x).2.2 t t).2.2.1
  have hnorm : ∀ t : 𝕜ˣ, ‖ch x t‖ = md t.val ^ x.2.re := fun t => ((hc4 x).2.2 t t).2.2.2.2.1
  have hLG : LG (MonoidHom.id _) fun t : GL (Fin 1) 𝕜 => c * ch x (dt t) := by
    refine ⟨dd 𝕜 * ⌈|x.2.re|⌉₊, fun g => ⟨?_, ‖c‖ * md (dt g).val ^ x.2.re, fun y C hC hy => ?_⟩⟩
    · exact continuous_const.mul ((hc4 x).1.comp (continuous_detUnit₃.comp (continuous_const.mul continuous_id)))
    · simp only [MonoidHom.id_apply]
      rw [norm_mul, detUnit_mul_rank_one, hmul, norm_mul, hnorm, hnorm, pow_mul, mul_assoc]
      have e1 : (dt y).val = y.val 0 0 := by show y.val.det = _; simp
      have e2 : ((dt y)⁻¹).val = y.inv 0 0 := by rw [← dinv]; show (y⁻¹).val.det = _; simp
      have b1 : md (dt y).val ≤ C ^ dd 𝕜 := by
        unfold md; rw [e1]; exact pow_le_pow_left₀ (norm_nonneg _) (hy 0 0).1 _
      have b2 : (md (dt y).val)⁻¹ ≤ C ^ dd 𝕜 := by
        rw [← modulus_unit_inv]; unfold md; rw [e2]; exact pow_le_pow_left₀ (norm_nonneg _) (hy 0 0).2 _
      have := rpow_le_pow_ceil_abs _ _ x.2.re (modulus_unit_pos (dt y)) (one_le_pow₀ hC) b1 b2
      have hp : 0 ≤ md (dt g).val ^ x.2.re := Real.rpow_nonneg (modulus_unit_pos _).le _
      gcongr
  refine ⟨hLG, fun i k₀ hk₀ => ?_⟩
  have hκL : IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => leftFactorKernel (i + x.1) t / ch x t) := (hc8 _ (hkd 𝕜 (i + x.1)).1).2.1 x
  have hκR : IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => rightFactorKernel (i + x.1) t / ch x t) := (hc8 _ (hkd 𝕜 (i + x.1)).2.1).2.1 x
  have base : FEk μ (MonoidHom.id _) (fun t : 𝕜ˣ => leftFactorKernel (i + x.1) t / ch x t) (fun t : 𝕜ˣ => rightFactorKernel (i + x.1) t / ch x t) fun t : GL (Fin 1) 𝕜 => c * ch x (dt t) := by
    intro a Ψ g
    have T := htk 𝕜 μ hμ (i + x.1) a Ψ 1
    have fL : (fun y : GL (Fin 1) 𝕜 => Ψ y.val * (c * ch x (dt (g * (MonoidHom.id _) y))) * (leftFactorKernel (i + x.1) (a * dt y) / ch x (a * dt y)) * ((md (dt y).val ^ ((((1 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) =
        fun y => (Ψ y.val * 1 * leftFactorKernel (i + x.1) (a * dt y) * ((md (dt y).val ^ ((((1 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) * (c * ch x (dt g) / ch x a) := by
      funext y
      simp only [MonoidHom.id_apply, detUnit_mul_rank_one, hmul]
      have := hne a; have := hne (dt y)
      field_simp
    have fR : (fun y : GL (Fin 1) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * (c * ch x (dt (g * (MonoidHom.id _) y⁻¹))) * (rightFactorKernel (i + x.1) (a / dt y) / ch x (a / dt y)) * ((md (dt y).val ^ ((((1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)) =
        fun y => (MatrixFourierTransform₂ μ Ψ y.val * 1 * rightFactorKernel (i + x.1) (a / dt y) * ((md (dt y).val ^ ((((1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)) * (c * ch x (dt g) / ch x a) := by
      funext y
      simp only [MonoidHom.id_apply, detUnit_mul_rank_one, dinv, hmul, hinv, div_eq_mul_inv a]
      have := hne a; have := hne (dt y)
      field_simp
    rw [fL, fR, groupIntegral_mul_const₃, groupIntegral_mul_const₃, T]
  have F := hfc 𝕜 μ hμ 1 _ (MonoidHom.id _) _ k₀ _ _ hLG hk₀ hκL hκR base
  simp only [leftListKernel, rightListKernel]
  rw [(hcv 𝕜 μ hμ.1 _ k₀ hκL hk₀).2.2.1, (hcv 𝕜 μ hμ.1 _ k₀ hκR hk₀).2.2.1]
  exact F

end GeneralLinearForms.Proofs₂.FunctionalEquationRankOne
