import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.MatrixIntegrals

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.LocalZetaEquation

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem modulus_inv_val (t : 𝕜ˣ) : md (t⁻¹ : 𝕜ˣ).val = (md t.val)⁻¹ := by
  unfold md; rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow]

theorem ch0_inv (s : ℂ) (t : 𝕜ˣ) : ch (0, s) t⁻¹ = (ch (0, s) t)⁻¹ := by
  rw [ch0, ch0, modulus_inv_val, Real.log_inv, ← Complex.exp_neg]; push_cast; ring_nf

theorem exists_matrixFourier_eq (hfm : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion) (μ : Measure 𝕜) (hSD : IsSelfDualMeasure μ) (β : 𝓢(Mx n 𝕜, ℂ)) : ∃ Ψ : 𝓢(Mx n 𝕜, ℂ), MatrixFourierTransform₂ μ Ψ = β := by
  obtain ⟨P1, a1, b1⟩ := hfm 𝕜 μ hSD n β
  obtain ⟨P2, a2, b2⟩ := hfm 𝕜 μ hSD n P1
  obtain ⟨P3, a3, b3⟩ := hfm 𝕜 μ hSD n P2
  exact ⟨P3, funext fun x => by rw [b3, a2, b1, neg_neg]⟩

theorem functionalEquation_kernel_pointwise (hM : ArchimedeanWhittakerIntegrals.WeakEquationOfEntire) (hgi : ArchimedeanWhittakerIntegrals.St_gi) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (C : ℝ)
    (hC : ∀ x, ‖w x‖ ≤ C) (kL kR : 𝕜ˣ → ℂ) (hkL : IsRapidDecayAtZeroAndInfinity kL) (hkR : IsRapidDecayAtZeroAndInfinity kR) (iL : ∀ u t : 𝕜ˣ, ‖u.val‖ = 1 → kL (u * t) = kL t)
    (iR : ∀ u t : 𝕜ˣ, ‖u.val‖ = 1 → kR (u * t) = kR t) (E : ℂ → ℂ) (hE : IsEntireGaussianDecay E) (σ : ℝ) (Ψ Ψ' : 𝓢(Mx n 𝕜, ℂ)) (hΨ : ∀ y, Ψ' y = MatrixFourierTransform₂ μ Ψ y)
    (x₀ : GL (Fin n) 𝕜)
    (hL : ∀ s : ℂ, σ < s.re → GodementJacquetIntegralLeft μ (MonoidHom.id _) w Ψ (0, s) x₀ * UnitsMellinTransform μ kL (0, s) = E s)
    (hR : ∀ s : ℂ, s.re < -σ → GodementJacquetIntegralRight μ (MonoidHom.id _) w (MatrixFourierTransform₂ μ Ψ) (0, s) x₀ * UnitsMellinTransform μ kR (0, s) = E s) (a : 𝕜ˣ) :
    GeneralLinearIntegral μ (fun x => Ψ x.val * w (x₀ * MonoidHom.id _ x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
      GeneralLinearIntegral μ fun y => MatrixFourierTransform₂ μ Ψ y.val * w (x₀ * MonoidHom.id _ y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  have := haar (n := n) μ
  set PL : GL (Fin n) 𝕜 → ℂ := fun x => Ψ x.val * w (x₀ * x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) with hPL
  set PR : GL (Fin n) 𝕜 → ℂ := fun x => Ψ' x.val * w (x₀ * x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) with hPR
  obtain ⟨σL, hσL⟩ := (int_L hgi μ hμ w hw C hC Ψ x₀ (((n : ℝ) - 1) / 2)).1
  obtain ⟨σR, hσR⟩ := (int_L hgi μ hμ w hw C hC Ψ' x₀ (((n : ℝ) + 1) / 2)).2
  set σ₀ := max σ (max σL σR) with hσ₀
  have l1 : σ ≤ σ₀ := le_max_left _ _
  have l2 : σL ≤ σ₀ := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : σR ≤ σ₀ := (le_max_right _ _).trans (le_max_right _ _)
  have key := hM 𝕜 μ hμ (Mx n 𝕜) (Mx n 𝕜) (muM μ n n) (muM μ n n) lD (fun Y => (lD Y)⁻¹) (HaarDensityExtension PL) (HaarDensityExtension PR) kL kR σ₀ 0 E measurable_lD measurable_lD.inv hkL hkR
    (fun u t hu => ⟨by rw [iL u t hu, ch0]; simp, by rw [iR u t hu, ch0]; simp⟩)
    (fun t ht => hσL t (by linarith))
    (fun t ht => by
      refine (hσR (-t) (by linarith)).congr (Eventually.of_forall fun X => ?_)
      simp only
      rw [modulus_inv_val, Real.inv_rpow (md_pos (lD X).ne_zero).le, Real.rpow_neg (md_pos (lD X).ne_zero).le])
    hE
    (fun s hs => by
      rw [← hL s (by linarith), ← IG_eq_integral_UU]
      congr 1
      unfold GodementJacquetIntegralLeft
      congr 1; funext y; simp only [hPL, MonoidHom.id_apply]; ring)
    (fun s hs => by
      rw [← hR s (by linarith), ← IG_eq_integral_UU μ PR (fun t => ch (0, s) t⁻¹)]
      congr 1
      unfold GodementJacquetIntegralRight
      congr 1; funext y; simp only [hPR, MonoidHom.id_apply]; have e : Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val := hΨ _
      rw [ch0_inv, e]; ring)
    a
  rw [← IG_eq_integral_UU μ PL (fun t => kL (a * t)), ← IG_eq_integral_UU μ PR (fun t => kR (a * t⁻¹))] at key
  convert key using 2
  · funext x; simp only [hPL, MonoidHom.id_apply]; ring
  · funext x; simp only [hPR, MonoidHom.id_apply]; have e : Ψ' x.val = MatrixFourierTransform₂ μ Ψ x.val := hΨ _
    rw [e, div_eq_mul_inv]; ring

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
