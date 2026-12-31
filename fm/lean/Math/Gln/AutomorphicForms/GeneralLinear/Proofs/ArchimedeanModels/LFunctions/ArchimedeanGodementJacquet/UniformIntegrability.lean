import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.MellinTransformEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.MatrixTransform
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AnnihilatingKernels

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetWhittaker
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.LocalZetaEquation GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_modulus₄)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} {H : Type} [Group H]

theorem integrable_large_det_pow_uniform (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (hLG : LG j w) : ∃ r : ℕ, ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H) (q : ℕ), r ≤ q →
    IGc μ (fun x => Ψ x.val * w (g * j x) * ((md (dt x).val ^ (((n + q : ℕ) : ℝ)) : ℝ) : ℂ)) ∧
    IGc μ (fun x => Ψ x.val * w (g * j x⁻¹) * ((md (dt x).val ^ (((n + q : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  obtain ⟨r, hr⟩ := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.main 𝕜 n H j w hLG
  refine ⟨r, fun Ψ g q hq => ?_⟩
  obtain ⟨B, hB⟩ := hr g
  obtain ⟨r', hLG'⟩ := hLG
  have cW1 : Continuous fun x => w (g * j x) := (hLG' g).1
  have cW2 : Continuous fun x : GL (Fin n) 𝕜 => w (g * j x⁻¹) := cW1.comp continuous_inv
  set N := n + n * dd 𝕜 + 1 with hN
  set c : ℝ := 4 * n ! * (n ! : ℝ) ^ dd 𝕜 with hc
  have hf : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  have hc1 : 1 ≤ c := by
    have := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hf (n := dd 𝕜))
    rw [hc]; linarith
  have b1 : ∀ x : GL (Fin n) 𝕜, ‖w (g * j x)‖ ≤ |B| * 1 ^ q *
      (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q := fun x =>
    (hB x).trans (lift (a := 1) (by have := (m_pos x).le; positivity) (by rw [one_mul, pow_one]; rfl) le_rfl (P_one _)
      (inv_nonneg.2 (m_pos x).le) (by omega) hq)
  have b2 : ∀ x : GL (Fin n) 𝕜, ‖w (g * j x⁻¹)‖ ≤ |B| * c ^ q *
      (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q := fun x =>
    (hB x⁻¹).trans (lift (by have := (m_pos x⁻¹).le; positivity) (X2 x) hc1 (P_one _)
      (inv_nonneg.2 (m_pos x).le) (by omega) hq)
  have k1 : ∀ x : GL (Fin n) 𝕜, ‖((md (dt x).val ^ (((n + q : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤ 1 * md (dt x).val ^ (n + q) := fun x => by
    rw [Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m_pos x).le _), one_mul]
  exact ⟨core μ Ψ _ _ cW1 (cmr _) _ 1 N q b1 k1, core μ Ψ _ _ cW2 (cmr _) _ 1 N q b2 k1⟩

theorem hmm : Measurable fun X : Mx n 𝕜 => md (lD X).val := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  exact continuous_modulus₄.measurable.comp (Units.continuous_val.measurable.comp measurable_lD)

theorem integrable_mul_modulus_rpow_of_nat_exponents (μ : Measure 𝕜) (Q : GL (Fin n) 𝕜 → ℂ) (r : ℕ) (h : ∀ q : ℕ, r ≤ q → IGc μ (fun x => Q x * ((md (dt x).val ^ (((n + q : ℕ) : ℝ)) : ℝ) : ℂ)))
    (t : ℝ) (ht : ((n + r : ℕ) : ℝ) ≤ t) : Integrable (fun X => HaarDensityExtension Q X * (md (lD X).val ^ t : ℝ)) (muM μ n n) := by
  have t0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
  have h1 : n + r ≤ ⌊t⌋₊ := Nat.le_floor ht
  obtain ⟨q, hq⟩ : ∃ q, ⌊t⌋₊ = n + q := ⟨⌊t⌋₊ - n, by omega⟩
  have hrq : r ≤ q := by omega
  have a1 : ((n + q : ℕ) : ℝ) ≤ t := by rw [← hq]; exact Nat.floor_le t0
  have a2 : t ≤ ((n + (q + 1) : ℕ) : ℝ) := by
    have := (Nat.lt_floor_add_one t).le
    rw [hq] at this; push_cast at this ⊢; linarith
  exact interp _ (HaarDensityExtension Q) (fun X => md (lD X).val) hmm (fun X => md_pos (lD X).ne_zero) _ t _ a1 a2
    (integrable_UU_of_IGc μ Q (fun u => ((md u.val ^ (((n + q : ℕ) : ℝ)) : ℝ) : ℂ)) (h q hrq))
    (integrable_UU_of_IGc μ Q (fun u => ((md u.val ^ (((n + (q + 1) : ℕ) : ℝ)) : ℝ) : ℂ)) (h (q + 1) (by omega)))

theorem unif (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (hLG : LG j w) : ∃ σ₁ : ℝ, ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H) (ρ t : ℝ), σ₁ ≤ ρ + t →
    Integrable (fun X => HaarDensityExtension (fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ ρ : ℝ)) X * (md (lD X).val ^ t : ℝ)) (muM μ n n) ∧
    Integrable (fun X => HaarDensityExtension (fun x => Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ ρ : ℝ)) X * (md (lD X).val ^ t : ℝ)) (muM μ n n) := by
  obtain ⟨r, hr⟩ := integrable_large_det_pow_uniform μ j w hLG
  refine ⟨((n + r : ℕ) : ℝ), fun Ψ g ρ t ht => ⟨?_, ?_⟩⟩
  · refine (integrable_mul_modulus_rpow_of_nat_exponents μ _ r (fun q hq => (hr Ψ g q hq).1) (ρ + t) ht).congr (Eventually.of_forall fun X => ?_)
    simp only
    rw [UU_mul_comp_dt (fun x => Ψ x.val * w (g * j x)) (fun u => ((md u.val ^ ρ : ℝ) : ℂ)), Real.rpow_add (md_pos (lD X).ne_zero)]
    push_cast; ring
  · refine (integrable_mul_modulus_rpow_of_nat_exponents μ _ r (fun q hq => (hr Ψ g q hq).2) (ρ + t) ht).congr (Eventually.of_forall fun X => ?_)
    simp only
    rw [UU_mul_comp_dt (fun x => Ψ x.val * w (g * j x⁻¹)) (fun u => ((md u.val ^ ρ : ℝ) : ℂ)), Real.rpow_add (md_pos (lD X).ne_zero)]
    push_cast; ring

end GeneralLinearForms.Proofs₂.GodementJacquetWhittaker
