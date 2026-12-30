import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Kernels.ProductMeasurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionMerge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure (modulus_mul₇ md_pos modulus_nonneg₅ continuous_modulus_rclike)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure]
  (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
  (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
  (hrf : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → ∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a / t))
  {r : ℕ}

include hν hcv hrf in
theorem side {X : Type} [MeasurableSpace X] (α : Measure X) [SFinite α] (U : X → ℂ) (l : Fin (r + 2) → X → 𝕜ˣ) (κ : Fin (r + 2) → 𝕜ˣ → ℂ) (s : ℝ)
    (hl : ∀ i, Measurable (l i)) (hκ : ∀ i, IsRapidDecayAtZeroAndInfinity (κ i)) (hint : Integrable (fun x => U x * ∏ i, (md (l i x).val ^ s : ℝ)) α) (a : Fin (r + 1) → 𝕜ˣ) :
    ∫ x, U x * ∏ i, mk μ κ i (a i * ml l i x) ∂α = ∫ u, ∫ x, U x * ∏ i, κ i (mA a u i * l i x) ∂α ∂ν := by
  have := MellinTransformFubini.sf ν
  set P : X → ℂ := fun x => U x * ∏ i : Fin r, κ i.succ.succ (a i.succ * l i.succ.succ x) with hPd
  have eL : ∀ x, U x * ∏ i, mk μ κ i (a i * ml l i x) = P x * ∫ u, κ 0 u * κ (Fin.succ 0) (a 0 * (l 0 x * l (Fin.succ 0) x) / u) ∂ν := fun x => by
    rw [Fin.prod_univ_succ]
    simp only [mk, ml, Fin.cons_zero, Fin.cons_succ]
    rw [cvU, (hν _).2, hPd]; ring
  have eR : ∀ u x, U x * ∏ i, κ i (mA a u i * l i x) = P x * (κ 0 (u * l 0 x) * κ (Fin.succ 0) (a 0 / u * l (Fin.succ 0) x)) := fun u x => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [mA, Fin.cons_zero, Fin.cons_succ]
    rw [hPd]; ring
  simp only [eL, eR]
  obtain ⟨C, hC0, hC⟩ := nb μ ν hν hcv (hκ 0) (hκ (Fin.succ 0)) s
  have hP : AEStronglyMeasurable P α := (aestronglyMeasurable_of_integrable_mul_modulus α U l s hl hint).mul
    (Finset.measurable_prod _ fun i _ => (hκ i.succ.succ).1.measurable.comp ((hl i.succ.succ).const_mul _)).aestronglyMeasurable
  refine two ν α P (l 0) (l (Fin.succ 0)) (hl _) (hl _) (κ 0) (κ (Fin.succ 0)) (hκ _).1.measurable (hκ _).1.measurable (a 0) hP
    (hI μ ν hν hcv hrf (hκ _) (hκ _)) (fun t => C * md t.val ^ s) hC ?_
  choose D hD0 hD using fun i => kb (hκ i) s
  refine Integrable.mono' (hint.norm.const_mul (C * md (a 0).val ^ s * ∏ i : Fin r, (D i.succ.succ * md (a i.succ).val ^ s)))
    (hP.norm.mul (((measurable_modulus_rpow ((hl 0).mul (hl (Fin.succ 0)) |>.const_mul (a 0)) s).const_mul C).aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
  have hw : ∀ i, 0 ≤ md (l i x).val ^ s := fun i => Real.rpow_nonneg (modulus_nonneg₅ _) _
  have hA : ∀ i, 0 ≤ md (a i).val ^ s := fun i => Real.rpow_nonneg (modulus_nonneg₅ _) _
  have h1 : ∏ i : Fin r, ‖κ i.succ.succ (a i.succ * l i.succ.succ x)‖ ≤ (∏ i : Fin r, (D i.succ.succ * md (a i.succ).val ^ s)) * ∏ i : Fin r, md (l i.succ.succ x).val ^ s := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hD _ _ _
  have h2 : md (a 0 * (l 0 x * l (Fin.succ 0) x)).val ^ s = md (a 0).val ^ s * (md (l 0 x).val ^ s * md (l (Fin.succ 0) x).val ^ s) := by
    rw [Units.val_mul, Units.val_mul, modulus_mul₇, modulus_mul₇, Real.mul_rpow (modulus_nonneg₅ _) (mul_nonneg (modulus_nonneg₅ _) (modulus_nonneg₅ _)), Real.mul_rpow (modulus_nonneg₅ _) (modulus_nonneg₅ _)]
  have h3 : ‖U x * ((∏ i, md (l i x).val ^ s : ℝ) : ℂ)‖ = ‖U x‖ * (md (l 0 x).val ^ s * (md (l (Fin.succ 0) x).val ^ s * ∏ i : Fin r, md (l i.succ.succ x).val ^ s)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hw i), Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h4 : ‖P x‖ = ‖U x‖ * ∏ i : Fin r, ‖κ i.succ.succ (a i.succ * l i.succ.succ x)‖ := by rw [hPd]; simp only [norm_mul, norm_prod]
  have h5 : 0 ≤ C * (md (a 0).val ^ s * (md (l 0 x).val ^ s * md (l (Fin.succ 0) x).val ^ s)) := mul_nonneg hC0 (mul_nonneg (hA _) (mul_nonneg (hw _) (hw _)))
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by rw [h2]; exact h5)), h2, h3, h4]
  calc _ ≤ ‖U x‖ * ((∏ i : Fin r, (D i.succ.succ * md (a i.succ).val ^ s)) * ∏ i : Fin r, md (l i.succ.succ x).val ^ s) *
        (C * (md (a 0).val ^ s * (md (l 0 x).val ^ s * md (l (Fin.succ 0) x).val ^ s))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h5
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.KernelConvolutionMerge
