import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.ParameterContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.KernelPart03

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MellinTransformFubini (kdI md_pos modulus_units_mul continuous_modulus_units continuous_modulus_units_rpow u_meas sf mm)
open GeneralLinearForms.Proofs₂.GodementJacquetKernelBound (bdK modulus_unit_inv₂)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [BorelSpace 𝕜ˣ]

theorem kdS {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (s : ℝ) : IsRapidDecayAtZeroAndInfinity fun b => k b * (md b.val ^ (-s) : ℝ) := by
  refine ⟨hk.1.mul (continuous_ofReal.comp (continuous_modulus_units_rpow (-s))), fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 (σ + s)
  refine ⟨C, fun t => ?_⟩
  have hp := md_pos t
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  calc ‖k t‖ * md t.val ^ (-s) ≤ C * md t.val ^ (σ + s) * md t.val ^ (-s) :=
        mul_le_mul_of_nonneg_right (hC t) (Real.rpow_nonneg hp.le _)
    _ = C * md t.val ^ σ := by rw [mul_assoc, ← Real.rpow_add hp]; congr 2; ring

theorem bdA (hc : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) {A : 𝕜ˣ → ℂ} (hA : ArchimedeanWhittakerIntegrals.IsRapidDecayAtInfinity A) : ∃ M : ℕ, ∀ s : ℝ, (M : ℝ) ≤ s →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖A t‖ ≤ C * md t.val ^ (-s) := by
  obtain ⟨M, h⟩ := bdK hc (K := fun t => A t⁻¹) (by simpa only [inv_inv] using hA)
  refine ⟨M, fun s hs => ?_⟩
  obtain ⟨C, h0, hC⟩ := h s hs
  refine ⟨C, h0, fun t => ?_⟩
  have := hC t⁻¹
  rwa [inv_inv, modulus_unit_inv₂, Real.inv_rpow (md_pos t).le, ← Real.rpow_neg (md_pos t).le] at this

variable {X : Type} [MeasurableSpace X] {α : Measure X} [SFinite α]
  {l : X → 𝕜ˣ} {u : X → ℂ} {k A : 𝕜ˣ → ℂ}

theorem integrable_uncurry_mul_kernel_prod (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] (hl : Measurable l) (hk : Continuous k) (hA : Continuous A) {s C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t, ‖A t‖ ≤ C * md t.val ^ (-s)) (hκ : Integrable (fun b => k b * (md b.val ^ (-s) : ℝ)) ν)
    (hi : Integrable (fun x => u x * (md (l x).val ^ s : ℝ)) α) :
    Integrable (Function.uncurry fun x a => u x * (A a * k (a * l x))) (α.prod ν) := by
  have := sf ν
  have := mm (𝕜 := 𝕜)
  have hm : AEStronglyMeasurable (Function.uncurry fun x a => u x * (A a * k (a * l x))) (α.prod ν) := by
    refine (u_meas hl hi).comp_fst.mul (Measurable.aestronglyMeasurable ?_)
    exact (hA.measurable.comp measurable_snd).mul (hk.measurable.comp (measurable_snd.mul (hl.comp measurable_fst)))
  have bd : ∀ x a, ‖u x * (A a * k (a * l x))‖ ≤ C * ‖u x * (md (l x).val ^ s : ℝ)‖ * ‖k (a * l x) * (md (a * l x).val ^ (-s) : ℝ)‖ := by
    intro x a
    have p1 := md_pos a
    have p2 := md_pos (l x)
    simp only [norm_mul, Complex.norm_real]
    rw [modulus_units_mul, Real.mul_rpow p1.le p2.le, Real.norm_of_nonneg (Real.rpow_nonneg p2.le _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg p1.le _) (Real.rpow_nonneg p2.le _))]
    have e : md (l x).val ^ s * md (l x).val ^ (-s) = 1 := by rw [← Real.rpow_add p2]; simp
    calc ‖u x‖ * (‖A a‖ * ‖k (a * l x)‖) ≤ ‖u x‖ * (C * md a.val ^ (-s) * ‖k (a * l x)‖) := by gcongr; exact hC a
      _ = ‖u x‖ * (C * md a.val ^ (-s) * ‖k (a * l x)‖) * (md (l x).val ^ s * md (l x).val ^ (-s)) := by rw [e, mul_one]
      _ = _ := by ring
  have tr : ∀ x, Integrable (fun a => k (a * l x) * (md (a * l x).val ^ (-s) : ℝ)) ν := fun x => hκ.comp_mul_right (l x)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · refine Integrable.mono' ((tr x).norm.const_mul _) ?_ (Eventually.of_forall fun a => bd x a)
    have h1 : Measurable fun a => A a * k (a * l x) := hA.measurable.mul (hk.measurable.comp (measurable_id.mul_const (l x)))
    exact h1.aestronglyMeasurable.const_mul (u x)
  · refine Integrable.mono' ((hi.norm.const_mul C).mul_const (∫ b, ‖k b * (md b.val ^ (-s) : ℝ)‖ ∂ν)) hm.norm.integral_prod_right'
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun a => norm_nonneg _)]
    have e := integral_mul_right_eq_self (μ := ν) (fun b => ‖k b * (md b.val ^ (-s) : ℝ)‖) (l x)
    rw [← e, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun a => norm_nonneg _) ((tr x).norm.const_mul _) (Eventually.of_forall fun a => bd x a)

theorem main : ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → MellinKernelFubini := by
  intro hhu hc 𝕜 _ _ _ μ hμ X _ α _ l u k A σ₀ hl hk hA hi
  obtain ⟨hB, ν, hν, hI⟩ := hhu 𝕜 μ hμ
  have := sf ν
  obtain ⟨M, hM⟩ := bdA hc hA
  obtain ⟨C, hC0, hC⟩ := hM (max M (σ₀ + 1)) (le_max_left _ _)
  have hP := integrable_uncurry_mul_kernel_prod ν hl hk.1 hA.1 hC0 hC (kdI μ ν hI _ (kdS hk _)) (hi _ (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
  have e1 : (fun x => u x * UnitsIntegral μ fun a => A a * k (a * l x)) = fun x => ∫ a, u x * (A a * k (a * l x)) ∂ν := by
    funext x; rw [(hI _).2, integral_const_mul]
  have e2 : (fun a => A a * ∫ x, u x * k (a * l x) ∂α) = fun a => ∫ x, u x * (A a * k (a * l x)) ∂α := by
    funext a; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact hP.integral_prod_left
  · rw [(hI _).1, e2]; exact hP.integral_prod_right
  · rw [(hI _).2, e1, e2]; exact integral_integral_swap hP

end GeneralLinearForms.Proofs₂.GodementJacquetKernelProduct
