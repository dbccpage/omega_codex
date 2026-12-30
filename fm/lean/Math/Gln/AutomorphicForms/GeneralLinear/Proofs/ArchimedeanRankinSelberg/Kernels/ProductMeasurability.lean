import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Kernels.TwoFactorFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.BorelIntegralFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionMerge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure (modulus_mul₇ md_pos modulus_nonneg₅ continuous_modulus_rclike)

variable {𝕜 : Type} [RCLike 𝕜]

theorem kernelDecay_mul {k k' : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (hk' : IsRapidDecayAtZeroAndInfinity k') : IsRapidDecayAtZeroAndInfinity fun t => k t * k' t := by
  refine ⟨hk.1.mul hk'.1, fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 σ
  obtain ⟨C', hC'⟩ := hk'.2 0
  refine ⟨C * C', fun t => ?_⟩
  have h2 := hC' t
  rw [Real.rpow_zero, mul_one] at h2
  rw [norm_mul]
  calc ‖k t‖ * ‖k' t‖ ≤ (C * md t.val ^ σ) * C' := mul_le_mul (hC t) h2 (norm_nonneg _) ((norm_nonneg _).trans (hC t))
    _ = _ := by ring

theorem kernelDecay_norm {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) : IsRapidDecayAtZeroAndInfinity fun t => ((‖k t‖ : ℝ) : ℂ) :=
  ⟨Complex.continuous_ofReal.comp hk.1.norm, fun σ => by
    obtain ⟨C, hC⟩ := hk.2 σ
    exact ⟨C, fun t => by rw [Complex.norm_real, norm_norm]; exact hC t⟩⟩

theorem kb {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a t : 𝕜ˣ, ‖k (a * t)‖ ≤ C * md a.val ^ s * md t.val ^ s := by
  obtain ⟨C, hC⟩ := hk.2 s
  refine ⟨|C|, abs_nonneg _, fun a t => (hC _).trans ?_⟩
  rw [Units.val_mul, modulus_mul₇, Real.mul_rpow (modulus_nonneg₅ _) (modulus_nonneg₅ _), mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (Real.rpow_nonneg (modulus_nonneg₅ _) _) (Real.rpow_nonneg (modulus_nonneg₅ _) _))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure]
  (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
  (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
  (hrf : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → ∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a / t))

include hν hcv hrf in
theorem hI {k0 k1 : 𝕜ˣ → ℂ} (h0 : IsRapidDecayAtZeroAndInfinity k0) (h1 : IsRapidDecayAtZeroAndInfinity k1) (t : 𝕜ˣ) : Integrable (fun u => k0 u * k1 (t / u)) ν :=
  (hν _).1.1 (hcv _ _ (kernelDecay_mul h0 (hrf k1 h1 t)) h0).1

include hν hcv in
theorem nb {k0 k1 : 𝕜ˣ → ℂ} (h0 : IsRapidDecayAtZeroAndInfinity k0) (h1 : IsRapidDecayAtZeroAndInfinity k1) (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : 𝕜ˣ, ∫ u, ‖k0 u * k1 (t / u)‖ ∂ν ≤ C * md t.val ^ s := by
  obtain ⟨C, hC⟩ := (hcv _ _ (kernelDecay_norm h0) (kernelDecay_norm h1)).2.2 s
  refine ⟨|C|, abs_nonneg _, fun t => ?_⟩
  have e : cvU μ (fun t => ((‖k0 t‖ : ℝ) : ℂ)) (fun t => ((‖k1 t‖ : ℝ) : ℂ)) t = ((∫ u, ‖k0 u * k1 (t / u)‖ ∂ν : ℝ) : ℂ) := by
    rw [cvU, (hν _).2, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [norm_mul]; push_cast; rfl
  have := hC t
  rw [e, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (modulus_nonneg₅ _) _))

variable {r : ℕ}

def mk (κ : Fin (r + 2) → 𝕜ˣ → ℂ) : Fin (r + 1) → 𝕜ˣ → ℂ := Fin.cons (α := fun _ => 𝕜ˣ → ℂ) (cvU μ (κ 0) (κ (Fin.succ 0))) (fun i => κ i.succ.succ)
def ml {X : Type} (l : Fin (r + 2) → X → 𝕜ˣ) : Fin (r + 1) → X → 𝕜ˣ := Fin.cons (α := fun _ => X → 𝕜ˣ) (fun x => l 0 x * l (Fin.succ 0) x) (fun i => l i.succ.succ)
def mA (a : Fin (r + 1) → 𝕜ˣ) (u : 𝕜ˣ) : Fin (r + 2) → 𝕜ˣ := Fin.cons (α := fun _ => 𝕜ˣ) u (Fin.cons (α := fun _ => 𝕜ˣ) (a 0 / u) (fun i => a i.succ))

theorem measurable_modulus_rpow {X : Type} [MeasurableSpace X] {m : X → 𝕜ˣ} (hm : Measurable m) (s : ℝ) : Measurable fun x => md (m x).val ^ s :=
  (continuous_modulus_rclike.measurable.comp (Units.continuous_val.measurable.comp hm)).pow_const s

theorem aestronglyMeasurable_of_integrable_mul_modulus {X : Type} [MeasurableSpace X] (α : Measure X) {n : ℕ} (U : X → ℂ) (l : Fin n → X → 𝕜ˣ) (s : ℝ) (hl : ∀ i, Measurable (l i))
    (hint : Integrable (fun x => U x * ∏ i, (md (l i x).val ^ s : ℝ)) α) : AEStronglyMeasurable U α := by
  have hWm : Measurable (fun x => ((∏ i, md (l i x).val ^ s : ℝ) : ℂ)) := Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => measurable_modulus_rpow (hl i) s)
  have : U = fun x => (U x * ((∏ i, md (l i x).val ^ s : ℝ) : ℂ)) * ((∏ i, md (l i x).val ^ s : ℝ) : ℂ)⁻¹ := funext fun x => by
    rw [mul_inv_cancel_right₀]
    exact Complex.ofReal_ne_zero.2 (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (md_pos (l i x).ne_zero) _).ne'
  rw [this]; exact hint.aestronglyMeasurable.mul hWm.inv.aestronglyMeasurable

end GeneralLinearForms.Proofs₂.KernelConvolutionMerge
