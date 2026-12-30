import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightFiniteness

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

theorem pw (m a τ ρ : ℝ) (hm : 0 < m) (hτ : |τ| ≤ ρ) : m ^ (-(a + τ)) ≤ m ^ (-(a - ρ)) + m ^ (-(a + ρ)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hτ
  have p1 : 0 ≤ m ^ (-(a - ρ)) := Real.rpow_nonneg hm.le _
  have p2 : 0 ≤ m ^ (-(a + ρ)) := Real.rpow_nonneg hm.le _
  rcases le_total 1 m with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : -(a + τ) ≤ -(a - ρ))
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hm h (by linarith : -(a + ρ) ≤ -(a + τ))
    linarith

variable {𝕜 : Type} [RCLike 𝕜]

def Good (G : ℂ → 𝕜ˣ → ℂ) : Prop := (∀ z, Continuous (G z)) ∧ (∀ t, Differentiable ℂ fun z => G z t) ∧
  ∀ R σ : ℝ, ∃ C, ∀ z : ℂ, ‖z‖ ≤ R → ∀ t : 𝕜ˣ, ‖G z t‖ ≤ C * md t.val ^ σ

theorem Good.kernelCondition_of_family {G : ℂ → 𝕜ˣ → ℂ} (h : Good G) (z : ℂ) : IsRapidDecayAtZeroAndInfinity (G z) :=
  ⟨h.1 z, fun σ => by obtain ⟨C, hC⟩ := h.2.2 ‖z‖ σ; exact ⟨C, hC z le_rfl⟩⟩

theorem good_const (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k) : Good fun _ : ℂ => k :=
  ⟨fun _ => hk.1, fun _ => differentiable_const _, fun _ σ => by obtain ⟨C, hC⟩ := hk.2 σ; exact ⟨C, fun _ _ => hC⟩⟩

theorem modulus_units_val_pos (t : 𝕜ˣ) : 0 < md t.val := md_pos t.ne_zero

theorem modulus_units_div (t u : 𝕜ˣ) : md (t / u).val = md t.val * (md u.val)⁻¹ := by
  have : md t.val = md (t / u).val * md u.val := by rw [← modulus_mul_rclike, ← Units.val_mul, div_mul_cancel]
  rw [this, mul_assoc, mul_inv_cancel₀ (modulus_units_val_pos u).ne', mul_one]

variable (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules)
include hch

theorem character_ne_zero₄ (x : CharacterEntry) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch x t ≠ 0 := (((hch 𝕜).2.2.2.1 x).2.2 t 1).2.1
theorem chn (x : CharacterEntry) (t : 𝕜ˣ) : ‖ArchimedeanWhittaker.ch x t‖ = md t.val ^ x.2.re := (((hch 𝕜).2.2.2.1 x).2.2 t 1).2.2.2.2.1

theorem nH (A : 𝕜ˣ → ℂ) (x : CharacterEntry) (u : 𝕜ˣ) : ‖A u / ArchimedeanWhittaker.ch x u‖ = ‖A u‖ * md u.val ^ (-x.2.re) := by
  rw [norm_div, chn hch, Real.rpow_neg (modulus_units_val_pos u).le, div_eq_mul_inv]

theorem dH (A : 𝕜ˣ → ℂ) (x : CharacterEntry) (w : ℂ) (u : 𝕜ˣ) : Differentiable ℂ fun z : ℂ => A u / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) u := by
  refine Differentiable.div (differentiable_const _) ?_ fun z => character_ne_zero₄ hch _ _
  unfold ArchimedeanWhittaker.ch
  simp only
  exact (differentiable_const _).mul (by fun_prop)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ)
  (hν : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
  (hcv : ∀ k k' : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity k' → IUc μ k ∧ IsRapidDecayAtZeroAndInfinity (cvU μ k k'))
include hν hcv

theorem integrable_norm_mul_modulus_rpow (A : 𝕜ˣ → ℂ) (hA : IsRapidDecayAtZeroAndInfinity A) (e : ℝ) : Integrable (fun u : 𝕜ˣ => ‖A u‖ * md u.val ^ (-e)) ν := by
  have h1 : IsRapidDecayAtZeroAndInfinity fun u => A u / ArchimedeanWhittaker.ch (0, (e : ℂ)) u := ((hch 𝕜).2.2.2.2.2.2.2 A hA).2.1 _
  have h2 := ((hν _).1.1 (hcv _ _ h1 h1).1).norm
  refine h2.congr (Eventually.of_forall fun u => ?_)
  simp only [nH hch]
  simp

theorem bdI (A : 𝕜ˣ → ℂ) (x : CharacterEntry) (w : ℂ) (G : ℂ → 𝕜ˣ → ℂ) (R σ C : ℝ) (hC : ∀ z : ℂ, ‖z‖ ≤ R → ∀ t : 𝕜ˣ, ‖G z t‖ ≤ C * md t.val ^ σ)
    (z : ℂ) (hz : ‖z‖ ≤ R) (t u : 𝕜ˣ) :
    ‖A u / ArchimedeanWhittaker.ch (x.1, x.2 + z * w) u * G z (t / u)‖ ≤
      C * md t.val ^ σ * (‖A u‖ * md u.val ^ (-(x.2.re + σ - R * ‖w‖)) + ‖A u‖ * md u.val ^ (-(x.2.re + σ + R * ‖w‖))) := by
  have hm := modulus_units_val_pos u
  have hτ : |(z * w).re| ≤ R * ‖w‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have h1 := hC z hz (t / u)
  have h0 : 0 ≤ C * md (t / u).val ^ σ := (norm_nonneg _).trans h1
  have e1 : md (t / u).val ^ σ = md t.val ^ σ * md u.val ^ (-σ) := by
    rw [modulus_units_div, Real.mul_rpow (modulus_units_val_pos t).le (inv_nonneg.2 hm.le), Real.inv_rpow hm.le, Real.rpow_neg hm.le]
  have hC0 : 0 ≤ C * md t.val ^ σ := by
    rw [e1, ← mul_assoc] at h0
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hm _)
  have h2 := pw (md u.val) (x.2.re + σ) (z * w).re _ hm hτ
  rw [norm_mul, nH hch]
  calc _ ≤ ‖A u‖ * md u.val ^ (-(x.2.re + (z * w).re)) * (C * md (t / u).val ^ σ) := by
        refine mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hm.le _)) |>.trans (le_of_eq ?_)
        simp
    _ = C * md t.val ^ σ * (‖A u‖ * md u.val ^ (-(x.2.re + σ + (z * w).re))) := by
        rw [e1, show -(x.2.re + σ + (z * w).re) = -(x.2.re + (z * w).re) + -σ by ring, Real.rpow_add hm]; ring
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hC0

end GeneralLinearForms.Proofs₂.KernelIntegralHolomorphy
