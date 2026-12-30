import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.SmoothCutoffTransforms
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.CoefficientsToAverages
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

section plain
variable {B : Places} (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity)
include hM hB

theorem cpow_exp (p : B.P) (u : ℂ) :
    (nm p : ℂ) ^ (-u) = exp (-(u * (Real.log (nm p) : ℂ))) := by
  have := two_le_placeNorm₂ hM hB p
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : nm p ≠ 0)), ← Complex.natCast_log]
  ring_nf

theorem len_cpow (μ : B.P →₀ ℕ) (u : ℂ) :
    (len μ : ℂ) ^ (-u) = exp (-(u * (Real.log (len μ) : ℂ))) := by
  have h : (len μ : ℕ) ≠ 0 := fun h => by have := one_le_len hM hB μ; simp [h] at this; linarith
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h), ← Complex.natCast_log]
  ring_nf

theorem mono_sh' (a : B.P → ℂ) (u : ℂ) (μ : B.P →₀ ℕ) :
    mono (sh a u) μ = mono a μ * exp (-(u * (Real.log (len μ) : ℂ))) := by
  rw [(hM B hB).2.2.2.2.1, len_cpow hM hB]

theorem continuous_sh (a : B.P → ℂ) {U : Type} [TopologicalSpace U] {v : U → ℂ} (hv : Continuous v)
    (p : B.P) : Continuous fun t => sh a (v t) p := by
  simp only [sh, cpow_exp hM hB]
  fun_prop

end plain

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD Y C lo hi : ℝ} {η : ℝ → ℂ}

theorem rep_act (E : Env W c i e₂ N KD) (hη : TwiceDiffBoundedCut C lo hi η) (hhi : 0 ≤ hi) (hN : 1 ≤ N)
    (hY : Real.exp hi ≤ Y) {u : ℂ} {s : ℝ} (hu : u.re = s) :
    let Bd := C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi))
    Rep W c i e₂ 1 Y (Real.exp hi) Bd (ArtinGalois.A9.act W i η (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) u) ∧
    Rep W c i e₂ 1 Y (Real.exp hi) (KD * Bd) (ArtinGalois.A9.act W i η (ArtinGalois.A9.V0i W c i e₂) u) := by
  intro Bd
  set x : ℝ := W.ι i - s with hx
  set G : ℝ → ℂ := fun t => (2 * Real.pi : ℂ)⁻¹ * hat η (x + t * I) with hG
  set a : ℝ → B.P → ℂ := fun t => sh W.φ (u + (x + t * I)) with ha
  obtain ⟨hint, hbd⟩ := hη.line x
  have hGi : Integrable G := hint.const_mul _
  have hm : ∀ p, Measurable fun t => a t p := fun p =>
    (continuous_sh E.hM E.hB W.φ (by fun_prop) p).measurable
  have ht : ∀ t, IsShiftedTame W c i 1 (a t) := fun t =>
    isShiftedTame_one_shift E.hM E.hW (Or.inl rfl) (by simp [hx, hu])
  have key : ∀ μ : B.P →₀ ℕ,
      ∫ t, G t * mono (a t) μ = η (Real.log (len μ)) * mono (sh W.φ u) μ := by
    intro μ
    rw [show (fun t => G t * mono (a t) μ) = fun t : ℝ =>
        (2 * Real.pi : ℂ)⁻¹ * mono (sh W.φ u) μ *
          (hat η (x + t * I) * exp (-((x + t * I) * (Real.log (len μ) : ℂ)))) from funext fun t => by
      simp only [hG, ha, mono_sh' E.hM E.hB, add_mul, neg_add, Complex.exp_add]
      ring, integral_const_mul, hη.inv]
    field_simp
  have hL : ∀ μ : B.P →₀ ℕ, Real.exp hi < len μ → ∫ t, G t * mono (a t) μ = 0 := by
    intro μ hμ
    rw [key, hη.zero _ (Or.inr (by
      rw [← Real.log_exp hi]; exact Real.log_lt_log (Real.exp_pos _) hμ)), zero_mul]
  have hnorm : ∫ t, ‖G t‖ ≤ Bd := by
    simp only [hG, norm_mul, integral_const_mul]
    rw [show ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
      simp [abs_of_pos Real.pi_pos]]
    rw [inv_mul_le_iff₀ Real.two_pi_pos]
    exact hbd.trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have := rep_mono (rep_intV E hGi hm hN ht hL hY) le_rfl le_rfl hnorm
    convert this using 1
    simp only [ArtinGalois.A9.act, coefficientwiseIntegralV, key]
  · have := rep_mono (rep_inv E hGi hm hN ht hL hY (Real.one_le_exp hhi)) le_rfl le_rfl
      (mul_le_mul_of_nonneg_left hnorm (zero_le_one.trans E.one_le))
    convert this using 1
    funext z
    simp only [ArtinGalois.A9.act, key]
    refine sum_apply_len E _ (Real.exp hi) (fun μ hμ => ?_) z
    rw [← key μ]; exact hL μ hμ

end ArtinGaloisProofs.CutoffMomentBound
