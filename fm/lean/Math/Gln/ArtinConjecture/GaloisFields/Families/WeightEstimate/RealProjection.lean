import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.SmallBallStatement
import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.TorusIdentity
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem reduce_proj (α β w : ℂ) (hab : 1 ≤ ‖α‖ ∨ 1 ≤ ‖β‖) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ (β = 0 → κ = 1) ∧ ∃ r : ℝ, ∀ (Y : ℂ) (δ : ℝ),
      ‖α * Y + β * conj Y - w‖ ≤ δ → |(κ * Y).re - r| ≤ δ := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : 1 ≤ ‖α‖ := hab.resolve_right (by simp)
    have hα0 : 0 < ‖α‖ := by linarith
    refine ⟨1, by simp, fun _ => rfl, (conj (α / ‖α‖) * w).re / ‖α‖, fun Y δ h => ?_⟩
    set u : ℂ := α / ‖α‖ with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0, div_self hα0.ne']
    have hcu : conj u * α = (‖α‖ : ℂ) := by
      rw [hu, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (conj α) α, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      have : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
      field_simp
      push_cast; ring
    have key : (conj u * (α * Y + 0 * conj Y - w)).re = ‖α‖ * Y.re - (conj u * w).re := by
      rw [zero_mul, add_zero, mul_sub, ← mul_assoc, hcu, Complex.sub_re, Complex.re_ofReal_mul]
    have hb : |(conj u * (α * Y + 0 * conj Y - w)).re| ≤ δ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, hu1, one_mul]; exact h
    rw [key] at hb
    rw [one_mul]
    have e : ‖α‖ * Y.re - (conj u * w).re = ‖α‖ * (Y.re - (conj u * w).re / ‖α‖) := by field_simp
    rw [e, abs_mul, abs_of_pos hα0] at hb
    nlinarith [abs_nonneg (Y.re - (conj u * w).re / ‖α‖)]
  · set a := Complex.arg α
    set b := Complex.arg β
    set u : ℂ := Complex.exp (((a + b) / 2 : ℝ) * Complex.I) with hu
    set κ : ℂ := Complex.exp (((a - b) / 2 : ℝ) * Complex.I) with hκ
    have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hκ1 : ‖κ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hcuα : conj u * α = ‖α‖ * κ := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I α]
      rw [hu, hκ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have huβ : u * conj β = ‖β‖ * κ := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I β]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, hu, hκ]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hs : 0 < ‖α‖ + ‖β‖ := by rcases hab with h | h <;> positivity
    refine ⟨κ, hκ1, fun h => absurd h hβ, (conj u * w).re / (‖α‖ + ‖β‖), fun Y δ h => ?_⟩
    have key : (conj u * (α * Y + β * conj Y - w)).re = (‖α‖ + ‖β‖) * (κ * Y).re - (conj u * w).re := by
      have e1 : (conj u * (β * conj Y)).re = (‖β‖ * κ * Y).re := by
        rw [← huβ, ← Complex.conj_re]
        simp only [map_mul, Complex.conj_conj]
        ring_nf
      have e2 : conj u * (α * Y + β * conj Y - w) = conj u * α * Y + conj u * (β * conj Y) - conj u * w := by ring
      rw [e2, Complex.sub_re, Complex.add_re, e1, hcuα]
      rw [show (‖α‖ : ℂ) * κ * Y = ((‖α‖ : ℝ) : ℂ) * (κ * Y) by ring,
        show (‖β‖ : ℂ) * κ * Y = ((‖β‖ : ℝ) : ℂ) * (κ * Y) by ring, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    have hb : |(conj u * (α * Y + β * conj Y - w)).re| ≤ δ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, hu1, one_mul]; exact h
    rw [key] at hb
    have e : (‖α‖ + ‖β‖) * (κ * Y).re - (conj u * w).re =
        (‖α‖ + ‖β‖) * ((κ * Y).re - (conj u * w).re / (‖α‖ + ‖β‖)) := by field_simp
    rw [e, abs_mul, abs_of_pos hs] at hb
    have h1 : 1 ≤ ‖α‖ + ‖β‖ := by rcases hab with h | h <;> linarith [norm_nonneg α, norm_nonneg β]
    nlinarith [abs_nonneg ((κ * Y).re - (conj u * w).re / (‖α‖ + ‖β‖))]

end ArtinGaloisProofs.TraceWeightEstimate
