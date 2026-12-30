import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Different
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.GenericRadius

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ} (C : Coordinates W d)

theorem InDifferent.pow_mul_taylorCoeff_mem [Algebra.EssFiniteType Qbar W] {Δ b : W}
    (hΔ : InDifferent C.x Δ) {k : ℕ} (hb : Δ ^ k * b ∈ regular C.x) (α : Fin d →₀ ℕ) :
    Δ ^ (k + 2 * α.degree) * taylorCoeff C α b ∈ regular C.x := by
  induction α using multiIndex_induction with
  | zero => simpa [taylorCoeff_zero] using hb
  | succ α i ih =>
    rw [map_add, Finsupp.degree_single, mul_add, ← add_assoc, taylorCoeff_succ, mul_left_comm]
    generalize k + 2 * α.degree = m at *
    generalize taylorCoeff C α b = f at *
    refine MulMemClass.mul_mem (by simpa using (regular C.x).algebraMap_mem ((α i + 1 : ℕ) : Qbar)⁻¹) ?_
    have h := hΔ.mem_regular C
    convert sub_mem (MulMemClass.mul_mem h (hΔ.mul_deriv_mem C ih i))
      (nsmul_mem (MulMemClass.mul_mem ih (hΔ.mul_deriv_mem C h i)) m) using 1
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    cases m <;> simp <;> ring

theorem hasRadius_point [Algebra.EssFiniteType Qbar W] (hv : IsAbove v ℓ) {r : ℝ} (hr : 0 < r)
    (h : ∀ w, IsGauss v C.x w → ∀ b, HasRadius C w r b) {Δ b : W} (hΔ : InDifferent C.x Δ)
    (hΔ₁ : GaussLE v C.x 1 Δ) {z : Point W} (hz : InPolydisc v C.x 1 z) (hzΔ : z Δ ≠ 0) {k : ℕ}
    (hb : Δ ^ k * b ∈ regular C.x) : HasRadius C (v ∘ z) (r * v (z Δ) ^ 2) b := by
  obtain ⟨c, hc⟩ := exists_gaussLE C hv b
  refine ⟨c / v (z Δ) ^ k, fun α => ?_⟩
  have hm := hΔ.pow_mul_taylorCoeff_mem C hb α
  have hle := (gaussLE_iff C hv hm (c := c / r ^ α.degree)).1 (fun w hw => by
    rw [map_mul, map_pow]
    refine (mul_le_of_le_one_left (w.nonneg _) (pow_le_one₀ (w.nonneg _) (hΔ₁ w hw))).trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact (HasRadius.le C hw.isNonarchimedean hr (h w hw _) (h w hw _) α).trans (hc w hw)) z hz
  have hring := z.div_mem (g := Δ ^ (k + 2 * α.degree)) (z.mem_of_isIntegral
    (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (hz i).1)) hm) (by simp [hzΔ])
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (z.ne_zero_of_value_ne_zero hzΔ))] at hring
  rw [z.value_mul (pow_mem (z.mem_of_value_ne_zero hzΔ) _) hring, z.value_pow, map_mul, map_pow,
    le_div_iff₀ (by positivity)] at hle
  rw [le_div_iff₀ (pow_pos (v.pos hzΔ) _), Function.comp_apply]
  exact le_trans (le_of_eq (by ring)) hle

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
