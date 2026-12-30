import Mathlib

namespace PadicSections
namespace G

variable {F L : Type} [Field F] [Fintype F] [Field L]

theorem sum_eq_zero_of_map_add_eq_mul (ψ : F → L) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (c : F) (hc : ψ c ≠ 1) :
    ∑ x, ψ x = 0 := by
  have h : ∑ x, ψ (x + c) = ∑ x, ψ x := Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
  simp_rw [hadd, ← Finset.sum_mul] at h
  have : (∑ x, ψ x) * (ψ c - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hc)

theorem sum_eq_zero_of_map_mul_of_ne_one (χ : F → L) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (c : F) (hc0 : c ≠ 0)
    (hc : χ c ≠ 1) : ∑ x, χ x = 0 := by
  have h : ∑ x, χ (c * x) = ∑ x, χ x :=
    Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  simp_rw [hmul, ← Finset.mul_sum] at h
  have : (∑ x, χ x) * (χ c - 1) = 0 := by rw [mul_sub, mul_comm, h, mul_one, sub_self]
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hc)

theorem quadratic_sum_mul_neg_eq_card (ψ : F → L) (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (c : F) (hc : ψ c ≠ 1) (h2 : (2 : F) ≠ 0) :
    (∑ s, ψ (s ^ 2)) * (∑ u, ψ (-u ^ 2)) = Fintype.card F := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e : (∑ x ∈ (Finset.univ : Finset F) ×ˢ Finset.univ, ψ (x.1 ^ 2) * ψ (-x.2 ^ 2)) =
      ∑ x : F × F, ψ ((x.1 - x.2) * (x.1 + x.2)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← hadd]; congr 1; ring
  rw [e]
  let E : F × F ≃ F × F :=
    { toFun := fun x => (x.1 - x.2, x.1 + x.2)
      invFun := fun y => ((y.1 + y.2) / 2, (y.2 - y.1) / 2)
      left_inv := fun x => by ext <;> field_simp <;> ring
      right_inv := fun y => by ext <;> field_simp <;> ring }
  rw [Fintype.sum_equiv E (fun x => ψ ((x.1 - x.2) * (x.1 + x.2))) (fun y => ψ (y.1 * y.2))
    (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : F)]
  · simp [h0]
  · intro a _ ha
    have : ∑ b, ψ (a * b) = ∑ b, ψ b :=
      Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
    rw [this]; exact sum_eq_zero_of_map_add_eq_mul ψ hadd c hc
  · simp

theorem sum_addChar_sq_add_mul_eq (ψ : F → L) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (h2 : (2 : F) ≠ 0)
    (t : F) : ∑ s, ψ (s ^ 2 + t * s) = ψ (-(t ^ 2 / 4)) * ∑ s, ψ (s ^ 2) := by
  have h : ∑ s, ψ ((s + t / 2) ^ 2) = ∑ s, ψ (s ^ 2) :=
    Fintype.sum_equiv (Equiv.addRight (t / 2)) _ _ (fun _ => rfl)
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [← hadd]; congr 1; field_simp; ring

theorem sum_addChar_sq_add_mul_ne_zero (ψ : F → L) (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (c : F) (hc : ψ c ≠ 1) (h2 : (2 : F) ≠ 0) (hq : (Fintype.card F : L) ≠ 0) (t : F) :
    ∑ s, ψ (s ^ 2 + t * s) ≠ 0 := by
  rw [sum_addChar_sq_add_mul_eq ψ hadd h2 t]
  have hne : ∀ a, ψ a ≠ 0 := fun a h => by
    have := hadd a (-a); rw [add_neg_cancel, h0, h, zero_mul] at this; exact one_ne_zero this
  refine mul_ne_zero (hne _) ?_
  intro h
  have := quadratic_sum_mul_neg_eq_card ψ h0 hadd c hc h2
  rw [h, zero_mul] at this
  exact hq this.symm

end G
end PadicSections
