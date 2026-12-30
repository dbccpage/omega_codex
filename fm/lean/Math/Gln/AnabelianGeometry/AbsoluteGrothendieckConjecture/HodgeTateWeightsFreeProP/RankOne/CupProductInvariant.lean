import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

section

variable {Γ K : Type*} [Group Γ] [Field K]

structure cupProductPrimitiveData (ψ φ a κ : Γ → K) : Prop where
  hψ : ∀ g h, ψ (g * h) = ψ g * ψ h
  hψ0 : ∀ g, ψ g ≠ 0
  hφ : ∀ g h, φ (g * h) = φ g + ψ g * φ h
  ha : ∀ g h, a (g * h) = a g * ψ h + a h
  hκ : ∀ g h, κ (g * h) = κ g + κ h + a g * φ h

def cupProductInvariant (ψ φ a κ : Γ → K) (g : Γ) : K := κ g - a g * φ g / (ψ g - 1)

def cupProductInvariantSumValue (s t φx φy ax ay : K) : K :=
  -(ax * φy) - (ax * t + ay) * (-(φx + s * φy) / (s * t)) -
    (ax * φx / (s - 1) + ay * φy / (t - 1) +
      (-(ax * t + ay) / (s * t)) * (-(φx + s * φy) / (s * t)) / ((s * t)⁻¹ - 1))

namespace cupProductPrimitiveData

variable {ψ φ a κ : Γ → K} (T : cupProductPrimitiveData ψ φ a κ)
include T

theorem psi_one : ψ 1 = 1 := by
  have h := T.hψ 1 1
  rw [one_mul] at h
  have h0 := T.hψ0 1
  field_simp at h
  exact h.symm

theorem phi_one : φ 1 = 0 := by
  have h := T.hφ 1 1
  rw [one_mul, T.psi_one, one_mul] at h
  linear_combination -h

theorem a_one : a 1 = 0 := by
  have h := T.ha 1 1
  rw [one_mul, T.psi_one, mul_one] at h
  linear_combination -h

theorem kappa_one : κ 1 = 0 := by
  have h := T.hκ 1 1
  rw [one_mul, T.phi_one, mul_zero, add_zero] at h
  linear_combination -h

theorem psi_inv (g : Γ) : ψ g⁻¹ = (ψ g)⁻¹ := by
  have h := T.hψ g g⁻¹
  rw [mul_inv_cancel, T.psi_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem phi_inv (g : Γ) : φ g⁻¹ = -φ g / ψ g := by
  have h := T.hφ g g⁻¹
  rw [mul_inv_cancel, T.phi_one] at h
  have h0 := T.hψ0 g
  field_simp
  linear_combination -h

theorem a_inv (g : Γ) : a g⁻¹ = -a g / ψ g := by
  have h := T.ha g g⁻¹
  rw [mul_inv_cancel, T.a_one, T.psi_inv] at h
  have h0 := T.hψ0 g
  field_simp at h ⊢
  linear_combination -h

theorem kappa_inv (g : Γ) : κ g⁻¹ = -κ g + a g * φ g / ψ g := by
  have h := T.hκ g g⁻¹
  rw [mul_inv_cancel, T.kappa_one, T.phi_inv] at h
  have h0 := T.hψ0 g
  field_simp at h ⊢
  linear_combination -h

theorem tau_conj (g h : Γ) (hg : ψ g ≠ 1) :
    cupProductInvariant ψ φ a κ (h * g * h⁻¹) = cupProductInvariant ψ φ a κ g := by
  unfold cupProductInvariant
  have e1 : ψ (h * g * h⁻¹) = ψ g := by
    rw [T.hψ, T.hψ, T.psi_inv]
    have := T.hψ0 h
    field_simp
  have e2 : φ (h * g * h⁻¹) = φ h + ψ h * φ g + ψ h * ψ g * (-φ h / ψ h) := by
    rw [T.hφ, T.hφ, T.hψ, T.phi_inv]
  have e3 : a (h * g * h⁻¹) = (a h * ψ g + a g) * (ψ h)⁻¹ + (-a h / ψ h) := by
    rw [T.ha, T.ha, T.psi_inv, T.a_inv]
  have e4 : κ (h * g * h⁻¹) = κ h + κ g + a h * φ g + (-κ h + a h * φ h / ψ h) +
      (a h * ψ g + a g) * (-φ h / ψ h) := by
    rw [T.hκ, T.hκ, T.ha, T.kappa_inv, T.phi_inv]
  rw [e1, e2, e3, e4]
  have h0 := T.hψ0 h
  have h1 : ψ g - 1 ≠ 0 := sub_ne_zero.mpr hg
  field_simp
  ring

theorem tau_sum (x y : Γ) :
    cupProductInvariant ψ φ a κ x + cupProductInvariant ψ φ a κ y + cupProductInvariant ψ φ a κ (x * y)⁻¹ =
      cupProductInvariantSumValue (ψ x) (ψ y) (φ x) (φ y) (a x) (a y) := by
  have hk : κ x + κ y + κ (x * y)⁻¹ = -(a x * φ y) - a (x * y) * φ (x * y)⁻¹ := by
    have h := T.hκ (x * y) (x * y)⁻¹
    rw [mul_inv_cancel, T.kappa_one, T.hκ x y] at h
    linear_combination -h
  have e1 : ψ (x * y)⁻¹ = (ψ x * ψ y)⁻¹ := by rw [T.psi_inv, T.hψ]
  have e2 : φ (x * y)⁻¹ = -(φ x + ψ x * φ y) / (ψ x * ψ y) := by rw [T.phi_inv, T.hφ, T.hψ]
  have e3 : a (x * y)⁻¹ = -(a x * ψ y + a y) / (ψ x * ψ y) := by rw [T.a_inv, T.ha, T.hψ]
  have e4 : a (x * y) = a x * ψ y + a y := T.ha x y
  unfold cupProductInvariant cupProductInvariantSumValue
  rw [e1, e2, e3]
  rw [e2, e4] at hk
  linear_combination hk

end cupProductPrimitiveData

theorem cupProductInvariantSumValue_lin (s t φx φy ax ay α α' b b' : K) (hs : s ≠ 1) (ht : t ≠ 1) (hst : s * t ≠ 1)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    cupProductInvariantSumValue s t (α * φx + b * (s - 1)) (α * φy + b * (t - 1)) (α' * ax + b' * (1 - s))
      (α' * ay + b' * (1 - t)) = α * α' * cupProductInvariantSumValue s t φx φy ax ay := by
  unfold cupProductInvariantSumValue
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h2 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have h3 : (s * t)⁻¹ - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply hst
    rw [inv_eq_one] at h
    exact h
  field_simp
  ring

theorem cupProductInvariantSumValue_val (s t : K) (hs : s ≠ 1) (ht : t ≠ 1) (hst : s * t ≠ 1)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    cupProductInvariantSumValue s t 1 0 1 0 = (1 - t) / ((s - 1) * (s * t - 1)) := by
  unfold cupProductInvariantSumValue
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h3 : s * t - 1 ≠ 0 := sub_ne_zero.mpr hst
  have h5 : 1 - s * t ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
  have key : (s * t)⁻¹ - 1 = -(s * t - 1) / (s * t) := by
    field_simp
    ring
  have h6 : -1 + t * s ≠ 0 := by
    intro h; apply h3; linear_combination h
  have h7 : t * s - 1 ≠ 0 := by
    intro h; apply h3; linear_combination h
  rw [key, eq_div_iff (mul_ne_zero h1 h3)]
  field_simp
  ring

theorem cupProductInvariantSumValue_val_ne (s t : K) (hs : s ≠ 1) (ht : t ≠ 1) (hst : s * t ≠ 1)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) : cupProductInvariantSumValue s t 1 0 1 0 ≠ 0 := by
  rw [cupProductInvariantSumValue_val s t hs ht hst hs0 ht0]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h2 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h3 : s * t - 1 ≠ 0 := sub_ne_zero.mpr hst
  exact div_ne_zero h2 (mul_ne_zero h1 h3)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
