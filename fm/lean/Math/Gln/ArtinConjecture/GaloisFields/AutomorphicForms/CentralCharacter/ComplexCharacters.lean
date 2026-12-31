import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.InfinitesimalCharacterTrace
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterComplexPlace

theorem ode {g : ℝ → ℂ} (hm : ∀ s t, g (s + t) = g s * g t) (h0 : g 0 = 1) {a : ℂ} (hd : HasDerivAt g a 0) :
    ∀ t, g t = Complex.exp (t * a) := by
  have hD : ∀ t, HasDerivAt g (g t * a) t := by
    intro t
    have h1 : HasDerivAt g a (t - t) := by rw [sub_self]; exact hd
    have h2 := (h1.comp_sub_const t t).const_mul (g t)
    have e : (fun s => g t * g (s - t)) = g := funext fun s => by rw [← hm, add_sub_cancel]
    rw [e] at h2
    exact h2
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * (-a))) (Complex.exp ((t : ℂ) * (-a)) * (-a)) t := by
    intro t
    have := (((hasDerivAt_id t).ofReal_comp).mul_const (-a)).cexp
    simp only [id, Complex.ofReal_one, one_mul] at this
    exact this
  have hk : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g s * Complex.exp ((s : ℂ) * (-a))) 0 t := by
    intro t
    have := (hD t).mul (he t)
    rwa [show g t * a * Complex.exp ((t : ℂ) * (-a)) + g t * (Complex.exp ((t : ℂ) * (-a)) * -a) = 0 by ring] at this
  have hc := is_const_of_deriv_eq_zero (f := fun s : ℝ => g s * Complex.exp ((s : ℂ) * (-a)))
    (fun t => (hk t).differentiableAt) (fun t => (hk t).deriv)
  intro t
  have h1 := hc t 0
  simp only [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
  have h2 : Complex.exp ((t : ℂ) * (-a)) * Complex.exp ((t : ℂ) * a) = 1 := by
    rw [← Complex.exp_add, mul_neg, neg_add_cancel, Complex.exp_zero]
  calc g t = g t * (Complex.exp ((t : ℂ) * (-a)) * Complex.exp ((t : ℂ) * a)) := by rw [h2, mul_one]
    _ = Complex.exp ((t : ℂ) * a) := by rw [← mul_assoc, h1, one_mul]

theorem character_eq_exp_of_hasDerivAt {χ : ℂ → ℂ} (hm : ∀ x y, χ (x + y) = χ x * χ y) (h0 : χ 0 = 1) {a b : ℂ}
    (ha : HasDerivAt (fun t : ℝ => χ ((t : ℂ) * 1)) a 0) (hb : HasDerivAt (fun t : ℝ => χ ((t : ℂ) * Complex.I)) b 0)
    (x : ℂ) : χ x = Complex.exp (x.re * a + x.im * b) := by
  have h1 := ode (g := fun t : ℝ => χ ((t : ℂ) * 1)) (fun s t => by push_cast; rw [add_mul, hm]) (by simpa using h0) ha
  have h2 := ode (g := fun t : ℝ => χ ((t : ℂ) * Complex.I)) (fun s t => by push_cast; rw [add_mul, hm]) (by simpa using h0) hb
  have e : x = (x.re : ℂ) * 1 + (x.im : ℂ) * Complex.I := by rw [mul_one]; exact (Complex.re_add_im x).symm
  have h1' := h1 x.re
  have h2' := h2 x.im
  conv_lhs => rw [e]
  rw [hm, h1', h2', ← Complex.exp_add]

theorem conj_form (x : ℂ) : (starRingEnd ℂ) x = (x.re : ℂ) - (x.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem exp_arg (x a b : ℂ) :
    x * ((a - Complex.I * b) / 2) + (starRingEnd ℂ) x * ((a + Complex.I * b) / 2) = x.re * a + x.im * b := by
  rw [conj_form]
  have hx : x = (x.re : ℂ) + (x.im : ℂ) * Complex.I := (Complex.re_add_im x).symm
  linear_combination ((a - Complex.I * b) / 2) * hx + (-((x.im : ℂ)) * b) * Complex.I_sq

end ArtinGaloisProofs.CentralCharacterComplexPlace
