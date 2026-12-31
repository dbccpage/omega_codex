import Mathlib
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke

theorem one_param {f : ℝ → ℂ} (hm : ∀ s t, f (s + t) = f s * f t) (h0 : f 0 = 1)
    (hd : DifferentiableAt ℝ f 0) : ∀ t, f t = Complex.exp (deriv f 0 * t) := by
  set a := deriv f 0
  have hder : ∀ t, HasDerivAt f (f t * a) t := by
    intro t
    have h1 : HasDerivAt (fun s => f (t + s)) (f t * a) (t - t) := by
      rw [sub_self]
      have : (fun s => f (t + s)) = fun s => f t * f s := funext fun s => hm t s
      rw [this]
      exact hd.hasDerivAt.const_mul (f t)
    have h2 := h1.comp_sub_const t t
    have e : (fun x => (fun s => f (t + s)) (x - t)) = f := funext fun x => by simp
    rwa [e] at h2
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(a * s))) (Complex.exp (-(a * t)) * (-a)) t := by
    intro t
    have h := ((hasDerivAt_id (t : ℂ)).const_mul a).neg.cexp
    have h' := h.comp_ofReal
    simpa using h'
  have hu : ∀ t, HasDerivAt (fun s => f s * Complex.exp (-(a * s))) 0 t := by
    intro t
    exact ((hder t).mul (he t)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (f := fun s : ℝ => f s * Complex.exp (-(a * s)))
    (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv)
  intro t
  have := hc t 0
  simp only [h0, mul_zero, neg_zero, Complex.exp_zero, mul_one, Complex.ofReal_zero] at this
  have hne : Complex.exp (-(a * t)) ≠ 0 := Complex.exp_ne_zero _
  calc f t = f t * Complex.exp (-(a * t)) * Complex.exp (a * t) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (a * t) := by rw [this, one_mul]

theorem re_zero {f : ℝ → ℂ} (hm : ∀ s t, f (s + t) = f s * f t) (h0 : f 0 = 1)
    (hd : DifferentiableAt ℝ f 0) (h1 : ∀ t, ‖f t‖ = 1) : (deriv f 0).re = 0 := by
  have := h1 1
  rw [one_param hm h0 hd 1, Complex.norm_exp] at this
  simpa using this

theorem exp_one (X : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) :
    ((Matrix.isUnit_exp ((t : ℂ) • X)).unit : GL (Fin 1) ℂ).val = Matrix.of (fun _ _ => Complex.exp (t * X 0 0)) := by
  have hX : (t : ℂ) • X = Matrix.diagonal (fun _ => (t : ℂ) * X 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [IsUnit.unit_spec, hX, Matrix.exp_diagonal]
  ext i j; fin_cases i; fin_cases j; simp [Complex.exp_eq_exp_ℂ]

end ArtinGaloisProofs.F8B_hecke
