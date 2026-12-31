import Mathlib
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a4b

variable {ι : Type*} (c ℓ : ι → ℝ)

def tm (k : ℕ) (i : ι) (z : ℂ) : ℂ := ((c i * (-ℓ i) ^ k : ℝ) : ℂ) * cexp (-(z * (ℓ i : ℂ)))

def DirichletSeriesDerivative (k : ℕ) (z : ℂ) : ℂ := ∑' i, tm c ℓ k i z

def uu (k : ℕ) (i : ι) : ℝ := c i * ℓ i ^ k * Real.exp (-(3 / 2 * ℓ i))

def HalfPlaneThreeHalves : Set ℂ := {z | 3 / 2 < z.re}

theorem isOpen_halfPlaneThreeHalves : IsOpen HalfPlaneThreeHalves := isOpen_lt continuous_const Complex.continuous_re

theorem hasDerivAt_dirichletTerm (k : ℕ) (i : ι) (z : ℂ) : HasDerivAt (tm c ℓ k i) (tm c ℓ (k + 1) i z) z := by
  have h1 : HasDerivAt (fun w : ℂ => -(w * (ℓ i : ℂ))) (-(ℓ i : ℂ)) z := by
    have h := (hasDerivAt_id z).mul_const (-(ℓ i : ℂ))
    have e : (fun w : ℂ => -(w * (ℓ i : ℂ))) = fun y => id y * -(ℓ i : ℂ) := by funext w; simp
    rw [e]; simpa using h
  have h2 := (h1.cexp).const_mul ((c i * (-ℓ i) ^ k : ℝ) : ℂ)
  exact h2.congr_deriv (by simp only [tm]; push_cast; ring)

variable {c ℓ}

theorem norm_dirichletTerm (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ ℓ i) (k : ℕ) (i : ι) (w : ℂ) :
    ‖tm c ℓ k i w‖ = c i * ℓ i ^ k * Real.exp (-(w.re * ℓ i)) := by
  simp only [tm, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, abs_pow, abs_neg,
    abs_of_nonneg (hc i), abs_of_nonneg (hl i)]
  congr 2
  simp

theorem summable_dirichletTermMajorant (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ ℓ i)
    (hs : Summable fun i => c i * Real.exp (-(5 / 4 * ℓ i))) (k : ℕ) : Summable (uu c ℓ k) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hs.mul_left ((k.factorial : ℝ) * 4 ^ k))
  · have := hc i; have := hl i; unfold uu; positivity
  · have h1 := Real.pow_div_factorial_le_exp (x := ℓ i / 4) (by linarith [hl i]) k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
    have := hc i
    calc uu c ℓ k i ≤ c i * (Real.exp (ℓ i / 4) * (4 ^ k * k.factorial)) * Real.exp (-(3 / 2 * ℓ i)) := by
          unfold uu; gcongr
      _ = (k.factorial * 4 ^ k) * (c i * Real.exp (-(5 / 4 * ℓ i))) := by
          rw [show -(5 / 4 * ℓ i) = ℓ i / 4 + -(3 / 2 * ℓ i) by ring, Real.exp_add]; ring

theorem norm_dirichletTerm_le_majorant (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ ℓ i) (k : ℕ) (i : ι) (w : ℂ) (hw : w ∈ HalfPlaneThreeHalves) :
    ‖tm c ℓ k i w‖ ≤ uu c ℓ k i := by
  rw [norm_dirichletTerm hc hl]
  unfold uu
  have := hc i; have := hl i
  have hw' : (3 / 2 : ℝ) < w.re := hw
  gcongr

theorem deriv_dirichletSeriesDerivative (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ ℓ i)
    (hs : Summable fun i => c i * Real.exp (-(5 / 4 * ℓ i))) (k : ℕ) (z : ℂ) (hz : z ∈ HalfPlaneThreeHalves) :
    deriv (DirichletSeriesDerivative c ℓ k) z = DirichletSeriesDerivative c ℓ (k + 1) z := by
  have h := hasSum_deriv_of_summable_norm (summable_dirichletTermMajorant hc hl hs k)
    (fun i => fun w _ => (hasDerivAt_dirichletTerm c ℓ k i w).differentiableAt.differentiableWithinAt) isOpen_halfPlaneThreeHalves
    (fun i w hw => norm_dirichletTerm_le_majorant hc hl k i w hw) hz
  have e : (fun i => deriv (tm c ℓ k i) z) = fun i => tm c ℓ (k + 1) i z :=
    funext fun i => (hasDerivAt_dirichletTerm c ℓ k i z).deriv
  rw [e] at h
  exact h.tsum_eq.symm

theorem differentiableOn_dirichletSeriesDerivative (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ ℓ i)
    (hs : Summable fun i => c i * Real.exp (-(5 / 4 * ℓ i))) (k : ℕ) : DifferentiableOn ℂ (DirichletSeriesDerivative c ℓ k) HalfPlaneThreeHalves :=
  differentiableOn_tsum_of_summable_norm (summable_dirichletTermMajorant hc hl hs k)
    (fun i => fun w _ => (hasDerivAt_dirichletTerm c ℓ k i w).differentiableAt.differentiableWithinAt) isOpen_halfPlaneThreeHalves
    (fun i w hw => norm_dirichletTerm_le_majorant hc hl k i w hw)

end ArtinGaloisProofs.a4b
