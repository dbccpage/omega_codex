import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.IntegrandBounds
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

theorem re_hm_diag (y : Fin N → Fin N → ℝ) (i : Fin N) : (hm y i i).re = y i i := by
  simp [hm]

theorem diag_pos {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (i : Fin N) : 0 < x σ i i := by
  have h := (hx σ).diag_pos (i := i)
  rw [Complex.pos_iff, re_hm_diag] at h
  exact h.1

theorem off_le {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) {a b : Fin N} (hab : a ≠ b) :
    |x σ a b| ≤ x σ a a + x σ b b := by
  have inj : Function.Injective ![a, b] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have h2 := ((hx σ).submatrix inj).det_pos
  rw [Matrix.det_fin_two, Complex.pos_iff] at h2
  have h2' := h2.1
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re, Complex.mul_re,
    hm, Matrix.of_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im] at h2'
  have ha := diag_pos X hx σ a
  have hb := diag_pos X hx σ b
  have h3 : x σ a b ^ 2 < 2 * x σ a a * x σ b b := by ring_nf at h2'; nlinarith [sq_nonneg (x σ b a)]
  have h4 : 2 * x σ a a * x σ b b ≤ (x σ a a + x σ b b) ^ 2 := by nlinarith [sq_nonneg (x σ a a), sq_nonneg (x σ b b)]
  exact abs_le_of_sq_le_sq (h3.le.trans h4) (by positivity)

theorem norm_le_tr {x : X.H} (hx : x ∈ X.cone) : ‖x‖ ≤ ∑ σ, ∑ i, x σ i i := by
  have hd : ∀ σ i, 0 ≤ x σ i i := fun σ i => (diag_pos X hx σ i).le
  have hT : 0 ≤ ∑ σ, ∑ i, x σ i i := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => hd σ i
  have hin : ∀ σ, ∑ i, x σ i i ≤ ∑ σ, ∑ i, x σ i i := fun σ =>
    Finset.single_le_sum (f := fun σ => ∑ i, x σ i i) (fun σ _ => Finset.sum_nonneg fun i _ => hd σ i)
      (Finset.mem_univ σ)
  refine (pi_norm_le_iff_of_nonneg hT).mpr fun σ => (pi_norm_le_iff_of_nonneg hT).mpr fun a =>
    (pi_norm_le_iff_of_nonneg hT).mpr fun b => ?_
  rw [Real.norm_eq_abs]
  by_cases hab : a = b
  · subst hab
    rw [abs_of_pos (diag_pos X hx σ a)]
    exact (Finset.single_le_sum (f := fun i => x σ i i) (fun i _ => hd σ i) (Finset.mem_univ a)).trans (hin σ)
  · exact (off_le X hx σ hab).trans ((Finset.add_le_sum (f := fun i => x σ i i) (fun i _ => hd σ i)
      (Finset.mem_univ a) (Finset.mem_univ b) hab).trans (hin σ))

theorem absorb {c : ℝ} (hc : 0 < c) (L : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (1 + T) ^ L * Real.exp (-c * T) ≤ (L ! * (2 / c) ^ L * Real.exp (c / 2)) * Real.exp (-(c / 2) * T) := by
  have h1 := Real.pow_div_factorial_le_exp (x := c / 2 * (1 + T)) (by positivity) L
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < L !), mul_pow] at h1
  have h2 : (1 + T) ^ L ≤ L ! * (2 / c) ^ L * Real.exp (c / 2 * (1 + T)) := by
    have hcL : (0 : ℝ) < (c / 2) ^ L := by positivity
    have e : (2 / c) ^ L * (c / 2) ^ L = 1 := by rw [← mul_pow, div_mul_div_comm, mul_comm 2 c,
      div_self (by positivity), one_pow]
    calc (1 + T) ^ L = (2 / c) ^ L * ((c / 2) ^ L * (1 + T) ^ L) := by rw [← mul_assoc, e, one_mul]
      _ ≤ (2 / c) ^ L * (Real.exp (c / 2 * (1 + T)) * L !) := by gcongr
      _ = _ := by ring
  have e2 : Real.exp (c / 2 * (1 + T)) * Real.exp (-c * T) = Real.exp (c / 2) * Real.exp (-(c / 2) * T) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + T) ^ L * Real.exp (-c * T) ≤ (L ! * (2 / c) ^ L * Real.exp (c / 2 * (1 + T))) * Real.exp (-c * T) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, e2]; ring
end ArtinGaloisProofs.FiberIntegralSmoothness
