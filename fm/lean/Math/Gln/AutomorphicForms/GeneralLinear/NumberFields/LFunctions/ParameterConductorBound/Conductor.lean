import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

open Filter Complex MeasureTheory Set
open GaussianFoundations GaussianFoundations.Zeros QuaternionForms.Cone
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open Automorphic (IsChar)
open scoped ContDiff Topology

noncomputable section
namespace GeneralLinearForms.B.cond

theorem C_pos {A : LFunctionData} {D : ℕ} (h : A.Ok D) (t : ℝ) : 0 < A.C t :=
  mul_pos (pow_pos h.QPositive 2) (Multiset.prod_pos fun a ha => by
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 ha
    refine lt_of_lt_of_le ?_ (re_le_norm _)
    have := h.gamma.2 m hm
    simp; linarith)

theorem means {x y : ℂ} {δ : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hδ : 0 < δ) : 0 ≤ (y * x).re - (1 + δ) * x.re - (1 + δ⁻¹) * y.re + (1 + δ + δ⁻¹) := by
  have f {z : ℂ} (h : ‖z‖ ≤ 1) : 0 ≤ 1 - (z.re * z.re + z.im * z.im) := by
    rw [← normSq_apply, normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  refine nonneg_of_mul_nonneg_right (a := δ) ?_ hδ
  rw [mul_re]; field_simp
  nlinarith [f hy, mul_nonneg (sq_nonneg δ) (f hx), sq_nonneg (δ * (1 - x.re) + (1 - y.re)), sq_nonneg (δ * x.im - y.im)]

end cond
open GeneralLinearForms.B.cond

theorem s_cond : St_cond := fun Z θ X A h n φ M δ hn hφ hδ => by
  obtain ⟨c, H⟩ := h.pos
  set l := Real.log ((A 1).C 0)
  set K := |2 * c - l|
  set K' := |c * (4 + 2 * δ + 2 * δ⁻¹) + (1 + δ⁻¹) / n * Real.log ((A φ).C 0) - (1 + δ + δ⁻¹) * l|
  refine ⟨Real.exp (M * K + n * M * K'), Real.exp_pos _, fun m ψ t hm hM hψ => ?_⟩
  have h1 : IsChar 1 (1 : C(Z, ℂ)) := Automorphic.isChar_one
  have h2 : IsChar (n * m) (φ * ψ : C(Z, ℂ)) := hφ.mul hψ
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have mM : (m : ℝ) ≤ M := by exact_mod_cast hM
  have nx u : ‖ψ u * exp (-(t * Z.pos u * I)) / (m : ℝ)‖ ≤ 1 := by
    simpa [norm_exp, div_le_one m0] using hψ.norm_le u
  have ny u : ‖φ u / (n : ℝ)‖ ≤ 1 := by simpa [div_le_one n0] using hφ.norm_le u
  have p := C_pos (h.ok _ _ hψ) t
  have a := H 2 ![1, m] ![1, ψ] ![1, -(1 / m)] ![0, t] (fun i => by fin_cases i; exacts [h1, hψ]) (by simp [m0.ne']) fun u => by
    have := (re_le_norm _).trans (nx u)
    rw [div_ofReal_re] at this
    simp [-mul_re]; rwa [inv_mul_eq_div]
  have b := H 4 ![n * m, m, n, 1] ![φ * ψ, ψ, φ, 1] ![1 / (n * m), -((1 + δ) / m), -((1 + δ⁻¹) / n), 1 + δ + δ⁻¹] ![t, t, 0, 0]
    (fun i => by fin_cases i; exacts [h2, hψ, hφ, h1]) (by simp [Fin.sum_univ_four]; field_simp; ring) fun u => by
    have := means (nx u) (ny u) hδ
    rw [div_mul_div_comm, ← ofReal_mul n, div_ofReal_re, div_ofReal_re, div_ofReal_re, ← mul_assoc] at this
    simp only [Fin.sum_univ_four]
    simp [-mul_re]
    convert this using 1; ring
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val, abs_neg, Nat.cast_mul] at a b
  rw [abs_one, abs_of_pos (by positivity)] at a
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)] at b
  have k : 0 ≤ K := abs_nonneg _
  have k' : 0 ≤ K' := abs_nonneg _
  constructor
  · rw [← Real.exp_log p, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have : -Real.log ((A ψ).C t) / m ≤ K := le_trans (by field_simp at a ⊢; push_cast at a; linarith) (le_abs_self _)
    rw [div_le_iff₀ m0] at this
    nlinarith [mul_le_mul_of_nonneg_right mM k, show 0 ≤ n * M * K' by positivity]
  · rw [Real.rpow_def_of_pos p, ← Real.exp_add, ← Real.log_le_iff_le_exp (C_pos (h.ok _ _ h2) t)]
    have : (Real.log ((A (φ * ψ)).C t) - Real.log ((A ψ).C t) * (n * (1 + δ))) / (n * m) ≤ K' := le_trans (by
      convert sub_nonpos.2 b using 0
      rw [← sub_nonpos]; congr! 1; field_simp; ring) (le_abs_self _)
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith [mul_le_mul_of_nonneg_right mM (mul_nonneg n0.le k'), show 0 ≤ M * K by positivity]

end GeneralLinearForms.B
