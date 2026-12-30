import Mathlib

open MeasureTheory Filter Complex
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral

theorem geo {C z I : ℂ} (h : HasSum (fun j : ℕ => C * z ^ j) I) : (1 - z) * I = C := by
  by_cases hC : C = 0
  · subst hC
    have : I = 0 := h.unique (by simp)
    simp [this]
  · have hs : Summable (fun j : ℕ => z ^ j) := by
      have := h.summable.mul_left C⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hC] using this
    have hz : ‖z‖ < 1 := summable_geometric_iff_norm_lt_one.1 hs
    have h2 := (hasSum_geometric_of_norm_lt_one hz).mul_left C
    have h3 := h.unique h2
    have hne : (1 - z) ≠ 0 := by
      intro h0
      have : z = 1 := by linear_combination -h0
      rw [this] at hz; simp at hz
    rw [h3]; field_simp

theorem int_pieces {X ι : Type*} [MeasurableSpace X] [Countable ι] (ν : Measure X) (F : X → ℂ) (hF : Integrable F ν)
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, ν.real (A i) = w i) (hc : ∀ i, ∀ x ∈ A i, F x = c i) (h0 : ∀ x, x ∉ ⋃ i, A i → F x = 0) :
    HasSum (fun i => (w i : ℂ) * c i) (∫ x, F x ∂ν) := by
  have h := hasSum_integral_iUnion hA hd hF.integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0] at h
  have e : (fun i => (w i : ℂ) * c i) = fun n => ∫ (x : X) in A n, F x ∂ν := by
    funext i
    rw [setIntegral_congr_fun (hA i) (hc i), setIntegral_const, hw i]
    simp
  rw [e]; exact h

theorem sum_sig {X : Type*} (R : ℕ → Finset X) (t : (j : ℕ) → X → ℂ) (I : ℂ)
    (h : HasSum (fun i : (Σ j : ℕ, {x // x ∈ R j}) => t i.1 i.2.1) I) : HasSum (fun j => ∑ x ∈ R j, t j x) I := by
  refine h.sigma fun j => ?_
  have := hasSum_fintype (fun x : {x // x ∈ R j} => t j x.1)
  rwa [Finset.univ_eq_attach, Finset.sum_attach (R j) (fun x => t j x)] at this

theorem sqrt_pow_mul_cexp_eq_cpow_neg (Q : ℝ) (hQ : 0 < Q) (m : ℕ) (s : ℂ) :
    ((√Q ^ (m + 1) : ℝ) : ℂ) * (cexp ((s - ((m + 1 + 1 : ℕ) + 1) / 2) * (Real.log Q⁻¹ : ℝ)) * ((Q⁻¹ ^ (m + 1 + 1) : ℝ) : ℂ)) = (Q : ℂ) ^ (-s) := by
  set L := Real.log Q with hL
  have hq : Q = Real.exp L := (Real.exp_log hQ).symm
  have hs : √Q = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hQ.le (Real.exp_pos _).le, ← Real.exp_add]; rw [add_halves]; exact hq
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [cpow_def_of_ne_zero hQc, ← ofReal_log hQ.le, ← hL, Real.log_inv, ← hL, hs]
  have h1 : ((Q⁻¹ ^ (m + 1 + 1) : ℝ) : ℂ) = cexp (-(m + 1 + 1 : ℕ) * L) := by
    rw [hq, ← Real.exp_neg, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : ((Real.exp (L / 2) ^ (m + 1) : ℝ) : ℂ) = cexp ((m + 1 : ℕ) * (L / 2)) := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

end GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
