import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GammaFactors.MultisetShift

open Filter Complex Polynomial
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorExponentEquality

theorem decay (P : ℂ[X]) {ε : ℝ} (hε : ε < 0) : Tendsto (fun x : ℝ => P.eval (x : ℂ) * exp (ε * x)) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    rw [add_zero] at this
    refine this.congr fun x => ?_
    rw [eval_add, add_mul]
  | monomial n a =>
    have h1 : Tendsto (fun x : ℝ => x ^ n / Real.exp (-ε * x)) atTop (𝓝 0) :=
      (isLittleO_pow_exp_pos_mul_atTop n (neg_pos.2 hε)).tendsto_div_nhds_zero
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).const_mul a
    rw [Complex.ofReal_zero, mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, eval_monomial, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [neg_mul, Complex.exp_neg, div_inv_eq_mul, mul_assoc]

theorem eq_zero_of_tendsto_eval_atTop_zero (P : ℂ[X]) (h : Tendsto (fun x : ℝ => P.eval (x : ℂ)) atTop (𝓝 0)) : P = 0 := by
  by_cases hd : 0 < P.degree
  · have h1 : Tendsto (fun x : ℝ => ‖(x : ℂ)‖) atTop atTop := by
      simp only [Complex.norm_real]
      exact tendsto_norm_atTop_atTop
    exact absurd h.norm (not_tendsto_nhds_of_tendsto_atTop (P.tendsto_norm_atTop hd h1) _)
  · have hc := eq_C_of_degree_le_zero (not_lt.1 hd)
    rw [hc] at h ⊢
    simp only [eval_C] at h
    rw [tendsto_nhds_unique tendsto_const_nhds h, C_0]

theorem core {ι : Type} (Q : ℝ → ℂ[X]) (a : ι → ℂ) (δ : ι → ℝ) (J : Finset ι) (hQ : ∀ j ∈ J, Q (δ j) ≠ 0)
    (H : ∀ x : ℝ, ∑ j ∈ J, a j * (Q (δ j)).eval (x : ℂ) * exp (δ j * x) = 0) (w : ℂ) : ∑ j ∈ J, a j * exp (δ j * w) = 0 := by
  induction J using Finset.strongInduction with
  | H J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨j0, hj0, hmax⟩ := J.exists_max_image δ hne
    set J0 := J.filter fun j => δ j = δ j0 with hJ0
    set J1 := J.filter fun j => ¬ δ j = δ j0 with hJ1
    set A0 := ∑ j ∈ J0, a j with hA0
    have s0 : ∀ x : ℝ, ∑ j ∈ J0, a j * (Q (δ j)).eval (x : ℂ) * exp (δ j * x) = A0 * (Q (δ j0)).eval (x : ℂ) * exp (δ j0 * x) := fun x => by
      rw [hA0, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    have H' : ∀ x : ℝ, A0 * (Q (δ j0)).eval (x : ℂ) * exp (δ j0 * x) + ∑ j ∈ J1, a j * (Q (δ j)).eval (x : ℂ) * exp (δ j * x) = 0 := fun x => by
      rw [← s0, hJ0, hJ1, Finset.sum_filter_add_sum_filter_not]; exact H x
    have e1 : ∀ x : ℝ, (C A0 * Q (δ j0)).eval (x : ℂ) = -∑ j ∈ J1, a j * ((Q (δ j)).eval (x : ℂ) * exp (((δ j - δ j0 : ℝ) : ℂ) * x)) := fun x => by
      have h1 := H' x
      have h2 : ∑ j ∈ J1, a j * (Q (δ j)).eval (x : ℂ) * exp (δ j * x) =
          exp (δ j0 * x) * ∑ j ∈ J1, a j * ((Q (δ j)).eval (x : ℂ) * exp (((δ j - δ j0 : ℝ) : ℂ) * x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : exp (δ j * x) = exp (δ j0 * x) * exp (((δ j - δ j0 : ℝ) : ℂ) * x) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      rw [h2] at h1
      rw [eval_mul, eval_C]
      have h3 : exp (δ j0 * x) * (A0 * (Q (δ j0)).eval (x : ℂ) + ∑ j ∈ J1, a j * ((Q (δ j)).eval (x : ℂ) * exp (((δ j - δ j0 : ℝ) : ℂ) * x))) = 0 := by
        rw [← h1]; ring
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h3).resolve_left (exp_ne_zero _))
    have t1 : Tendsto (fun x : ℝ => (C A0 * Q (δ j0)).eval (x : ℂ)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => -∑ j ∈ J1, a j * ((Q (δ j)).eval (x : ℂ) * exp (((δ j - δ j0 : ℝ) : ℂ) * x))) atTop (𝓝 (-∑ j ∈ J1, a j * 0)) :=
        (tendsto_finsetSum _ fun j hj => (decay (Q (δ j)) (sub_neg.2 (lt_of_le_of_ne (hmax j (Finset.mem_filter.1 hj).1) (Finset.mem_filter.1 hj).2))).const_mul (a j)).neg
      simp only [mul_zero, Finset.sum_const_zero, neg_zero] at this
      exact this.congr fun x => (e1 x).symm
    have A00 : A0 = 0 := by
      have := eq_zero_of_tendsto_eval_atTop_zero _ t1
      rcases mul_eq_zero.1 this with h | h
      · exact C_eq_zero.1 h
      · exact absurd h (hQ j0 hj0)
    have i1 := ih J1 (Finset.filter_ssubset.2 ⟨j0, hj0, fun h => h rfl⟩) (fun j hj => hQ j (Finset.mem_filter.1 hj).1) fun x => by
      have := H' x
      rwa [A00, zero_mul, zero_mul, zero_add] at this
    rw [← Finset.sum_filter_add_sum_filter_not J fun j => δ j = δ j0, ← hJ0, ← hJ1, i1, add_zero]
    have : ∑ j ∈ J0, a j * exp (δ j * w) = A0 * exp (δ j0 * w) := by
      rw [hA0, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    rw [this, A00, zero_mul]

end GeneralLinearForms.Proofs₂.GammaFactorExponentEquality
