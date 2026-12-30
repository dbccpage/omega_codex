import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
namespace ArtinSoluble.X.A12.ConvexityBound
open Complex Filter

theorem strip {a b : ℝ} (ab : a < b) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (E : ℂ → ℂ) (M : ℝ), 0 ≤ M → Differentiable ℂ E → ArtinGalois.AutomorphicAnalyticInputs.FinOrd E →
    (∀ s : ℂ, s.re = a ∨ s.re = b → ‖E s‖ ≤ M * (2 + ‖s - 1‖) ^ k) → ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ c * (M * (2 + ‖s - 1‖) ^ k) := by
  obtain ⟨o, one⟩ : ∃ o : ℂ, ∀ s : ℂ, a ≤ s.re → 1 ≤ ‖s - o‖ := ⟨a - 1, fun s h => le_trans (by simp; linarith) (re_le_norm _)⟩
  have pos := fun s h => pow_pos (one_pos.trans_le (one s h)) k
  obtain ⟨d, d0, l, u⟩ : ∃ d : ℝ, 0 ≤ d ∧ (∀ s : ℂ, a ≤ s.re → 2 + ‖s - 1‖ ≤ d * ‖s - o‖) ∧ ∀ s, ‖s - o‖ ≤ d * (2 + ‖s - 1‖) :=
    ⟨3 + ‖o - 1‖, by positivity, fun s h => by nlinarith [one s h, norm_nonneg (o - 1), norm_sub_le_norm_sub_add_norm_sub s o 1],
      fun s => by nlinarith [norm_nonneg (s - 1), norm_nonneg (o - 1), norm_sub_le_norm_sub_add_norm_sub s 1 o, norm_sub_rev o 1]⟩
  refine ⟨d ^ k * d ^ k, by positivity, fun E M M0 df ord bd s sa sb => ?_⟩
  have edge : ∀ s : ℂ, s.re = a ∨ s.re = b → ‖E s / (s - o) ^ k‖ ≤ M * d ^ k := fun s h => by
    have sa : a ≤ s.re := by cases h <;> linarith
    rw [norm_div, norm_pow, div_le_iff₀ (pos s sa), mul_assoc, ← mul_pow]
    exact (bd s h).trans (by gcongr; exact l s sa)
  have := PhragmenLindelof.vertical_strip (f := fun s => E s / (s - o) ^ k) (DifferentiableOn.diffContOnCl (df.differentiableOn.div (by fun_prop) fun s m => ?_)) ?_
    (fun s h => edge s (.inl h)) (fun s h => edge s (.inr h)) sa sb
  · rw [norm_div, norm_pow, div_le_iff₀ (pos s sa)] at this
    grw [this, u, mul_pow]; exact le_of_eq (by ring)
  · rw [closure_preimage_re, closure_Ioo ab.ne] at m
    rw [← norm_pos_iff, norm_pow]; exact pos s m.1
  obtain ⟨C, N, h⟩ := ord a b
  obtain ⟨c, c0, lt⟩ := exists_between (div_pos Real.pi_pos (sub_pos.2 ab))
  refine ⟨c, lt, N * c⁻¹, .of_bound |C| (eventually_inf_principal.2 (.of_forall fun s m => ?_))⟩
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.abs_exp, mul_assoc, Real.exp_nat_mul]
  refine (div_le_self (norm_nonneg _) (one_le_pow₀ (one s m.1.le))).trans ((h s m.1.le m.2.le).trans ?_)
  gcongr
  · exact le_abs_self C
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm, add_le_add_iff_right, le_inv_mul_iff₀ c0]; linarith [Real.add_one_le_exp (c * |s.im|)]

end ArtinSoluble.X.A12.ConvexityBound
