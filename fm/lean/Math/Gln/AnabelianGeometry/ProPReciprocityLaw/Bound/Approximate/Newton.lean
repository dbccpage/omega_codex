import Mathlib

set_option autoImplicit false

open MvPolynomial IsUltrametricDist

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Approximate

variable {p : ℕ} [Fact p.Prime] {σ : Type} {t : σ → ℂ_[p]} {y z : ℂ_[p]}

noncomputable abbrev evalAt (t : σ → ℂ_[p]) (y : ℂ_[p]) :
    MvPolynomial (Option σ) ℤ →ₐ[ℤ] ℂ_[p] :=
  aeval fun o : Option σ => o.elim y t

theorem norm_add_le_of_le {r : ℝ} (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) : ‖y + z‖ ≤ r :=
  (norm_add_le_max y z).trans (max_le hy hz)

theorem norm_mul_le_of_le_one {r : ℝ} (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ 1) : ‖y * z‖ ≤ r := by
  simpa using norm_mul_le_of_le hy hz

theorem norm_le_one_of_norm_sub_le (hz : ‖z‖ ≤ 1) (h : ‖y - z‖ ≤ 1) : ‖y‖ ≤ 1 := by
  simpa using norm_add_le_of_le h hz

theorem norm_aeval_le_one (ht : ∀ i, ‖t i‖ ≤ 1) (P : MvPolynomial σ ℤ) : ‖aeval t P‖ ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using norm_intCast_le_one ℂ_[p] c
  | add P Q hP hQ => rw [map_add]; exact norm_add_le_of_le hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact norm_mul_le_of_le_one hP (ht i)

theorem norm_evalAt_le_one (ht : ∀ i, ‖t i‖ ≤ 1) (hy : ‖y‖ ≤ 1) (P : MvPolynomial (Option σ) ℤ) :
    ‖evalAt t y P‖ ≤ 1 :=
  norm_aeval_le_one (Option.forall.2 ⟨hy, ht⟩) P

theorem exists_taylor (ht : ∀ i, ‖t i‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (P : MvPolynomial (Option σ) ℤ) : ∃ c : ℂ_[p], ‖c‖ ≤ 1 ∧
      evalAt t y P = evalAt t z P + evalAt t z (pderiv none P) * (y - z) + c * (y - z) ^ 2 := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨c, hc, hP⟩ := hP
    obtain ⟨d, hd, hQ⟩ := hQ
    exact ⟨c + d, norm_add_le_of_le hc hd, by simp only [map_add, hP, hQ]; ring⟩
  | mul_X P i hP =>
    obtain ⟨c, hc, hP⟩ := hP
    cases i with
    | none =>
      refine ⟨c * y + evalAt t z (pderiv none P),
        norm_add_le_of_le (norm_mul_le_of_le_one hc hy) (norm_evalAt_le_one ht hz _), ?_⟩
      simp only [pderiv_mul, pderiv_X_self, map_add, map_mul, map_one, hP, aeval_X, Option.elim]
      ring
    | some i =>
      refine ⟨c * t i, norm_mul_le_of_le_one hc (ht i), ?_⟩
      simp only [pderiv_mul, pderiv_X_of_ne (Option.some_ne_none i), map_add, map_mul, map_zero,
        hP, aeval_X, Option.elim]
      ring

theorem norm_evalAt_sub_le (ht : ∀ i, ‖t i‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (P : MvPolynomial (Option σ) ℤ) : ‖evalAt t y P - evalAt t z P‖ ≤ ‖y - z‖ := by
  obtain ⟨c, hc, h⟩ := exists_taylor ht hy hz P
  rw [show evalAt t y P - evalAt t z P = (y - z) * (evalAt t z (pderiv none P) + c * (y + -z)) by
    rw [h]; ring]
  exact norm_mul_le_of_le_one le_rfl (norm_add_le_of_le (norm_evalAt_le_one ht hz _)
    (norm_mul_le_of_le_one hc (norm_add_le_of_le hy (by simpa using hz))))

variable {P : MvPolynomial (Option σ) ℤ}

theorem eq_of_norm_sub_lt (ht : ∀ i, ‖t i‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hPy : evalAt t y P = 0) (hPz : evalAt t z P = 0)
    (h : ‖y - z‖ < ‖evalAt t z (pderiv none P)‖) : y = z := by
  obtain ⟨c, hc, e⟩ := exists_taylor ht hy hz P
  by_contra hne
  have : evalAt t z (pderiv none P) = -((y - z) * c) :=
    mul_right_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hPy - hPz - e)
  rw [this, norm_neg] at h
  exact h.not_ge (norm_mul_le_of_le_one le_rfl hc)

theorem aeval_mem {K : Subfield ℂ_[p]} (ht : ∀ i, t i ∈ K) (P : MvPolynomial σ ℤ) :
    aeval t P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (ht i)

theorem exists_newton_step {K : Subfield ℂ_[p]} (ht : ∀ i, ‖t i‖ ≤ 1) (htK : ∀ i, t i ∈ K)
    (hy : ‖y‖ ≤ 1) (hzK : z ∈ K) (hP : evalAt t y P = 0)
    (h : ‖y - z‖ < ‖evalAt t y (pderiv none P)‖) :
    ∃ w ∈ K, ‖y - w‖ ≤ ‖y - z‖ * (‖y - z‖ / ‖evalAt t y (pderiv none P)‖) := by
  have hz : ‖z‖ ≤ 1 := norm_le_one_of_norm_sub_le hy
    (by rw [norm_sub_rev]; exact h.le.trans (norm_evalAt_le_one ht hy _))
  have hD : ‖evalAt t y (pderiv none P)‖ = ‖evalAt t z (pderiv none P)‖ := by
    rw [← norm_neg (evalAt t z _)]
    refine norm_eq_of_add_norm_lt_max (lt_max_of_lt_left ?_)
    rw [← sub_eq_add_neg]
    exact (norm_evalAt_sub_le ht hy hz _).trans_lt h
  rw [hD] at h ⊢
  have h0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hK : ∀ Q, evalAt t z Q ∈ K := aeval_mem (Option.forall.2 ⟨hzK, htK⟩)
  obtain ⟨c, hc, e⟩ := exists_taylor ht hy hz P
  refine ⟨z - evalAt t z P / evalAt t z (pderiv none P), sub_mem hzK (div_mem (hK _) (hK _)), ?_⟩
  rw [show y - (z - evalAt t z P / evalAt t z (pderiv none P)) =
      -((y - z) * ((y - z) / evalAt t z (pderiv none P)) * c) by
    field_simp; linear_combination hP - e, norm_neg]
  exact norm_mul_le_of_le_one (by rw [norm_mul, norm_div]) hc

theorem mem_closure_of_norm_sub_lt {K : Subfield ℂ_[p]} (ht : ∀ i, ‖t i‖ ≤ 1)
    (htK : ∀ i, t i ∈ K) (hy : ‖y‖ ≤ 1) (hzK : z ∈ K) (hP : evalAt t y P = 0)
    (h : ‖y - z‖ < ‖evalAt t y (pderiv none P)‖) : y ∈ closure (K : Set ℂ_[p]) := by
  have hr : ‖y - z‖ / ‖evalAt t y (pderiv none P)‖ < 1 :=
    (div_lt_one ((norm_nonneg _).trans_lt h)).2 h
  have key : ∀ k : ℕ, ∃ w ∈ K, ‖y - w‖ ≤ ‖y - z‖ ∧
      ‖y - w‖ ≤ (‖y - z‖ / ‖evalAt t y (pderiv none P)‖) ^ k := by
    intro k
    induction k with
    | zero => exact ⟨z, hzK, le_rfl, by simpa using h.le.trans (norm_evalAt_le_one ht hy _)⟩
    | succ k ih =>
      obtain ⟨w, hwK, hw, hk⟩ := ih
      obtain ⟨v, hvK, hv⟩ := exists_newton_step ht htK hy hwK hP (hw.trans_lt h)
      refine ⟨v, hvK, hv.trans ?_, hv.trans (by rw [pow_succ]; gcongr)⟩
      exact le_trans (by gcongr) (mul_le_of_le_one_right (norm_nonneg (y - z)) hr.le)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr
  obtain ⟨w, hwK, -, hw⟩ := key k
  exact ⟨w, hwK, by rw [dist_eq_norm]; exact hw.trans_lt hk⟩

end MainClauses.AnabelianReciprocity.ProP.Bound.Approximate
