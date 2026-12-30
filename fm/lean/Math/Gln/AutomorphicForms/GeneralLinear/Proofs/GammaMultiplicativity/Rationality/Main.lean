import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Polynomial Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.GammaRationality

theorem differentiable_cpow_neg (q : ℝ) (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := by
  have hqc : (q : ℂ) ≠ 0 := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this.ne'
  intro s
  exact (differentiableAt_id.neg).const_cpow (Or.inl hqc)

theorem differentiable_eval_cpow_neg (q : ℝ) (hq : 1 < q) (Q : ℂ[X]) : Differentiable ℂ (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) :=
  Q.differentiable.comp (differentiable_cpow_neg q hq)

theorem polyZero (q : ℝ) (hq : 1 < q) (Q : ℂ[X]) (h : ∀ s : ℂ, Q.eval ((q : ℂ) ^ (-s)) = 0) : Q = 0 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hlc : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  refine Polynomial.eq_zero_of_infinite_isRoot Q (Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro w hw
  have hw0 : w ≠ 0 := hw
  have := h (-(Complex.log w) / (Real.log q : ℂ))
  rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le] at this
  have e : ((Real.log q : ℝ) : ℂ) * -(-(Complex.log w) / (Real.log q : ℂ)) = Complex.log w := by
    field_simp
  rw [e, Complex.exp_log hw0] at this
  exact this

theorem main : GeneralLinearForms.GammaMultiplicativity.ExistsDenominatorPolynomial → GeneralLinearForms.GammaMultiplicativity.St_div → GeneralLinearForms.GammaMultiplicativity.EntireQuotientIsLaurentPolynomial → GeneralLinearForms.GammaMultiplicativity.St_rat := by
  intro hO hD hE q A B hR
  have hq : 1 < q := hR.1
  have hA : Differentiable ℂ A := hR.2.1
  have hB : Differentiable ℂ B := hR.2.2.1
  have hA0 : A ≠ 0 := hR.2.2.2.1
  have hB0 : B ≠ 0 := hR.2.2.2.2.1
  have hqc : (q : ℂ) ≠ 0 := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this.ne'
  obtain ⟨Q, hQ0, hQ⟩ := hO q A B hR
  obtain ⟨E, hEd, hEe⟩ := hD (fun s => Q.eval ((q : ℂ) ^ (-s)) * A s) B ((differentiable_eval_cpow_neg q hq Q).mul hA) hB hB0 hQ
  obtain ⟨P, N, hP⟩ := hE q A B Q E hR hEd hEe
  have hid : ∀ s, (X ^ N * Q).eval ((q : ℂ) ^ (-s)) * A s = P.eval ((q : ℂ) ^ (-s)) * B s := fun s => by
    rw [← hP s, eval_mul, eval_pow, eval_X, mul_assoc, hEe s, mul_assoc]
  have hXQ : (X ^ N * Q : ℂ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hQ0
  refine ⟨P, X ^ N * Q, ?_, hXQ, hid⟩
  rintro rfl
  have h1 : AnalyticOnNhd ℂ (fun s : ℂ => (X ^ N * Q : ℂ[X]).eval ((q : ℂ) ^ (-s))) Set.univ :=
    (differentiable_eval_cpow_neg q hq _).differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ A Set.univ := hA.differentiableOn.analyticOnNhd isOpen_univ
  rcases h1.eq_zero_or_eq_zero_of_mul_eq_zero h2 (fun s _ => by simpa using hid s) isPreconnected_univ with h | h
  · exact hXQ (polyZero q hq _ fun s => h s (Set.mem_univ _))
  · exact hA0 (funext fun s => h s (Set.mem_univ _))

end GeneralLinearForms.Proofs₂.GammaRationality
