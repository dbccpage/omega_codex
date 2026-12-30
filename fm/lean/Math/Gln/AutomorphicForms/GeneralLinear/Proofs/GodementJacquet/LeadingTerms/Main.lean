import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LeadingTerms.Nonvanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LeadingTermNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : St_lead := by
  intro ι _ D J ε z s₀ N d₀ hJD hJ3 hpos hev
  have hJ : ∀ x ∈ J, ε x = 0 ∧ z x = -s₀ := fun x hx => ⟨(hJ3 x hx).1, (hJ3 x hx).2.1⟩
  set d₁ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x => d₀ x + if x ∈ D \ J then 2 * N else 0) with hd₁
  have d₁a : ∀ x, d₁ x = d₀ x + if x ∈ D \ J then 2 * N else 0 := fun x => rfl
  have d₁J : ∀ x ∈ J, d₁ x = 0 := fun x hx => by
    rw [d₁a, (hJ3 x hx).2.2, if_neg (fun h => (Finset.mem_sdiff.1 h).2 hx)]
  have d₁e : ∀ x, Even (ε x + d₁ x) := fun x => by
    rw [d₁a, ← add_assoc]
    refine (hev x).add ?_
    split_ifs
    · exact even_two_mul N
    · exact Even.zero
  set c' : ℂ := ∏ x, LeadingGammaTerm D J ε z N x (d₁ x) s₀ with hc'
  have c'0 : c' ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => leadingGammaTerm_ne_zero hJ hpos x _ (d₁e x) (d₁J x)
  refine ⟨fun s => (∏ x, AA D J ε z s₀ N x s) * c'⁻¹, ?_, fun R R' c hR' hR => ?_⟩
  · exact (Differentiable.fun_finsetProd fun x _ => differentiable_AA D J ε z s₀ N x).mul_const _
  set e : ι →₀ ℕ := ∑ x ∈ D \ J, Finsupp.single x (2 * N) with he
  have hmon : ∏ x ∈ D \ J, (MvPolynomial.X x : MvPolynomial ι ℂ) ^ (2 * N) = MvPolynomial.monomial e 1 := by
    rw [he, MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun x _ => MvPolynomial.X_pow_eq_monomial
  have hlow : ∀ d ∈ R'.support, ∀ x ∈ D \ J, 2 * N ≤ d x := by
    intro d hd x hx
    rw [MvPolynomial.mem_support_iff, hR', hmon, MvPolynomial.coeff_mul_monomial'] at hd
    have hle : e ≤ d := by
      by_contra h
      rw [if_neg h] at hd; exact hd rfl
    have hex : e x = 2 * N := by
      rw [he, Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_ite_eq' , if_pos hx]
    exact hex ▸ hle x
  have hev' : ∀ b : ι → ℝ, (∀ x ∈ J, b x = 0) → MvPolynomial.eval (fun x => (b x : ℂ)) R' = c * ∏ x, (b x : ℂ) ^ d₁ x := by
    intro b hb
    rw [hR', map_mul, hR b hb, map_prod, mul_assoc]
    congr 1
    simp only [d₁a, pow_add, Finset.prod_mul_distrib, map_pow, MvPolynomial.eval_X]
    congr 1
    simp only [pow_ite, pow_zero]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hco := coef J R' c d₁ hev'
  have hoff : ∀ d ∈ R'.support, ∀ x, x ∈ D → Even (ε x + d x) → off J ε N x ≤ d x := by
    intro d hd x hD hE
    have h1 := Nat.even_iff.1 hE
    by_cases hx : x ∈ J
    · rw [off, if_pos hx, (hJ x hx).1]; simp
    · have := hlow d hd x (Finset.mem_sdiff.2 ⟨hD, hx⟩)
      rw [off, if_neg hx]
      omega
  refine ⟨fun s => (∑ d ∈ R'.support, R'.coeff d * ∏ x, LeadingGammaTerm D J ε z N x (d x) s) * c'⁻¹, ?_, ?_, fun s hs => ?_⟩
  · exact (Differentiable.fun_sum fun d _ => (Differentiable.fun_finsetProd fun x _ => differentiable_QQ D J ε z N x (d x)).const_mul _).mul_const _
  · simp only
    rw [Finset.sum_eq_single d₁]
    · rw [hco d₁ d₁J, if_pos rfl, ← hc', mul_assoc, mul_inv_cancel₀ c'0, mul_one]
    · intro d _ hne
      by_cases hdJ : ∀ x ∈ J, d x = 0
      · rw [hco d hdJ, if_neg (Ne.symm hne), zero_mul]
      · push Not at hdJ
        obtain ⟨x, hx, hdx⟩ := hdJ
        rw [Finset.prod_eq_zero (Finset.mem_univ x) (QQ_eq_zero_of_mem hJD hJ hx hdx), mul_zero]
    · intro h
      rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]
  · have hS : (s - s₀) ^ J.card = ∏ x, PoleClearingFactor J s₀ x s := by
      unfold PoleClearingFactor
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    change (s - s₀) ^ J.card * ((∏ x, AA D J ε z s₀ N x s) * c'⁻¹ * ∑ d ∈ R'.support, R'.coeff d * ∏ x, TT D ε z x (d x) s) =
      (∑ d ∈ R'.support, R'.coeff d * ∏ x, LeadingGammaTerm D J ε z N x (d x) s) * c'⁻¹
    rw [hS, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : ∏ x, LeadingGammaTerm D J ε z N x (d x) s = (∏ x, PoleClearingFactor J s₀ x s) * (∏ x, AA D J ε z s₀ N x s) * ∏ x, TT D ε z x (d x) s := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => (loc hJD hJ x (d x) s (hs x) (hoff d hd x)).symm
    rw [this]; ring

end GeneralLinearForms.GodementJacquet.LeadingTermNonvanishing₂
