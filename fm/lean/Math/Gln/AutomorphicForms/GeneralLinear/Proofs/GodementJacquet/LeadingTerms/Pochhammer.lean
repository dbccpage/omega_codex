import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LeadingTermNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {ι : Type} [Fintype ι]

theorem vanish (J : Finset ι) (P : MvPolynomial ι ℂ)
    (h : ∀ b : ι → ℝ, (∀ x ∈ J, b x = 0) → MvPolynomial.eval (fun x => (b x : ℂ)) P = 0) (d : ι →₀ ℕ) (hd : ∀ x ∈ J, d x = 0) :
    P.coeff d = 0 := by
  set P₀ : MvPolynomial ι ℂ := ∑ m ∈ P.support.filter (fun m => ∀ x ∈ J, m x = 0), MvPolynomial.monomial m (P.coeff m) with hP₀
  have hz : P₀ = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (fun t : ℝ => (t : ℂ))) (fun _ => Set.infinite_range_of_injective ofReal_injective)
      fun y hy => ?_
    choose b hb using fun x => hy x (Set.mem_univ x)
    have hy' : y = fun x => (b x : ℂ) := funext fun x => (hb x).symm
    have h1 := h (fun x => if x ∈ J then 0 else b x) (fun x hx => if_pos hx)
    rw [MvPolynomial.eval_eq'] at h1
    rw [map_zero, ← h1, hP₀, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ J
      · rw [hm x hx, pow_zero, pow_zero]
      · rw [hy', if_neg hx]
    · push Not at hm
      obtain ⟨x, hx, hmx⟩ := hm
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (by rw [if_pos hx, ofReal_zero, zero_pow hmx]), mul_zero]
  by_cases hds : d ∈ P.support
  · have h2 : P₀.coeff d = P.coeff d := by
      rw [hP₀, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' , if_pos (Finset.mem_filter.2 ⟨hds, hd⟩)]
    rw [← h2, hz]; simp
  · exact MvPolynomial.notMem_support_iff.1 hds

theorem coef (J : Finset ι) (P : MvPolynomial ι ℂ) (c : ℂ) (d₁ : ι →₀ ℕ)
    (h : ∀ b : ι → ℝ, (∀ x ∈ J, b x = 0) → MvPolynomial.eval (fun x => (b x : ℂ)) P = c * ∏ x, (b x : ℂ) ^ d₁ x) (d : ι →₀ ℕ)
    (hd : ∀ x ∈ J, d x = 0) : P.coeff d = if d₁ = d then c else 0 := by
  have := vanish J (P - MvPolynomial.monomial d₁ c) (fun b hb => by
    rw [map_sub, h b hb, MvPolynomial.eval_monomial, Finsupp.prod_pow, sub_self]) d hd
  rwa [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, sub_eq_zero] at this
end

def scaledPochhammer (w : ℂ) (j : ℕ) : ℂ := ∏ i ∈ Finset.range j, (w + 2 * i) / (2 * Real.pi)

theorem gam_scaledPochhammer {w : ℂ} (hw : 0 < w.re) (j : ℕ) : Gammaℝ (w + 2 * j) = Gammaℝ w * scaledPochhammer w j := by
  induction j with
  | zero => simp [scaledPochhammer]
  | succ j ih =>
    have h0 : w + 2 * j ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have e : w + 2 * ((j + 1 : ℕ) : ℂ) = (w + 2 * j) + 2 := by push_cast; ring
    rw [e, Gammaℝ_add_two h0, ih, scaledPochhammer, scaledPochhammer, Finset.prod_range_succ]
    ring

theorem scaledPochhammer_ne {w : ℂ} (hw : 0 < w.re) (j : ℕ) : scaledPochhammer w j ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero ?_ (by simp [Real.pi_ne_zero])
  intro h
  have := congrArg Complex.re h
  simp at this
  have hj : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem scaledPochhammer_zero {j : ℕ} (hj : j ≠ 0) : scaledPochhammer 0 j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pos_of_ne_zero hj)) (by simp)

theorem scaledPochhammer_diff (a : ℂ) (j : ℕ) : Differentiable ℂ fun s => scaledPochhammer (s + a) j := by
  induction j with
  | zero => simp [scaledPochhammer]
  | succ j ih =>
    have : (fun s => scaledPochhammer (s + a) (j + 1)) = fun s => scaledPochhammer (s + a) j * ((s + a + 2 * j) / (2 * Real.pi)) := by
      funext s; rw [scaledPochhammer, scaledPochhammer, Finset.prod_range_succ]
    rw [this]
    exact ih.mul (by fun_prop)

end GeneralLinearForms.GodementJacquet.LeadingTermNonvanishing₂
