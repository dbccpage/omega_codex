import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LeadingTerms.SingleMonomial

open Complex Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem tinv_dg_of_norm_eq_one (t : Fin n → ℝˣ) (h : ∀ i, ‖(t i).val‖ = 1) : transposeInverse₃ (dg t) = dg t := by
  apply Units.ext
  show (diagonal fun i => ((t i)⁻¹ : ℝˣ).val)ᵀ = diagonal fun i => (t i).val
  rw [diagonal_transpose]
  congr 1
  funext i
  have h1 : (t i).val * (t i).val = 1 := by
    have := h i
    rw [Real.norm_eq_abs] at this
    rw [← abs_mul_abs_self, this, one_mul]
  rw [Units.val_inv_eq_inv_val]
  exact inv_eq_of_mul_eq_one_left h1

theorem main : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_lcR → St_ext → St_gm → PolynomialGramSchmidt → OrthogonalPolynomialLastRowFree → St_lead → RealPrincipalSeriesLeadingTerm := by
  intro hwl hlcR hext hgm hgs1 hgs2 hlead n m c s₀ hm hmn hc p hp
  obtain ⟨hpV, P, hP⟩ := hp
  have hSg : HasDiagonalSignType (fun i => (c i).1) (fun o : GL (Fin n) ℝ => evM P o.val) := by
    intro t o ht ho
    have h1 : transposeInverse₃ (dg t * o) = dg t * o := by rw [((hwl ℝ n).1 _ _).1, tinv_dg_of_norm_eq_one t ht, ho]
    beta_reduce
    rw [← hP _ h1, ← hP o ho]
    exact (hext n c).2.2.1 p hpV t o ht ho
  obtain ⟨Q, hQ1, hQ2⟩ := hgs2 n (fun i => (c i).1) P (by
    beta_reduce
    rw [hc (n - 1) (by omega) (by omega)]
    exact Even.zero) hSg
  obtain ⟨V, e, P₀, hV⟩ := hgs1 n (n - m) (by omega)
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i : Fin n, |(s₀ + (c i).2).re|)
  have hN' : ∀ i : Fin n, 0 < (s₀ + (c i).2).re + 2 * N := by
    intro i
    have h1 := Finset.single_le_sum (f := fun i : Fin n => |(s₀ + (c i).2).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (s₀ + (c i).2).re
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    beta_reduce at h1
    linarith
  have hσ : ∀ i : Fin n, ∀ s : ℂ, (∑ i : Fin n, |(c i).2.re|) < s.re → 0 < (s + (c i).2).re := by
    intro i s hs
    have h1 := Finset.single_le_sum (f := fun i : Fin n => |(c i).2.re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (c i).2.re
    beta_reduce at h1
    rw [add_re]
    linarith
  have S : ∀ d : Q.support, _ := fun d => single hgm hlead m c s₀ hm hmn hc V e P₀ hV d.1
    (fun i => (hQ2 d.1 d.2 i).1) (fun i => (hQ2 d.1 d.2 i).2) N hN' _ hσ
  choose Ψ hΨ a ha H using S
  refine ⟨Q.support.card, fun r => Ψ (Q.support.equivFin.symm r),
    fun r s => Q.coeff (Q.support.equivFin.symm r).1 * a (Q.support.equivFin.symm r) s, ∑ i : Fin n, |(c i).2.re|,
    fun r => ⟨hΨ _, (ha _).const_mul _⟩, fun κ hκ => ?_⟩
  have hκ' := (hlcR.1 n κ).1 hκ
  choose E hE hE0 hEs using fun d => H d κ hκ'
  refine ⟨fun s => ∑ d, Q.coeff d.1 * E d s, Differentiable.fun_sum fun d _ => (hE d).const_mul _, ?_, fun s hs => ?_⟩
  · rw [hP κ hκ', ← hQ1 κ hκ', evM, MvPolynomial.eval_eq', ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hE0, Fintype.prod_prod_type]
  · rw [Equiv.sum_comp Q.support.equivFin.symm (fun d => Q.coeff d.1 * a d s *
      ZB volume (fun i => realQuasiCharacter₂ (c i)) (lt κ⁻¹ (Ψ d)) s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hEs d s hs]
    ring

end GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
