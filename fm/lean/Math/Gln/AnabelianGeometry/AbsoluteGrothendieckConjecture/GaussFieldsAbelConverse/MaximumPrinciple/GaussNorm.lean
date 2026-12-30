import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.InfiniteResidueField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type*} [NormedField CC] [IsUltrametricDist CC] (C' : Subfield CC) {g : ℕ}

theorem norm_coe_coeff_le_mvPolynomialGaussNorm (P : MvPolynomial (Fin g) C') (m : Fin g →₀ ℕ) :
    ‖((P.coeff m : C') : CC)‖ ≤ mvPolynomialGaussNorm P := by
  by_cases hm : m ∈ P.support
  · unfold mvPolynomialGaussNorm
    exact_mod_cast Finset.le_sup (f := fun m => ‖((P.coeff m : C') : CC)‖₊) hm
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm]
    simp only [ZeroMemClass.coe_zero, norm_zero]
    unfold mvPolynomialGaussNorm; exact NNReal.coe_nonneg _

theorem norm_eval_le_gaussNorm (P : MvPolynomial (Fin g) C') (η : Fin g → C') (hη : ∀ i, ‖(η i : CC)‖ ≤ 1) :
    ‖((MvPolynomial.eval η P : C') : CC)‖ ≤ mvPolynomialGaussNorm P := by
  have h0 : 0 ≤ mvPolynomialGaussNorm P := by unfold mvPolynomialGaussNorm; exact NNReal.coe_nonneg _
  change ‖MvPolynomial.eval η P‖ ≤ _
  rw [CompatibilityTheory.MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 (fun m _ => ?_)
  rw [norm_mul]
  have hp : ‖∏ i ∈ m.support, η i ^ m i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
      (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hη i))
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans (norm_coe_coeff_le_mvPolynomialGaussNorm C' P m)

theorem exists_norm_eval_eq_gaussNorm [IsAlgClosed C'] (P : MvPolynomial (Fin g) C') :
    ∃ η : Fin g → C', (∀ i, ‖(η i : CC)‖ ≤ 1) ∧
      ‖((MvPolynomial.eval η P : C') : CC)‖ = mvPolynomialGaussNorm P := by
  by_cases hP : P = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    subst hP; simp [mvPolynomialGaussNorm]
  obtain ⟨m0, hm0, hsup⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.2 hP) (fun m => ‖((P.coeff m : C') : CC)‖₊)
  set c := P.coeff m0
  have hc : c ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm0
  have hc0 : 0 < ‖(c : CC)‖ := norm_pos_iff.2 (by exact_mod_cast hc)
  have hgn : mvPolynomialGaussNorm P = ‖(c : CC)‖ := by unfold mvPolynomialGaussNorm; rw [hsup]; rfl
  set Q := MvPolynomial.C c⁻¹ * P
  have hQn : ∀ m, ‖((Q.coeff m : C') : CC)‖ ≤ 1 := fun m => by
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, Subfield.coe_mul, norm_mul, Subfield.coe_inv, norm_inv,
      inv_mul_le_one₀ hc0, ← hgn]
    exact norm_coe_coeff_le_mvPolynomialGaussNorm C' P m
  obtain ⟨QO, hQO⟩ : Q ∈ Set.range (MvPolynomial.map (normLeOneSubring₂ C').subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.1 ha
    exact ⟨⟨Q.coeff m, hQn m⟩, rfl⟩
  letI := Ideal.Quotient.field (normLtOneIdeal C')
  haveI := infinite_quotient_normLtOneIdeal C'
  set π := Ideal.Quotient.mk (normLtOneIdeal C')
  have hQk : MvPolynomial.map π QO ≠ 0 := by
    intro h0
    have h1 : (MvPolynomial.map π QO).coeff m0 = 0 := by rw [h0]; rfl
    have h2 : QO.coeff m0 = 1 := by
      apply Subtype.ext
      have := congrArg (fun R => MvPolynomial.coeff m0 R) hQO
      simp only [CompatibilityTheory.MvPolynomial.coeff_map] at this
      have h3 : ((QO.coeff m0 : normLeOneSubring₂ C') : C') = Q.coeff m0 := this
      rw [h3, CompatibilityTheory.MvPolynomial.coeff_C_mul]
      exact inv_mul_cancel₀ hc
    rw [CompatibilityTheory.MvPolynomial.coeff_map, h2, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨ηk, hηk⟩ : ∃ ηk : Fin g → normLeOneSubring₂ C' ⧸ normLtOneIdeal C', MvPolynomial.eval ηk (MvPolynomial.map π QO) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hQk (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  choose ηO hηO using fun i => Ideal.Quotient.mk_surjective (I := normLtOneIdeal C') (ηk i)
  have hev : π (MvPolynomial.eval ηO QO) = MvPolynomial.eval ηk (MvPolynomial.map π QO) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left]
    congr 1
    funext i; exact hηO i
  have hnm : MvPolynomial.eval ηO QO ∉ normLtOneIdeal C' := fun hm =>
    hηk (by rw [← hev]; exact Ideal.Quotient.eq_zero_iff_mem.2 hm)
  have h1 := norm_of_not_mem C' _ hnm
  refine ⟨fun i => (ηO i : C'), fun i => (ηO i).2, ?_⟩
  have hQe : MvPolynomial.eval (fun i => (ηO i : C')) Q = ((MvPolynomial.eval ηO QO : normLeOneSubring₂ C') : C') := by
    rw [← hQO, MvPolynomial.eval_map]
    change _ = (normLeOneSubring₂ C').subtype (MvPolynomial.eval ηO QO)
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hQP : MvPolynomial.eval (fun i => (ηO i : C')) Q = c⁻¹ * MvPolynomial.eval (fun i => (ηO i : C')) P := by
    simp only [Q, map_mul, MvPolynomial.eval_C]
  rw [← hQe, hQP, Subfield.coe_mul, norm_mul, Subfield.coe_inv, norm_inv] at h1
  rw [hgn]
  exact ((inv_mul_eq_one₀ hc0.ne').1 h1).symm

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
