import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.Rational
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem gh_A1 {n : ℕ} (K : Subfield CC) (t : Fin (n + 1) → CC) (h : isGaussFamilyOver K t) :
    isGaussElementOver (Subfield.closure ((K : Set CC) ∪ Set.range (Fin.tail t))) (t 0) := by
  classical
  intro Q hQ
  set s := Fin.tail t
  have hs : isGaussFamilyOver K s := isGaussFamilyOver_comp_of_injective h Fin.succ (Fin.succ_injective _)
  have hmem : ∀ i, Q.coeff i ∈ gh_Rat K s := fun i => gh_closure_le_Rat K s (hQ i)
  set N := Q.natDegree + 1
  obtain ⟨d, hdK, hd0, ha⟩ := gh_common K s ((Finset.range N).image Q.coeff) (by
    intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hmem i)
  have ha' : ∀ i, ∃ a : MvPolynomial (Fin n) CC, hasCoeffsInSubfield K a ∧
      Q.coeff i * MvPolynomial.eval s d = MvPolynomial.eval s a := by
    intro i
    by_cases hi : i < N
    · exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
    · refine ⟨0, gaussFamilies_lemma7 K, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  choose a haK hae using ha'
  set Pol : Polynomial (MvPolynomial (Fin n) CC) := ∑ i ∈ Finset.range N, Polynomial.monomial i (a i)
  have hPc : ∀ i, Pol.coeff i = if i < N then a i else 0 := fun i => by
    simp only [Pol, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]
  set P := (MvPolynomial.finSuccEquiv CC n).symm Pol
  have hPP : MvPolynomial.finSuccEquiv CC n P = Pol := AlgEquiv.apply_symm_apply _ _
  have hPcoeff : ∀ m : Fin (n + 1) →₀ ℕ, P.coeff m = (Pol.coeff (m 0)).coeff (Finsupp.tail m) := by
    intro m
    rw [← hPP, CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
  have hPK : hasCoeffsInSubfield K P := fun m => by
    rw [hPcoeff, hPc]; split_ifs
    · exact haK _ _
    · simp
  have hev : MvPolynomial.eval t P = Q.eval (t 0) * MvPolynomial.eval s d := by
    have e1 := MvPolynomial.eval_eq_eval_mv_eval' s (t 0) P
    rw [Fin.cons_self_tail] at e1
    rw [e1, hPP]
    have e2 : Polynomial.map (MvPolynomial.eval s) Pol = Q * Polynomial.C (MvPolynomial.eval s d) := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_mul_C, hPc]
      split_ifs with hi
      · exact (hae i).symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [e2, Polynomial.eval_mul, Polynomial.eval_C]
  have hgn : mvPolynomialGaussNorm₂ P = polynomialGaussNorm Q * ‖MvPolynomial.eval s d‖ := by
    apply le_antisymm
    · refine mvPolynomialGaussNorm_le_of_coeff_le P fun m => ?_
      rw [hPcoeff, hPc]; split_ifs
      · refine (norm_coeff_le_mvPolynomialGaussNorm₃ _ _).trans ?_
        rw [← hs _ (haK _), ← hae, norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_coeff_le_polynomialGaussNorm Q _) (norm_nonneg _)
      · rw [CompatibilityTheory.MvPolynomial.coeff_zero, norm_zero]
        exact mul_nonneg (polynomialGaussNorm_nonneg Q) (norm_nonneg _)
    · obtain ⟨i0, hi0⟩ := exists_norm_coeff_eq_polynomial_gaussNorm Q
      by_cases hc : Q.coeff i0 = 0
      · rw [← hi0, hc, norm_zero, zero_mul]; exact mvPolynomialGaussNorm_nonneg₂ P
      have hi0N : i0 < N := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc)
      obtain ⟨m0, hm0⟩ := exists_norm_coeff_eq_mvPolynomial_gaussNorm (a i0)
      have hc0 : P.coeff (Finsupp.cons i0 m0) = (a i0).coeff m0 := by
        rw [hPcoeff, Finsupp.cons_zero, Finsupp.tail_cons, hPc, if_pos hi0N]
      rw [← hi0, ← norm_mul, hae, hs _ (haK _), ← hm0, ← hc0]
      exact norm_coeff_le_mvPolynomialGaussNorm₃ P _
  have hmain := h P hPK
  rw [hev, hgn, norm_mul] at hmain
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hd0) hmain

theorem isGaussElementOver_zero_of_isGaussFamilyOver {n : ℕ} (K : Subfield CC) (t : Fin (n + 1) → CC) (h : isGaussFamilyOver K t) :
    isGaussElementOver (Subfield.closure ((K : Set CC) ∪ Set.range (Fin.tail t))).topologicalClosure (t 0) :=
  isGaussElementOver_topologicalClosure (gh_A1 K t h)

end AbsoluteGrothendieck.W71.GaussFamilies
