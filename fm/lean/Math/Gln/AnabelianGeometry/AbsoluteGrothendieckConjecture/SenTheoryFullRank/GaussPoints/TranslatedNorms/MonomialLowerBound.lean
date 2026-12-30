import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.Polynomials

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def evalAtYSU : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S) →+* polydiscPolyRing S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (closedGaussVariableField S).subtype)
    (Sum.elim (fun i => MvPolynomial.C (S.y (Fin.castAdd S.m2 i))) MvPolynomial.X)

def sizeRadiusWeight : Fin S.d ⊕ Fin S.g → ℝ :=
  Sum.elim (fun i => ‖S.y (Fin.castAdd S.m2 i)‖) S.rad

def leftExponent (m : Fin S.d ⊕ Fin S.g →₀ ℕ) : Fin S.d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m (Sum.inl i)

def rightExponent (m : Fin S.d ⊕ Fin S.g →₀ ℕ) : Fin S.g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => m (Sum.inr k)

theorem eq_of_leftExponent_eq_of_rightExponent_eq {m m' : Fin S.d ⊕ Fin S.g →₀ ℕ} (h1 : leftExponent S m = leftExponent S m')
    (h2 : rightExponent S m = rightExponent S m') : m = m' := by
  ext x
  rcases x with i | k
  · simpa [leftExponent] using congrArg (fun F : Fin S.d →₀ ℕ => F i) h1
  · simpa [rightExponent] using congrArg (fun F : Fin S.g →₀ ℕ => F k) h2

theorem evalAtYSU_monomial (m : Fin S.d ⊕ Fin S.g →₀ ℕ) (c : closedGaussVariableField S) :
    evalAtYSU S (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (rightExponent S m)
        ((c : Cp) * ∏ i : Fin S.d, S.y (Fin.castAdd S.m2 i) ^ (leftExponent S m i)) := by
  classical
  rw [evalAtYSU, MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_comp, Function.comp_apply]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [leftExponent, rightExponent, Finsupp.coe_equivFunOnFinite_symm, MvPolynomial.C_mul,
    map_prod, map_pow, Subfield.coe_subtype]
  ring

theorem coeff_evalAtYSU_eq_sum_filter (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) (t : Fin S.g →₀ ℕ) :
    MvPolynomial.coeff t (evalAtYSU S A) =
      ∑ m ∈ A.support.filter (fun m => rightExponent S m = t),
        ((A.coeff m : closedGaussVariableField S) : Cp) *
          ∏ i : Fin S.d, S.y (Fin.castAdd S.m2 i) ^ (leftExponent S m i) := by
  conv_lhs => rw [CompatibilityTheory.MvPolynomial.as_sum A]
  rw [map_sum, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [evalAtYSU_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_filter]

def partialCoeffPoly (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) (t : Fin S.g →₀ ℕ) :
    MvPolynomial (Fin S.d) Cp :=
  ∑ m ∈ A.support.filter (fun m => rightExponent S m = t),
    MvPolynomial.monomial (leftExponent S m) ((A.coeff m : closedGaussVariableField S) : Cp)

theorem eval_partialCoeffPoly_eq_coeff_evalAtYSU (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) (t : Fin S.g →₀ ℕ) :
    MvPolynomial.eval (fun i => S.y (Fin.castAdd S.m2 i)) (partialCoeffPoly S A t) =
      MvPolynomial.coeff t (evalAtYSU S A) := by
  rw [coeff_evalAtYSU_eq_sum_filter, partialCoeffPoly, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem partialCoeffPoly_coeff (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) (t : Fin S.g →₀ ℕ)
    (I : Fin S.d →₀ ℕ) :
    (partialCoeffPoly S A t).coeff I = ∑ m ∈ A.support.filter (fun m => rightExponent S m = t),
      if leftExponent S m = I then ((A.coeff m : closedGaussVariableField S) : Cp) else 0 := by
  rw [partialCoeffPoly, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]

theorem partialCoeffPoly_mem (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S)) (t : Fin S.g →₀ ℕ)
    (I : Fin S.d →₀ ℕ) : (partialCoeffPoly S A t).coeff I ∈ closedGaussVariableField S := by
  rw [partialCoeffPoly_coeff]
  refine sum_mem fun m _ => ?_
  split_ifs
  · exact (A.coeff m).2
  · exact zero_mem _

theorem partialCoeffPoly_coeff_self (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S))
    (n : Fin S.d ⊕ Fin S.g →₀ ℕ) :
    (partialCoeffPoly S A (rightExponent S n)).coeff (leftExponent S n) = ((A.coeff n : closedGaussVariableField S) : Cp) := by
  rw [partialCoeffPoly_coeff]
  by_cases hn : n ∈ A.support
  · rw [Finset.sum_eq_single n]
    · rw [if_pos rfl]
    · intro m hm hne
      rw [if_neg]
      intro h
      exact hne (eq_of_leftExponent_eq_of_rightExponent_eq S h (Finset.mem_filter.1 hm).2)
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hn, rfl⟩ :
        n ∈ A.support.filter (fun m => rightExponent S m = rightExponent S n)) h
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hn, ZeroMemClass.coe_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    intro h
    have := eq_of_leftExponent_eq_of_rightExponent_eq S h (Finset.mem_filter.1 hm).2
    exact hn (this ▸ (Finset.mem_filter.1 hm).1)

theorem norm_coeff_mul_le_polydiscPolyGauss₂ (A : MvPolynomial (Fin S.d ⊕ Fin S.g) (closedGaussVariableField S))
    (n : Fin S.d ⊕ Fin S.g →₀ ℕ) :
    ‖((A.coeff n : closedGaussVariableField S) : Cp)‖ * ∏ i, sizeRadiusWeight S i ^ n i ≤ polydiscPolyGauss S (evalAtYSU S A) := by
  have h1 := norm_coeff_mul_le_polydiscPolyGauss S (evalAtYSU S A) (rightExponent S n)
  have h2 := monomialNormFormula_C1 S (partialCoeffPoly S A (rightExponent S n)) (partialCoeffPoly_mem S A _)
  rw [eval_partialCoeffPoly_eq_coeff_evalAtYSU] at h2
  have hbdd : BddAbove (Set.range fun I : Fin S.d →₀ ℕ =>
      ‖(partialCoeffPoly S A (rightExponent S n)).coeff I‖ * ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (I i)) :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.bddAbove_range_of_eq_zero_off_finset _ (partialCoeffPoly S A (rightExponent S n)).support
      (fun I => mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _))
      fun I hI => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero, zero_mul]
  have h3 : ‖((A.coeff n : closedGaussVariableField S) : Cp)‖ *
      ∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (leftExponent S n i) ≤
        ‖MvPolynomial.coeff (rightExponent S n) (evalAtYSU S A)‖ := by
    rw [h2, ← partialCoeffPoly_coeff_self S A n]
    exact le_ciSup hbdd (leftExponent S n)
  have hprod : ∏ i, sizeRadiusWeight S i ^ n i =
      (∏ i, ‖S.y (Fin.castAdd S.m2 i)‖ ^ (leftExponent S n i)) *
        (rightExponent S n).prod (S.rad · ^ ·) := by
    rw [Fintype.prod_sum_type, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [sizeRadiusWeight, leftExponent, rightExponent]
  rw [hprod, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h3
    (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) (rightExponent S n)).le).trans h1

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
