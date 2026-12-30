import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.BoundedDegreeDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.Inequality

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

theorem degreeBound_of_orbitCountBound (hC : OrbitCountBound) (hCa : OrthonormalBasisOfNormingFunctionals) (hM : MinpolyCoeffBounds) (hF : PointEvalNormNonincreasing) : DegreeLowerBound := by
  intro p _ CC _ _ _ _ _ S x F hP
  classical
  by_contra hno
  have hevK : ∀ P : MvPolynomial (Fin S.g) S.C', ev S P ∈ S.FF0 := by
    intro P
    have h1 : ev S P ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) := by
      unfold ev; rw [MvPolynomial.coe_eval₂Hom]
      exact MvPolynomial.eval₂_mem (s := Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y))
        (fun m _ => Subfield.subset_closure (Or.inl (P.coeff m).2))
        (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    show ev S P ∈ (S.FF0 : Set CC)
    rw [S.FF0_eq]; exact subset_closure h1
  let E := Subfield.closure ((S.FF0 : Set CC) ∪ {x})
  have hFE : ∀ z ∈ S.FF0, z ∈ E := fun z hz => Subfield.subset_closure (Or.inl hz)
  have hxE : x ∈ E := Subfield.subset_closure (Or.inr rfl)
  have hE1 : ∀ P, ev S P ∈ E := fun P => hFE _ (hevK P)
  have hCE : S.C' ≤ E := fun c hc => by simpa [ev] using hE1 (MvPolynomial.C ⟨c, hc⟩)
  have hyE : ∀ i, S.y i ∈ E := fun i => by simpa [ev] using hE1 (MvPolynomial.X i)
  have hn : 1 ≤ F.natDegree := by
    rcases Nat.eq_zero_or_pos F.natDegree with h | h
    · exfalso
      have h2 := hP.2.1
      rw [Polynomial.eq_one_of_monic_natDegree_zero hP.1 h] at h2
      simp at h2
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, F.natDegree = m + 1 := ⟨F.natDegree - 1, by omega⟩
  haveI := S.C'_algClosed
  haveI : PerfectField (subfieldResidueField₂ S.C') := perfectField_subfieldResidueField p S.C' (by
    rw [S.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hdep : ∀ bb : Fin (m + 1) → subfieldResidueField₂ E, ∃ Q : Fin (m + 1) → MvPolynomial (Fin S.g) (subfieldResidueField₂ S.C'),
      Q ≠ 0 ∧ ∑ i, residueEvalHom S hCE hyE (Q i) * bb i = 0 := by
    have hno' : ¬ ∃ b : Fin (m + 1) → CC, (∀ i, b i ∈ E) ∧ ResInd S b := by
      rw [← hm]; exact hno
    exact exists_ne_zero_sum_residueEvalHom_mul_eq_zero S hCE hyE (m + 1) hno'
  obtain ⟨c', hc'⟩ := hC (subfieldResidueField₂ S.C') (subfieldResidueField₂ E) S.g (residueEvalHom S hCE hyE) m (residueEvalHom_injective S hCE hyE) hdep
  obtain ⟨c, hc⟩ := hM p CC S x F hP
  obtain ⟨d, hd⟩ := exists_mul_add_pow_lt_succ_mul_succ_pow m S.g (c + c')
  have hfun := hF p CC S x F hP
  have hfd : FiniteDimensional S.C' (boundedMonomialSpan S x F.natDegree d) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  obtain ⟨b, hb1, hb2⟩ := hCa CC S.C' (boundedMonomialSpan S x F.natDegree d) hfd
    (V_func S x F.natDegree d hn E hE1 hxE hfun)
  have hN := V_finrank S x F hP d hevK
  have hbE : ∀ j, b j ∈ E := fun j => (exists_poly_of_mem_boundedMonomialSpan S x _ d hn E hE1 hxE _ (hb1 j).1).1
  let β : Fin (Module.finrank S.C' (boundedMonomialSpan S x F.natDegree d)) → subfieldIntegers₂ E :=
    fun j => ⟨⟨b j, hbE j⟩, (hb1 j).2.le⟩
  have hind : ∀ a : Fin (Module.finrank S.C' (boundedMonomialSpan S x F.natDegree d)) → subfieldResidueField₂ S.C',
      ∑ j, residueEvalHom S hCE hyE (MvPolynomial.C (a j)) * Ideal.Quotient.mk _ (β j) = 0 → a = 0 := by
    intro a ha
    have hα : ∀ j, ∃ α : subfieldIntegers₂ S.C', Ideal.Quotient.mk _ α = a j :=
      fun j => Ideal.Quotient.mk_surjective _
    choose α hα using hα
    have e1 : ∑ j, residueEvalHom S hCE hyE (MvPolynomial.C (a j)) * Ideal.Quotient.mk _ (β j) =
        Ideal.Quotient.mk _ (∑ j, subfieldIntegersInclusion hCE (α j) * β j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hk : residueFieldInducedMap hCE (Ideal.Quotient.mk _ (α j)) = Ideal.Quotient.mk _ (subfieldIntegersInclusion hCE (α j)) :=
        Ideal.quotientMap_mk
      rw [map_mul, ← hα, residueEvalHom, MvPolynomial.eval₂Hom_C, hk]
    rw [e1, mk_subfieldMaxIdeal_eq_zero] at ha
    have e2 : ((((∑ j, subfieldIntegersInclusion hCE (α j) * β j : subfieldIntegers₂ E)) : E) : CC) =
        ∑ j, ((α j : S.C') : CC) * b j := by
      change integersCoeHom E _ = _
      rw [map_sum]; simp only [map_mul]; rfl
    rw [e2] at ha
    funext j
    rw [← hα, Pi.zero_apply, mk_subfieldMaxIdeal_eq_zero]
    exact (hb2 (fun j => (α j : S.C')) j).trans_lt ha
  have hwd : ∀ j, HasDegreeAtMost (residueEvalHom S hCE hyE) (d + c) (Ideal.Quotient.mk _ (β j)) := by
    intro j
    obtain ⟨-, Z, hZ1, hZ2, hZ3⟩ := exists_poly_of_mem_boundedMonomialSpan S x _ d hn E hE1 hxE _ (hb1 j).1
    obtain ⟨χ, hW, -, hdvd, hχ1, -⟩ := hc d Z hZ2 hZ1
    refine hasDegreeAtMost_residue_of_root S hCE hyE (d + c) χ hW (fun k => ?_) (β j) ?_
    · have h := hχ1 k; rwa [← hZ3, (hb1 j).2, one_pow] at h
    · show χ.eval₂ (ev S) (b j) = 0
      obtain ⟨G, hG⟩ := hdvd
      rw [hZ3, ← Polynomial.eval₂_comp, hG, Polynomial.eval₂_mul, hP.2.1, zero_mul]
  have hle := hc' (d + c) _ (fun j => Ideal.Quotient.mk _ (β j)) hind hwd
  rw [hN, hm, add_assoc] at hle
  exact absurd hle (not_le.mpr hd)

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
