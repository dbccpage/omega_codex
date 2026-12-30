import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.NormingFunctional

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem linearIndependent_boundedDegree_family (S : gaussFieldSetting p CC) (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C'))
    (hP : Pres S x F) (d : ℕ) (hevK : ∀ P, ev S P ∈ S.FF0) :
    LinearIndependent S.C' (boundedMonomialValue S x F.natDegree d) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc t0
  let T : Polynomial (MvPolynomial (Fin S.g) S.C') :=
    ∑ t, Polynomial.monomial (t.1 : ℕ) (MvPolynomial.monomial (boundedExponentVector t.2) (c t))
  have hTx : T.eval₂ (ev S) x = 0 := by
    rw [Polynomial.eval₂_finset_sum, ← hc]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [boundedMonomialValue, boundedMonomialPoly, Polynomial.eval₂_monomial, Algebra.smul_def,
      Subfield.algebraMap_ofSubfield]
    rw [show MvPolynomial.monomial (boundedExponentVector t.2) (c t) =
      MvPolynomial.C (c t) * MvPolynomial.monomial (boundedExponentVector t.2) 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one], map_mul]
    simp [ev, mul_assoc]
  have hTdeg : T.natDegree < F.natDegree := by
    have : T.natDegree ≤ F.natDegree - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ fun t _ =>
        (Polynomial.natDegree_monomial_le _).trans (by have := t.1.2; omega)
    have := t0.1.2
    omega
  have hq : T.map (ev S) = 0 := by
    by_contra hne
    have h1 := hP.2.2 (T.map (ev S)) hne (fun k => by rw [Polynomial.coeff_map]; exact hevK _)
      (by rw [Polynomial.eval_map]; exact hTx)
    have h2 : (T.map (ev S)).natDegree ≤ T.natDegree := Polynomial.natDegree_map_le
    omega
  have hcoef : ‖ev S (T.coeff t0.1)‖ = 0 := by
    have h := congrArg (fun q => q.coeff (t0.1 : ℕ)) hq
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h
    rw [h, norm_zero]
  have h1 := norm_coeff_le_norm_ev S (T.coeff t0.1) (boundedExponentVector t0.2)
  rw [hcoef] at h1
  have h2 : (T.coeff t0.1).coeff (boundedExponentVector t0.2) = c t0 := by
    simp only [T, Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single t0]
    · simp
    · intro t _ ht
      split_ifs with h
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hs
        exact ht (Prod.ext (Fin.ext h) (boundedExponentVector_injective hs))
      · simp
    · simp
  rw [h2] at h1
  exact_mod_cast norm_le_zero_iff.mp h1

theorem V_finrank (S : gaussFieldSetting p CC) (x : CC) (F : Polynomial (MvPolynomial (Fin S.g) S.C'))
    (hP : Pres S x F) (d : ℕ) (hevK : ∀ P, ev S P ∈ S.FF0) :
    Module.finrank S.C' (boundedMonomialSpan S x F.natDegree d) = F.natDegree * (d + 1) ^ S.g := by
  rw [boundedMonomialSpan, finrank_span_eq_card (linearIndependent_boundedDegree_family S x F hP d hevK)]
  simp

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
