import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Trace.Basic

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial IntermediateField

theorem exists_mvPolynomial_eq_trace (h : WeightedDegreeRules) {k L : Type} [Field k] [Field L] {g : ℕ}
    [Algebra (FractionRing (MvPolynomial (Fin g) k)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin g) k)) L]
    [Algebra (MvPolynomial (Fin g) k) L]
    [IsScalarTower (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)) L]
    (m : ℕ) (w : L) (hw : HasDegreeAtMost (algebraMap (MvPolynomial (Fin g) k) L) m w) :
    ∃ P : MvPolynomial (Fin g) k, DegLe m P ∧
      algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)) P =
        Algebra.trace (FractionRing (MvPolynomial (Fin g) k)) L w := by
  have hinj0 : Function.Injective (algebraMap (MvPolynomial (Fin g) k)
      (FractionRing (MvPolynomial (Fin g) k))) := IsFractionRing.injective _ _
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin g) k) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin g) k)
      (FractionRing (MvPolynomial (Fin g) k)) L]
    exact (algebraMap (FractionRing (MvPolynomial (Fin g) k)) L).injective.comp hinj0
  have hint : IsIntegral (MvPolynomial (Fin g) k) w := by
    obtain ⟨χ, hW, hev⟩ := hw
    exact ⟨χ, hW.1, hev⟩
  have hmp := minpoly.isIntegrallyClosed_eq_field_fractions'
    (FractionRing (MvPolynomial (Fin g) k)) hint
  have hmin : ∀ q : Polynomial (MvPolynomial (Fin g) k), q ≠ 0 →
      q.eval₂ (algebraMap (MvPolynomial (Fin g) k) L) w = 0 →
      (minpoly (MvPolynomial (Fin g) k) w).natDegree ≤ q.natDegree := by
    intro q hq hq0
    have hle := minpoly.degree_le_of_ne_zero (FractionRing (MvPolynomial (Fin g) k)) w
      ((Polynomial.map_ne_zero_iff hinj0).2 hq)
      (by rw [aeval_map_algebraMap, aeval_def]; exact hq0)
    rw [hmp, degree_map_eq_of_injective hinj0, degree_map_eq_of_injective hinj0] at hle
    exact natDegree_le_natDegree hle
  have hW6 := (h k L g _ hinj).2.2.2.2.2 m w (minpoly (MvPolynomial (Fin g) k) w) hw
    (minpoly.monic hint) (by rw [← aeval_def]; exact minpoly.aeval _ w) hmin
  have hpos := minpoly.natDegree_pos hint
  refine ⟨(Module.finrank (FractionRing (MvPolynomial (Fin g) k))⟮w⟯ L :
      MvPolynomial (Fin g) k) * -(minpoly (MvPolynomial (Fin g) k) w).nextCoeff, ?_, ?_⟩
  · intro i
    rw [← map_natCast MvPolynomial.C]
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_neg, nextCoeff_of_natDegree_pos hpos]
    have := hW6.2 ((minpoly (MvPolynomial (Fin g) k) w).natDegree - 1) i
    rw [Nat.sub_sub_self hpos] at this
    simpa using this
  · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hmp, nextCoeff_map hinj0, map_mul, map_neg,
      map_natCast]

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
