import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.CharacterDifference
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)
variable (q : W6 Q.x.K n r j) (ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K)) (x : PP r Q.x.K)

include hr hj in
theorem phase :
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) (Tm Q hr hj (x, (q, ζ))).2.1 (Tm Q hr hj (x, (q, ζ))).2.2.1
      (Tm Q hr hj (x, (q, ζ))).2.2.2.1.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.2)) *
      Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.2) =
    (Q.D.ψ (-(∑ i, x.1 i * ζ.1 i) + ∑ i, x.2 i * ζ.2 i) : ℂ) *
      (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2)) := by
  have S1 : (∑ i : Fin n, ∑ c : Fin n, if (i : ℕ) + 1 = c then Q.factoredUnipotentSection n r (j - 1) (Tm Q hr hj (x, (q, ζ))).2.1
      (Tm Q hr hj (x, (q, ζ))).2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.2 i c else 0) =
      (∑ i : Fin n, ∑ c : Fin n, if (i : ℕ) + 1 = c then Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 i c else 0) +
      (if j < n then v1 n r j x (a0 Q (q, ζ)) j + mm n r j (2 * Q.dv) x (a0 Q (q, ζ)) j else 0) := by
    rw [← sum_superdiagonal_ite_eq (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : (i : ℕ) + 1 = c
    · rw [if_pos h, if_pos h, if_pos h]; exact first_section_superdiag_pred_eq_add Q hr hj q ζ x i c h
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  have S2 : (∑ i : Fin n, ∑ c : Fin n, if (i : ℕ) + 1 = c then Q.factoredUnipotentSection n r (j - 1) 0 0
      (Tm Q hr hj (x, (q, ζ))).2.2.2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.2 i c else 0) =
      (∑ i : Fin n, ∑ c : Fin n, if (i : ℕ) + 1 = c then Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 i c else 0) +
      (if j < n then (if n - r ≤ j then v2 n r j x (a0 Q (q, ζ)) j + mm n r j (2 * Q.dv) x (a0 Q (q, ζ)) j else 0)
        else 0) := by
    rw [← sum_superdiagonal_ite_eq (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : (i : ℕ) + 1 = c
    · rw [if_pos h, if_pos h, if_pos h]; exact second_section_superdiag_pred_eq_add Q hr hj q ζ x i c h
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  have hv1 : v1 n r j x (a0 Q (q, ζ)) j = ∑ i, x.1 i * ζ.1 i := by
    unfold v1
    simp only [flatFirstColumnEntry_eq_ite Q q ζ, if_true]
    exact sum_extend_mul_extend Q (by omega) _ _
  have hv2 : v2 n r j x (a0 Q (q, ζ)) j = ∑ i, x.2 i * ζ.2 i := by
    unfold v2
    simp only [flatSecondColumnEntry_eq_ite Q q ζ, if_true]
    exact sum_extend_mul_extend Q (by omega) _ _
  unfold QS.splitOrbitalSuperdiagonalCharacter
  rw [S1, S2]
  simp only [conj_psi, psi_mul]
  congr 2
  by_cases hjn : j < n
  · rw [if_pos hjn, if_pos hjn]
    by_cases hnr : n - r ≤ j
    · rw [if_pos hnr, hv1, hv2]; ring
    · rw [if_neg hnr]
      have hm : mm n r j (2 * Q.dv) x (a0 Q (q, ζ)) j = -v2 n r j x (a0 Q (q, ζ)) j := by
        unfold mm; rw [if_pos (by omega)]
      rw [hm, hv1, hv2]; ring
  · rw [if_neg hjn, if_neg hjn]
    have hr0 : r = 0 := by omega
    subst hr0
    simp

end ArtinGaloisProofs.TriangularShearMeasure
