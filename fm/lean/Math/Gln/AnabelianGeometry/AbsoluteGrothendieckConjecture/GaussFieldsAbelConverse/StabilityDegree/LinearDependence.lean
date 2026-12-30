import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.ResidueEmbedding

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

abbrev integersCoeHom (E : Subfield CC) : subfieldIntegers₂ E →+* CC := E.subtype.comp (subfieldIntegers₂ E).subtype

theorem exists_ne_zero_sum_residueEvalHom_mul_eq_zero (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E)
    (hyE : ∀ i, S.y i ∈ E) (n : ℕ)
    (hno : ¬ ∃ b : Fin n → CC, (∀ i, b i ∈ E) ∧ ResInd S b) (bb : Fin n → subfieldResidueField₂ E) :
    ∃ Q : Fin n → MvPolynomial (Fin S.g) (subfieldResidueField₂ S.C'), Q ≠ 0 ∧
      ∑ i, residueEvalHom S hCE hyE (Q i) * bb i = 0 := by
  have hβ : ∀ i, ∃ β : subfieldIntegers₂ E, Ideal.Quotient.mk _ β = bb i :=
    fun i => Ideal.Quotient.mk_surjective (bb i)
  choose β hβ using hβ
  have hR : ¬ ResInd S (fun i => integersCoeHom E (β i)) := fun h => hno ⟨_, fun i => (β i : E).2, h⟩
  unfold ResInd at hR
  push Not at hR
  obtain ⟨P, hP1, hPs, i0, hi0⟩ := hR (fun i => O_norm (β i))
  have hl : ∀ i, ∃ P', integralPolyInclusion S P' = P i := fun i => exists_integralPolyInclusion_eq S (P i) (hP1 i)
  choose P' hP' using hl
  refine ⟨fun i => integralPolyReduction S (P' i), fun h => ?_, ?_⟩
  · have h0 : integralPolyReduction S (P' i0) = 0 := congrFun h i0
    rw [integralPolyReduction_eq_zero_iff, hP'] at h0
    exact absurd h0 (not_lt.mpr hi0)
  · have e1 : ∑ i, residueEvalHom S hCE hyE (integralPolyReduction S (P' i)) * bb i =
        Ideal.Quotient.mk _ (∑ i, integralEvalHom S hCE hyE (P' i) * β i) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, residueEvalHom_integralPolyReduction, hβ]
    show ∑ i, residueEvalHom S hCE hyE (integralPolyReduction S (P' i)) * bb i = 0
    rw [e1, mk_subfieldMaxIdeal_eq_zero]
    have e : ((((∑ i, integralEvalHom S hCE hyE (P' i) * β i : subfieldIntegers₂ E)) : E) : CC) =
        ∑ i, ev S (P i) * integersCoeHom E (β i) := by
      change integersCoeHom E (∑ i, integralEvalHom S hCE hyE (P' i) * β i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hP', ← coe_integralEvalHom S hCE hyE]; rfl
    rw [e]; exact hPs

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
