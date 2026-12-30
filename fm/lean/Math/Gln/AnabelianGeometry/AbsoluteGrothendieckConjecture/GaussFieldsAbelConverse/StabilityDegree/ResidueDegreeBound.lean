import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.LinearDependence

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem hasDegreeAtMost_residue_of_root (S : gaussFieldSetting p CC) {E : Subfield CC} (hCE : S.C' ≤ E)
    (hyE : ∀ i, S.y i ∈ E) (e : ℕ) (χ : Polynomial (MvPolynomial (Fin S.g) S.C'))
    (hW : IsMonicWeightedDegreeLe e χ) (hχ1 : ∀ j, ‖ev S (χ.coeff j)‖ ≤ 1) (β : subfieldIntegers₂ E)
    (hz : χ.eval₂ (ev S) (integersCoeHom E β) = 0) :
    HasDegreeAtMost (residueEvalHom S hCE hyE) e (Ideal.Quotient.mk _ β) := by
  have hl : χ ∈ (Polynomial.mapRingHom (integralPolyInclusion S)).range := by
    rw [Polynomial.mem_map_range]
    intro j; exact RingHom.mem_range.mpr (exists_integralPolyInclusion_eq S _ (hχ1 j))
  obtain ⟨χ', hχ'⟩ := RingHom.mem_range.mp hl
  have hχ'' : χ'.map (integralPolyInclusion S) = χ := hχ'
  have hinj : Function.Injective (integralPolyInclusion S) := MvPolynomial.map_injective _ Subtype.val_injective
  have hm' : χ'.Monic := Polynomial.monic_of_injective hinj (by rw [hχ'']; exact hW.1)
  refine ⟨χ'.map (integralPolyReduction S), ⟨hm'.map _, fun j => ?_⟩, ?_⟩
  · intro i
    rw [hm'.natDegree_map, Polynomial.coeff_map]
    have hb := hW.2 j i
    rw [← hχ'', Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.coeff_map] at hb
    rw [MvPolynomial.degreeOf_le_iff] at hb ⊢
    intro m hm
    apply hb m
    rw [MvPolynomial.support_map_of_injective _ Subtype.val_injective]
    exact MvPolynomial.support_map_subset _ _ hm
  · rw [Polynomial.eval₂_map]
    have hc : (residueEvalHom S hCE hyE).comp (integralPolyReduction S) =
        (Ideal.Quotient.mk (subfieldMaxIdeal E)).comp (integralEvalHom S hCE hyE) :=
      RingHom.ext fun P => residueEvalHom_integralPolyReduction S hCE hyE P
    rw [hc, ← Polynomial.hom_eval₂, mk_subfieldMaxIdeal_eq_zero]
    have hc1 : (integersCoeHom E).comp (integralEvalHom S hCE hyE) = (ev S).comp (integralPolyInclusion S) :=
      RingHom.ext fun P => coe_integralEvalHom S hCE hyE P
    have h0 : (((χ'.eval₂ (integralEvalHom S hCE hyE) β : subfieldIntegers₂ E) : E) : CC) = 0 := by
      change integersCoeHom E (χ'.eval₂ (integralEvalHom S hCE hyE) β) = 0
      rw [Polynomial.hom_eval₂, hc1, ← Polynomial.eval₂_map, hχ'']
      exact hz
    rw [h0, norm_zero]; exact one_pos

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
