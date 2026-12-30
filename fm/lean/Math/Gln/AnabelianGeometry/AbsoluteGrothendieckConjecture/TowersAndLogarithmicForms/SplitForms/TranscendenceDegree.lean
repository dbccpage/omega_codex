import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.PencilStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

theorem trdeg_le_one_of_isAlgebraic_adjoin_singleton {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) (S : Set Ω)
    (τ : Ω) (hE : E ≤ IntermediateField.adjoin k S)
    (hS : ∀ x ∈ S, IsAlgebraic (IntermediateField.adjoin k {τ}) x) : Algebra.trdeg k E ≤ 1 := by
  set L := IntermediateField.adjoin k {τ} with hLd
  set M : IntermediateField L Ω := IntermediateField.adjoin L S with hMd
  have : Algebra.IsAlgebraic L M := IntermediateField.isAlgebraic_adjoin (fun x hx => (hS x hx).isIntegral)
  have hL : Algebra.trdeg k L ≤ 1 := by
    have hA : Algebra.trdeg k (Algebra.adjoin k {τ}) ≤ 1 := by
      refine (trdeg_le_of_surjective ((Polynomial.aeval τ).codRestrict (Algebra.adjoin k {τ})
        fun q => Polynomial.aeval_mem_adjoin_singleton k τ) ?_).trans Polynomial.trdeg_of_isDomain.le
      rintro ⟨x, hx⟩
      have hx' := hx
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
      obtain ⟨q, hq⟩ := hx'
      exact ⟨q, Subtype.ext hq⟩
    have h1 : Algebra.trdeg k (Algebra.adjoin k {τ}) + Algebra.trdeg (Algebra.adjoin k {τ}) L = Algebra.trdeg k L :=
      trdeg_add_eq k (Algebra.adjoin k {τ}) (A := L)
    rw [trdeg_eq_zero (R := Algebra.adjoin k {τ}) (A := L), add_zero] at h1
    exact h1 ▸ hA
  have : FaithfulSMul L M := (faithfulSMul_iff_algebraMap_injective L M).mpr (algebraMap L M).injective
  have hadd : Algebra.trdeg k L + Algebra.trdeg L M = Algebra.trdeg k M := trdeg_add_eq k L (A := M)
  rw [trdeg_eq_zero (R := L) (A := M), add_zero] at hadd
  have hle : E ≤ M.restrictScalars k :=
    hE.trans (IntermediateField.adjoin_le_iff.mpr fun x hx => IntermediateField.subset_adjoin L S hx)
  have h2 := trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
  exact h2.trans (hadd ▸ hL)

theorem exists_poly_coeff_zero_ne_zero_eval_eq_zero_of_trdeg_le_one {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω)
    (hF : Algebra.trdeg k F ≤ 1) {τ u : Ω} (hτ : τ ∈ F) (ht : Transcendental k τ) (hu : u ∈ F) (hu0 : u ≠ 0) :
    ∃ r : Polynomial (Polynomial k), r.coeff 0 ≠ 0 ∧ r.eval₂ (Polynomial.aeval τ).toRingHom u = 0 := by
  let τ' : F := ⟨τ, hτ⟩
  have ht' : Transcendental k τ' := fun h => ht (by simpa using h.algHom F.val)
  have hind : AlgebraicIndependent k (fun _ : Unit => τ') := (algebraicIndependent_unique_type_iff).2 ht'
  have hb : IsTranscendenceBasis k (fun _ : Unit => τ') :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hF)
  have ha := hb.isAlgebraic
  rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨r0, hr0, he⟩ := ha.isAlgebraic (⟨u, hu⟩ : F)
  obtain ⟨r, rfl⟩ := Polynomial.map_surjective (Polynomial.aeval (R := k) τ').rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) r0
  have hr : r ≠ 0 := by rintro rfl; simp at hr0
  have h1 : r.eval₂ (Polynomial.aeval τ).toRingHom u = 0 := by
    have h2 := congrArg F.val.toRingHom he
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, map_zero] at h2
    rw [← h2]; congr 1
    refine RingHom.ext fun q => ?_
    exact Polynomial.aeval_algHom_apply F.val τ' q
  obtain ⟨r', hr', hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr 0
  refine ⟨r', fun h => hnd (by simpa [Polynomial.X_dvd_iff] using h), ?_⟩
  rw [hr', Polynomial.eval₂_mul, Polynomial.eval₂_pow] at h1
  refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ?_)
  simpa using hu0

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
