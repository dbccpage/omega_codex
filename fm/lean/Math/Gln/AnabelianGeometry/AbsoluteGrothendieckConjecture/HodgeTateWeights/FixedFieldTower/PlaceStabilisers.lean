import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.PlacesUnderExtension
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω] {π : (Ω ≃ₐ[M] Ω) →* F}
  {s : G1 →* RingAut Ω} (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (hπ : Function.Surjective π)

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [IsAlgClosure M Ω] [IsGalois M Ω] in
theorem algebraMap_kernelFixedField_apply (c : Qb p) : algebraMap (Qb p) (kernelFixedField π) c = algebraMap M (kernelFixedField π) (algebraMap (Qb p) M c) := rfl

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [IsGalois M Ω] in
theorem isIntegral_kernelFixedField : Algebra.IsIntegral M (kernelFixedField π) := by
  haveI : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
  infer_instance

theorem kernelFixedField_mem_valuationSubring_iff_coe_mem (O : ValuationSubring (kernelFixedField π)) (Ot : ValuationSubring Ω)
    (h : Ot.comap (algebraMap (kernelFixedField π) Ω) = O) (x : kernelFixedField π) : x ∈ O ↔ (x : Ω) ∈ Ot := by
  rw [← h, ValuationSubring.mem_comap]
  rfl

theorem kernelFixedField_mem_valuationSubring_iff_algebraMap_mem (O : ValuationSubring (kernelFixedField π)) (Ot : ValuationSubring Ω)
    (h : Ot.comap (algebraMap (kernelFixedField π) Ω) = O) (x : kernelFixedField π) : x ∈ O ↔ algebraMap (kernelFixedField π) Ω x ∈ Ot := by
  rw [← h, ValuationSubring.mem_comap]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem place_below_mem_of_nontrivial_stabiliser {S : Finset (Place (Qb p) M)} (hG : CurveSurfaceGroup.Grp p S π) (O : Place (Qb p) (kernelFixedField π))
    (e : F ⋊[ρ1] G1) (he : e.right = 1) (he1 : e ≠ 1)
    (hO : ∀ z, z ∈ O.1 ↔ semidirectFixedFieldAction hs.2.1 hc hπ e z ∈ O.1) :
    haveI := isIntegral_kernelFixedField (π := π)
    placeBelowIntegralExtension algebraMap_kernelFixedField_apply O ∈ S := by
  haveI := isIntegral_kernelFixedField (π := π)
  by_contra hV
  obtain ⟨Ot, hOt⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) O.1
  have hγ : ∀ x : kernelFixedField π, kernelQuotientLift hπ e.left (x : Ω) = (semidirectFixedFieldAction hs.2.1 hc hπ e x : Ω) := fun x => by
    rw [semidirectFixedFieldAction_val, he, semilinear_action_one_apply]
  haveI : IsGalois (kernelFixedField π) Ω := IsGalois.tower_top_of_isGalois M (kernelFixedField π) Ω
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois Ot (Ot.comap (kernelQuotientLift hπ e.left : Ω →+* Ω)) fun x => by
    show algebraMap (kernelFixedField π) Ω x ∈ Ot ↔ kernelQuotientLift hπ e.left (x : Ω) ∈ Ot
    rw [hγ, ← kernelFixedField_mem_valuationSubring_iff_coe_mem O.1 Ot hOt, ← kernelFixedField_mem_valuationSubring_iff_algebraMap_mem O.1 Ot hOt]
    exact hO x
  have hδ1 : π (δ.restrictScalars M) = 1 := map_eq_one_of_fixes_kernelFixedField hG.1 fun z hz => δ.commutes ⟨z, hz⟩
  have hker : π (kernelQuotientLift hπ e.left * δ.restrictScalars M) = 1 := by
    refine (hG.2.2 _).2 fun N _ _ _ hN => hN _ Ot _ hV ⟨?_, fun z => hδ z⟩
    rw [placeBelowIntegralExtension_val, ← hOt, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [map_mul, hδ1, mul_one, kernelQuotientLift_pi] at hker
  exact he1 (SemidirectProduct.ext (by rw [hker]; rfl) (by rw [he]; rfl))

theorem exists_semidirectFixedFieldAction_inl_conj_places (O O' : Place (Qb p) (kernelFixedField π))
    (h : O.1.comap (algebraMap M (kernelFixedField π)) = O'.1.comap (algebraMap M (kernelFixedField π))) :
    ∃ v : F, ∀ z, z ∈ O.1 ↔ semidirectFixedFieldAction hs.2.1 hc hπ (SemidirectProduct.inl v) z ∈ O'.1 := by
  obtain ⟨Ot, hOt⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) O.1
  obtain ⟨Ot', hOt'⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) O'.1
  obtain ⟨γ, hγ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := M) Ot Ot' fun x => by
    rw [IsScalarTower.algebraMap_apply M (kernelFixedField π) Ω]
    rw [← kernelFixedField_mem_valuationSubring_iff_algebraMap_mem O.1 Ot hOt, ← kernelFixedField_mem_valuationSubring_iff_algebraMap_mem O'.1 Ot' hOt']
    show x ∈ O.1.comap (algebraMap M (kernelFixedField π)) ↔ x ∈ O'.1.comap (algebraMap M (kernelFixedField π))
    rw [h]
  refine ⟨π γ, fun z => ?_⟩
  have e1 : (semidirectFixedFieldAction hs.2.1 hc hπ (SemidirectProduct.inl (π γ)) z : Ω) = γ z := by
    rw [semidirectFixedFieldAction_val, SemidirectProduct.left_inl, SemidirectProduct.right_inl, semilinear_action_one_apply]
    exact apply_eq_of_mem_kernelFixedField_of_map_eq π (kernelQuotientLift_pi hπ _) z.2
  rw [kernelFixedField_mem_valuationSubring_iff_coe_mem O.1 Ot hOt, hγ, ← e1, ← kernelFixedField_mem_valuationSubring_iff_coe_mem O'.1 Ot' hOt']

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem exists_finset_places_conj_of_nontrivial_stabiliser {S : Finset (Place (Qb p) M)} (hG : CurveSurfaceGroup.Grp p S π) :
    ∃ SK : Finset (Place (Qb p) (kernelFixedField π)), ∀ (O : Place (Qb p) (kernelFixedField π)) (e : F ⋊[ρ1] G1), e.right = 1 →
      e ≠ 1 → (∀ z, z ∈ O.1 ↔ semidirectFixedFieldAction hs.2.1 hc hπ e z ∈ O.1) → ∃ O0 ∈ SK, ∃ d : F ⋊[ρ1] G1,
        d.right = 1 ∧ ∀ z, z ∈ O0.1 ↔ semidirectFixedFieldAction hs.2.1 hc hπ d z ∈ O.1 := by
  classical
  haveI := isIntegral_kernelFixedField (π := π)
  refine ⟨S.image (chosenPlaceAbove algebraMap_kernelFixedField_apply), fun O e he he1 hO => ?_⟩
  have hV := place_below_mem_of_nontrivial_stabiliser hs hc hπ hG O e he he1 hO
  obtain ⟨v, hv⟩ := exists_semidirectFixedFieldAction_inl_conj_places hs hc hπ (chosenPlaceAbove algebraMap_kernelFixedField_apply (placeBelowIntegralExtension algebraMap_kernelFixedField_apply O)) O (by rw [chosenPlaceAbove_val, placeBelowIntegralExtension_val])
  exact ⟨_, Finset.mem_image_of_mem _ hV, SemidirectProduct.inl v, SemidirectProduct.right_inl _, hv⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
