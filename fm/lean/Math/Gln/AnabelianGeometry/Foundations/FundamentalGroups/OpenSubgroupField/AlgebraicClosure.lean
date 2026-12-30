import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlacesAbove

noncomputable section

namespace PadicSections
namespace G

open IntermediateField Topology

section

variable {K : Type} [Field K] {H : Subgroup (HE.GK K)}

theorem jm_apply₃ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K) (g : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))
    (x : HE.Cl K) : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g x = j (g (j.symm x)) := rfl

theorem jm_symm_apply (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K) (g : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))
    (x : HE.Cl K) : (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g).symm x = j (g.symm (j.symm x)) := by
  apply (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g).injective
  rw [AlgEquiv.apply_symm_apply, jm_apply₃]
  simp

end

theorem valuation_lt_one_iff_mem_and_inv_not_mem₆ {L : Type} [Field L] (v : ValuationSubring L) (x : L) :
    v.valuation x < 1 ↔ x ∈ v ∧ (x = 0 ∨ x⁻¹ ∉ v) := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 := (v.valuation).one_lt_val_iff (inv_ne_zero hx)
  rw [inv_inv] at h1
  rw [← v.valuation_le_one_iff x, ← v.valuation_le_one_iff x⁻¹]
  constructor
  · intro h
    exact ⟨h.le, Or.inr (not_le.2 (h1.2 h))⟩
  · rintro ⟨-, h | h⟩
    · exact absurd h hx
    · exact h1.1 (not_le.1 h)

theorem comap_valuation_lt_one_iff₁₇ {L M : Type} [Field L] [Field M] (f : L →+* M) (v : ValuationSubring M)
    (x : L) : (v.comap f).valuation x < 1 ↔ v.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₆, valuation_lt_one_iff_mem_and_inv_not_mem₆]
  simp [ValuationSubring.mem_comap, map_inv₀]

theorem closureIdentificationOverFixedField_holds : OpenSubgroupUniqueness.ClosureIdentificationOverFixedField := by
  intro K _ H
  have : Algebra.IsAlgebraic (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) _
  have : IsAlgClosure (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  exact ⟨IsAlgClosure.equiv (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (AlgebraicClosure (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (HE.Cl K)⟩

theorem finitelyManyPlacesAbove_holds : OpenSubgroupUniqueness.FinitelyManyPlacesAbove := by
  intro K _ H hfd v
  have := hfd
  exact ValuationExtensionAbove.finite_valuationSubrings_above (K' := K) (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) v

end G
end PadicSections

namespace PadicSections
namespace G

open IntermediateField Topology


section

variable {K : Type} [Field K] {H : Subgroup (HE.GK K)}

theorem mem_jv_iff (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K)
    (u : ValuationSubring (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) (x : HE.Cl K) : x ∈ OpenSubgroupUniqueness.transportClosureValuationSubring j u ↔ j.symm x ∈ u :=
  Iff.rfl

theorem valuation_jv_lt_one_iff (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K)
    (u : ValuationSubring (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) (x : HE.Cl K) :
    (OpenSubgroupUniqueness.transportClosureValuationSubring j u).valuation x < 1 ↔ u.valuation (j.symm x) < 1 :=
  comap_valuation_lt_one_iff₁₇ (j.symm : HE.Cl K →+* HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) u x

end

theorem valuationPullbackCompatibility_holds : OpenSubgroupUniqueness.ValuationPullbackCompatibility := by
  intro p K _ H j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g u
    ext x
    simp only [OpenSubgroupUniqueness.transportClosureValuationSubring, HE.act, ValuationSubring.mem_comap]
    simp [jm_symm_apply]
  · intro g u n
    simp only [HE.Fr, j.surjective.forall, mem_jv_iff, valuation_jv_lt_one_iff, jm_apply₃,
      AlgEquiv.symm_apply_apply, map_sub, map_pow]
  · intro g u
    simp only [HE.InertAt, j.surjective.forall, mem_jv_iff, valuation_jv_lt_one_iff, jm_apply₃,
      AlgEquiv.symm_apply_apply, map_sub]
  · intro x
    simp only [HE.kSet, Set.mem_ofPred_eq, ← map_pow, j.injective.eq_iff]
  · intro u
    ext x
    have hx : j.symm (algebraMap K (HE.Cl K) x) =
        algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) x) := by
      rw [IsScalarTower.algebraMap_apply K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K), AlgEquiv.commutes]
    simp only [HE.below, OpenSubgroupUniqueness.transportClosureValuationSubring, ValuationSubring.mem_comap]
    simp [hx]
  · intro u
    constructor
    · rintro rfl
      ext x
      simp [OpenSubgroupUniqueness.transportClosureValuationSubring]
    · intro h
      ext x
      simp only [ValuationSubring.mem_top, iff_true]
      have hm : j x ∈ OpenSubgroupUniqueness.transportClosureValuationSubring j u := h ▸ ValuationSubring.mem_top _
      simpa [OpenSubgroupUniqueness.transportClosureValuationSubring, ValuationSubring.mem_comap] using hm

theorem setOf_fixes_finite_family_mem_nhds_one (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsIntegral F L]
    {ι : Type} [Finite ι] (x : ι → L) :
    {g : L ≃ₐ[F] L | ∀ i, g (x i) = x i} ∈ 𝓝 (1 : L ≃ₐ[F] L) := by
  have : {g : L ≃ₐ[F] L | ∀ i, g (x i) = x i} =
      ⋂ i, (MulAction.stabilizer (L ≃ₐ[F] L) (x i) : Set (L ≃ₐ[F] L)) := by
    ext g
    simp [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  rw [this]
  exact Filter.iInter_mem.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (x i)).mem_nhds (Subgroup.one_mem _)

theorem fix_of_basis {F L : Type} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) {ι : Type} (b : Module.Basis ι F E) (g : L ≃ₐ[F] L)
    (hg : ∀ i, g (b i : L) = b i) : g ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hl : g.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext (fun i => by simp [hg])
  have := LinearMap.congr_fun hl ⟨x, hx⟩
  simpa using this

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem galoisGroupFixedFieldEmbedding_holds : OpenSubgroupUniqueness.GaloisGroupFixedFieldEmbedding := by
  intro K _ H hO j
  have hmul : ∀ g₁ g₂, OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (g₁ * g₂) = OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g₁ * OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g₂ := by
    intro g₁ g₂
    ext x
    simp [jm_apply₃, AlgEquiv.mul_apply]
  refine ⟨hmul, ?_, ?_⟩
  · let f : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →* HE.GK K :=
      ⟨⟨OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j, by ext x; simp [jm_apply₃]⟩, hmul⟩
    have hinj : Function.Injective (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j) := by
      intro g₁ g₂ h
      ext x
      have := congrArg (fun σ : HE.GK K => j.symm (σ (j x))) h
      simpa [jm_apply₃] using this
    refine ⟨?_, hinj⟩
    show Topology.IsInducing f
    rw [IsTopologicalGroup.isInducing_iff_nhds_one]
    apply le_antisymm
    · rw [← Filter.map_le_iff_le_comap]
      intro s hs
      obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) s).1 hs
      have := hE
      let b := Module.finBasis K E
      rw [Filter.mem_map]
      refine Filter.mem_of_superset
        (setOf_fixes_finite_family_mem_nhds_one (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (fun i => j.symm (b i : HE.Cl K))) ?_
      intro g hg
      apply hEs
      apply fix_of_basis E b
      intro i
      have hi : g (j.symm (b i : HE.Cl K)) = j.symm (b i : HE.Cl K) := hg i
      show OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g (b i : HE.Cl K) = b i
      rw [jm_apply₃, hi, AlgEquiv.apply_symm_apply]
    · intro s hs
      obtain ⟨F, hF, hFs⟩ :=
        (krullTopology_mem_nhds_one_iff (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) s).1 hs
      have := hF
      let c := Module.finBasis (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) F
      refine ⟨_, setOf_fixes_finite_family_mem_nhds_one K (HE.Cl K) (fun i => j (c i : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))), ?_⟩
      intro g hg
      apply hFs
      apply fix_of_basis F c
      intro i
      have hi : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g (j (c i : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))) = j (c i : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) := hg i
      rw [jm_apply₃, AlgEquiv.symm_apply_apply] at hi
      exact j.injective hi
  · have hfix := OpenSubgroupFixedField₄.fixingSubgroup_fixedField_of_isOpen₂ H hO
    ext σ
    have hm : σ ∈ H ↔ σ ∈ (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H).fixingSubgroup := by rw [hfix]
    rw [SetLike.mem_coe, hm, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨g, rfl⟩ x hx
      have hx' : (x : HE.Cl K) = algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K) ⟨x, hx⟩ := rfl
      rw [hx', jm_apply₃, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    · intro hσ
      let σ' : HE.Cl K ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K :=
        { σ.toRingEquiv with commutes' := fun y => hσ y.1 y.2 }
      refine ⟨(j.trans σ').trans j.symm, ?_⟩
      ext x
      rw [jm_apply₃]
      simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
      rfl

end G
end PadicSections

namespace PadicSections
namespace G

theorem closure_identification_statements : OpenSubgroupUniqueness.ClosureIdentificationOverFixedField ∧ OpenSubgroupUniqueness.GaloisGroupFixedFieldEmbedding ∧ OpenSubgroupUniqueness.ValuationPullbackCompatibility ∧ OpenSubgroupUniqueness.FinitelyManyPlacesAbove :=
  ⟨closureIdentificationOverFixedField_holds, galoisGroupFixedFieldEmbedding_holds, valuationPullbackCompatibility_holds, finitelyManyPlacesAbove_holds⟩

end G
end PadicSections
