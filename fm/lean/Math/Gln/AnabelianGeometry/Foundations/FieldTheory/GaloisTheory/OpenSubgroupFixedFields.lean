import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing

noncomputable section

namespace PadicSections
namespace G
namespace OpenNormalFixedField

open IntermediateField

variable {K : Type} [Field K]

theorem fixSep (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) (hN : H.Normal) :
    FiniteDimensional K (fixedField H ⊓ separableClosure K (HE.Cl K) : IntermediateField K (HE.Cl K)) ∧
    IsGalois K (fixedField H ⊓ separableClosure K (HE.Cl K) : IntermediateField K (HE.Cl K)) ∧
    (fixedField H ⊓ separableClosure K (HE.Cl K) : IntermediateField K (HE.Cl K)).fixingSubgroup ≤ H := by
  set M : IntermediateField K (HE.Cl K) := fixedField H ⊓ separableClosure K (HE.Cl K) with hM
  obtain ⟨E0, hE0f, hE0⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).1 (hO.mem_nhds H.one_mem)
  have hle : M ≤ E0 := separableFixedField_le (U := H) E0 hE0
  have hfd : FiniteDimensional K M :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hsep : Algebra.IsSeparable K M := (le_separableClosure_iff K (HE.Cl K) M).1 inf_le_right
  have hnorm : Normal K M := by
    rw [normal_iff_forall_map_le']
    rintro σ _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_fixedField_iff]
      intro h hh
      have hc : σ⁻¹ * h * σ ∈ H := by
        have := hN.conj_mem h hh σ⁻¹
        simpa [mul_assoc] using this
      have h1 : (σ⁻¹ * h * σ) x = x := (mem_fixedField_iff H x).1 hx.1 _ hc
      change h (σ x) = σ x
      have h2 : σ ((σ⁻¹ * h * σ) x) = h (σ x) := by
        change σ (σ.symm (h (σ x))) = h (σ x)
        exact σ.apply_symm_apply _
      rw [← h2, h1]
    · have hs : IsSeparable K x := (mem_separableClosure_iff).1 hx.2
      rw [SetLike.mem_coe, mem_separableClosure_iff]
      unfold IsSeparable at *
      change (minpoly K ((σ : HE.Cl K →ₐ[K] HE.Cl K) x)).Separable
      rwa [minpoly.algHom_eq _ (σ : HE.Cl K →ₐ[K] HE.Cl K).injective]
  refine ⟨hfd, ⟨⟩, ?_⟩
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact mem_of_fixes_separableFixedField H hO σ (fun x hx => hσ x hx)

end OpenNormalFixedField
end G
end PadicSections

end
