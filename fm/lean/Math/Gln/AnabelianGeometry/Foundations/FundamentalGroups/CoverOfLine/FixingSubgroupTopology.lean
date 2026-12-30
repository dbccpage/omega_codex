import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open scoped Topology

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem continuous_fixingSubgroupEquiv₂ (K : IntermediateField F E) [FiniteDimensional F K] :
    Continuous (K.fixingSubgroupEquiv) := by
  apply continuous_of_continuousAt_one (K.fixingSubgroupEquiv.toMonoidHom)
  intro s hs
  rw [map_one] at hs
  obtain ⟨M, hM, hMs⟩ := (krullTopology_mem_nhds_one_iff K E s).1 hs
  let M' : IntermediateField F E := M.restrictScalars F
  haveI : FiniteDimensional F M' := by
    change FiniteDimensional F M
    exact Module.Finite.trans K M
  have hO : ((M'.fixingSubgroup : Set (E ≃ₐ[F] E))) ∈ 𝓝 (1 : E ≃ₐ[F] E) :=
    (IntermediateField.fixingSubgroup_isOpen M').mem_nhds (one_mem _)
  rw [Filter.mem_map]
  have h1 : ((Subtype.val : K.fixingSubgroup → (E ≃ₐ[F] E)) ⁻¹' (M'.fixingSubgroup : Set _)) ∈
      𝓝 (1 : K.fixingSubgroup) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hO)
  refine Filter.mem_of_superset h1 ?_
  intro g hg
  apply hMs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

def fixingSubgroupContinuousEquiv (K : IntermediateField F E) [FiniteDimensional F K] [Algebra.IsIntegral F E]
    [CompactSpace (E ≃ₐ[F] E)] : K.fixingSubgroup ≃ₜ* (E ≃ₐ[K] E) :=
  haveI : CompactSpace K.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K).isCompact
  haveI : Algebra.IsIntegral K E := Algebra.IsIntegral.tower_top F
  haveI : T2Space (E ≃ₐ[K] E) := krullTopology_t2
  { K.fixingSubgroupEquiv with
    continuous_toFun := continuous_fixingSubgroupEquiv₂ K
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := K.fixingSubgroupEquiv.toEquiv)
        (continuous_fixingSubgroupEquiv₂ K)).symm.continuous }

theorem fixingSubgroupContinuousEquiv_apply (K : IntermediateField F E) [FiniteDimensional F K] [Algebra.IsIntegral F E]
    [CompactSpace (E ≃ₐ[F] E)] (g : K.fixingSubgroup) (x : E) :
    fixingSubgroupContinuousEquiv K g x = (g : E ≃ₐ[F] E) x := rfl

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
