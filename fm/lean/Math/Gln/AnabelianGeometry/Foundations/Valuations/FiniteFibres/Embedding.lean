import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.FiniteExtension

noncomputable section

namespace PadicSections
namespace G

open scoped Topology

def conjugateAutOverImage {K C : Type} [Field K] [Field C] (ι : C →+* HE.Cl K)
    (φ : HE.Cl C ≃+* HE.Cl K) (hφ : ∀ c : C, φ (algebraMap C (HE.Cl C) c) = ι c)
    (E : IntermediateField K (HE.Cl K)) (hι : ∀ c, ι c ∈ E) :
    E.fixingSubgroup →* HE.GK C where
  toFun g := AlgEquiv.ofRingEquiv (f := (φ.trans (g : HE.GK K).toRingEquiv).trans φ.symm) (by
    intro c
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
    rw [hφ, (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (hι c), ← hφ,
      RingEquiv.symm_apply_apply])
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

theorem conjugateAutOverImage_apply {K C : Type} [Field K] [Field C] (ι : C →+* HE.Cl K)
    (φ : HE.Cl C ≃+* HE.Cl K) (hφ : ∀ c : C, φ (algebraMap C (HE.Cl C) c) = ι c)
    (E : IntermediateField K (HE.Cl K)) (hι : ∀ c, ι c ∈ E) (g : E.fixingSubgroup)
    (x : HE.Cl C) : φ (conjugateAutOverImage ι φ hφ E hι g x) = (g : HE.GK K) (φ x) := by
  simp [conjugateAutOverImage]

theorem finiteExtensionEmbedsInClosure_holds : FiniteExtensionEmbedsInClosure := by
  intro p _ F _ _ _ C _ _ hfd z₀ hmob
  obtain ⟨ι, hιt⟩ := exists_embedding_X_eq_moebiusCoordinate p F C hfd hmob
  obtain ⟨φ, hφ⟩ := exists_closure_ringEquiv_extending p C ι hmob ⟨_, hιt⟩
  obtain ⟨E, hEfd, hι, -⟩ := exists_finiteDimensional_containing_images p F C hfd ι φ hφ ⊥ inferInstance
  haveI := hEfd
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, conjugateAutOverImage ι φ hφ E hι, ?_, φ, ?_,
    conjugateAutOverImage_apply ι φ hφ E hι⟩
  · refine continuous_of_continuousAt_one _ ?_
    intro U hU
    rw [map_one] at hU
    obtain ⟨E', hE'fd, hE'U⟩ := (krullTopology_mem_nhds_one_iff C (HE.Cl C) U).1 hU
    obtain ⟨E₂, hE₂fd, -, hE₂⟩ := exists_finiteDimensional_containing_images p F C hfd ι φ hφ E' hE'fd
    haveI := hE₂fd
    have hV : ((↑) : E.fixingSubgroup → HE.GK (RatFunc (ZMod p))) ⁻¹' (E₂.fixingSubgroup : Set _) ∈
        𝓝 (1 : E.fixingSubgroup) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (E₂.fixingSubgroup_isOpen.mem_nhds (one_mem _))
    refine Filter.mem_map.2 <| Filter.mem_of_superset hV (fun h hh => hE'U ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply φ.injective
    rw [conjugateAutOverImage_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (hE₂ x hx)
  · rw [IsScalarTower.algebraMap_apply (RatFunc F) C (HE.Cl C), hφ, hιt]

end G
end PadicSections
