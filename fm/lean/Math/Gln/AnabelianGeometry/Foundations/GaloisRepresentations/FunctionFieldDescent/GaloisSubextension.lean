import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

theorem fixes_of_fixes_inf_separableClosure₂ {K : Type} [Field K] (E : IntermediateField K (HE.Cl K)) (g : HE.GK K)
    (hg : ∀ x ∈ E ⊓ separableClosure K (HE.Cl K), g x = x) : ∀ x ∈ E, g x = x := by
  intro x hx
  let q := ringExpChar K
  have : ExpChar K q := inferInstance
  have : ExpChar (HE.Cl K) q := expChar_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective q
  have : ExpChar (separableClosure K (HE.Cl K)) q :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K (HE.Cl K))).injective q
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure K (HE.Cl K)) q x
  have hxy : x ^ q ^ n ∈ E ⊓ separableClosure K (HE.Cl K) := by
    refine IntermediateField.mem_inf.mpr ⟨pow_mem hx (q ^ n), ?_⟩
    rw [← hy]; exact y.2
  have h1 := hg _ hxy
  rw [map_pow] at h1
  apply (iterateFrobenius (HE.Cl K) q n).injective
  simp only [iterateFrobenius_def]
  exact h1

theorem exists_finite_isGalois_fixingSubgroup_le {K : Type} [Field K] (N : Subgroup (HE.GK K))
    (hN : IsOpen (N : Set (HE.GK K))) :
    ∃ T : IntermediateField K (HE.Cl K), FiniteDimensional K T ∧ IsGalois K T ∧
      T.fixingSubgroup ≤ N := by
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) (N : Set (HE.GK K))).mp
    (hN.mem_nhds N.one_mem)
  let S : IntermediateField K (HE.Cl K) := E ⊓ separableClosure K (HE.Cl K)
  have : FiniteDimensional K S :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : S ≤ E)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : S ≤ E)).injective
  have : Algebra.IsSeparable K S :=
    Algebra.IsSeparable.of_algHom K (separableClosure K (HE.Cl K))
      (IntermediateField.inclusion (inf_le_right : S ≤ separableClosure K (HE.Cl K)))
  have hsm : ∀ σ : HE.GK K, Algebra.IsSeparable K (S.map (σ : HE.Cl K →ₐ[K] HE.Cl K)) := fun σ =>
    Algebra.IsSeparable.of_algHom K S (S.equivMap (σ : HE.Cl K →ₐ[K] HE.Cl K)).symm.toAlgHom
  have hsep : Algebra.IsSeparable K (IntermediateField.normalClosure K S (HE.Cl K)) := by
    rw [IntermediateField.normalClosure_def'']; infer_instance
  refine ⟨IntermediateField.normalClosure K S (HE.Cl K), inferInstance, isGalois_iff.mpr ⟨hsep, inferInstance⟩, ?_⟩
  intro g hg
  apply hEN
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  apply fixes_of_fixes_inf_separableClosure₂ E g
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
    (IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure S) hg) x hx

end G
end PadicSections


