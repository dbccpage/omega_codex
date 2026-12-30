import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

theorem exists_stable_finset_fixing_le_open {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hH : IsOpen (H : Set (HE.GK K))) :
    ∃ X : Finset (HE.Cl K), (∀ (σ : HE.GK K), ∀ x ∈ X, σ x ∈ X) ∧
      ∀ σ : HE.GK K, (∀ x ∈ X, σ x = x) → σ ∈ H := by
  classical
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) H).1
    (hH.mem_nhds H.one_mem)
  let b := Module.finBasis K E
  let X : Finset (HE.Cl K) := Finset.univ.biUnion
    (fun i => ((minpoly K ((b i : E) : HE.Cl K)).aroots (HE.Cl K)).toFinset)
  have hne : ∀ y : HE.Cl K, (minpoly K y).map (algebraMap K (HE.Cl K)) ≠ 0 := fun y =>
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral y))
  refine ⟨X, fun σ x hx => ?_, fun σ hσ => hsub ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots'] at hi
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots']
    refine ⟨hi.1, ?_⟩
    rw [show σ x = (σ : HE.Cl K →ₐ[K] HE.Cl K) x from rfl, Polynomial.aeval_algHom_apply,
      hi.2, map_zero]
  · have hb : ∀ i, σ ((b i : E) : HE.Cl K) = (b i : E) := by
      intro i
      apply hσ
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots']
      exact ⟨hne _, minpoly.aeval _ _⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hr := congrArg (fun z : E => (z : HE.Cl K)) (b.sum_repr ⟨y, hy⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hr
    rw [← hr, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hb i]

end G
end PadicSections
