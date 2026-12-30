import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_finite_algebraicIndepOn_extension {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {r : ℕ} (t : Fin r → Ω)
    (S : Finset Ω) (ht : AlgebraicIndependent L t) :
    ∃ B : Set Ω, Set.range t ⊆ B ∧ B.Finite ∧ AlgebraicIndepOn L id B ∧
      ∀ a ∈ S, IsAlgebraic (Algebra.adjoin L B) a := by
  let 𝒯 : Finset (Finset Ω) := S.powerset.filter (fun T : Finset Ω => AlgebraicIndepOn L id (Set.range t ∪ (T : Set Ω)))
  have hE0 : ∅ ∈ 𝒯 := by
    refine Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩
    have e : Set.range t ∪ ((∅ : Finset Ω) : Set Ω) = Set.range t := by simp
    rw [e]; exact ht.to_subtype_range
  obtain ⟨T, hT𝒯, hmax⟩ := Finset.exists_max_image 𝒯 Finset.card ⟨∅, hE0⟩
  have hTS : T ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hT𝒯).1
  have hTi : AlgebraicIndepOn L id (Set.range t ∪ (T : Set Ω)) := (Finset.mem_filter.1 hT𝒯).2
  refine ⟨Set.range t ∪ (T : Set Ω), Set.subset_union_left,
    (Set.finite_range t).union T.finite_toSet, hTi, fun a ha => ?_⟩
  by_cases haB : a ∈ Set.range t ∪ (T : Set Ω)
  · exact isAlgebraic_algebraMap
      (⟨a, Algebra.subset_adjoin haB⟩ : Algebra.adjoin L (Set.range t ∪ (T : Set Ω)))
  · have haT : a ∉ T := fun h => haB (Or.inr h)
    have hnot : ¬ AlgebraicIndepOn L id (insert a (Set.range t ∪ (T : Set Ω))) := by
      intro hi
      have hmem : insert a T ∈ 𝒯 := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset ha hTS), ?_⟩
        have e : Set.range t ∪ ((insert a T : Finset Ω) : Set Ω) =
            insert a (Set.range t ∪ (T : Set Ω)) := by
          rw [Finset.coe_insert, Set.union_insert]
        rw [e]; exact hi
      have := hmax _ hmem
      rw [Finset.card_insert_of_notMem haT] at this
      omega
    rw [AlgebraicIndepOn.insert_iff haB] at hnot
    have h2 : ¬ Transcendental (Algebra.adjoin L (id '' (Set.range t ∪ (T : Set Ω)))) (id a) :=
      fun h => hnot ⟨hTi, h⟩
    rw [Set.image_id] at h2
    exact not_not.1 h2

end PadicSections.G.ThetaVarieties
