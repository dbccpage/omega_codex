import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.FiniteGenerationOfExtension

open IntermediateField

theorem fin_gen {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F E : IntermediateField K Ω)
    (S : Set Ω) (hE : E ≤ F ⊔ adjoin K S) (hFE : F ≤ E) (hfin : relfinrank F E ≠ 0) :
    ∃ t : Finset Ω, (t : Set Ω) ⊆ S ∧ E ≤ F ⊔ adjoin K (t : Set Ω) := by
  have hrk : Module.finrank F (extendScalars hFE) ≠ 0 := by
    rwa [← relfinrank_eq_finrank_of_le hFE]
  have : FiniteDimensional F (extendScalars hFE) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hrk)
  have : Module.Free F (extendScalars hFE) := Module.Free.of_divisionRing _ _
  let b := Module.finBasis F (extendScalars hFE)
  have e : F ⊔ adjoin K S = adjoin K ((F : Set Ω) ∪ S) := by rw [adjoin_union, adjoin_self]
  have hb : ∀ i, ∃ T : Finset Ω, (T : Set Ω) ⊆ (F : Set Ω) ∪ S ∧
      ((b i : extendScalars hFE) : Ω) ∈ adjoin K (T : Set Ω) := by
    intro i
    have h1 : ((b i : extendScalars hFE) : Ω) ∈ E := (b i).2
    have h2 := hE h1
    rw [e] at h2
    exact exists_finset_of_mem_adjoin h2
  choose T hT1 hT2 using hb
  let t : Finset Ω := (Finset.univ.biUnion T).filter (· ∈ S)
  refine ⟨t, fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
  have hTle : ∀ i, adjoin K (T i : Set Ω) ≤ F ⊔ adjoin K (t : Set Ω) := by
    intro i
    rw [adjoin_le_iff]
    intro x hx
    rcases hT1 i hx with hF | hS
    · exact le_sup_left (a := F) hF
    · apply le_sup_right (a := F)
      apply subset_adjoin
      exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩, hS⟩
  intro x hx
  have hsum := b.sum_repr (⟨x, hx⟩ : extendScalars hFE)
  have hx' : x = ∑ i, ((b.repr ⟨x, hx⟩ i : F) : Ω) * ((b i : extendScalars hFE) : Ω) := by
    have := congrArg (fun y : extendScalars hFE => (y : Ω)) hsum
    simp only [AddSubmonoidClass.coe_finsetSum] at this
    refine this.symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
    rfl
  rw [hx']
  refine sum_mem (fun i _ => mul_mem ?_ ?_)
  · exact le_sup_left (a := F) (b.repr ⟨x, hx⟩ i).2
  · exact hTle i (hT2 i)

end PadicSections.G.FiniteGenerationOfExtension
