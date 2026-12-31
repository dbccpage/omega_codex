import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.FiniteAvoidingFamily

variable {Ω F ι : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem fin_family (W : Submodule Ω F) [FiniteDimensional Ω W] (S : Set F)
    (hS : Submodule.span Ω S = W) (P : ι → Submodule Ω F) (hP : ∀ V, ¬ W ≤ P V) :
    ∃ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ S) ∧ ∀ V, ∃ i, x i ∉ P V := by
  let b := Module.finBasis Ω W
  have hb : ∀ i, ∃ T : Finset F, (T : Set F) ⊆ S ∧ (b i : F) ∈ Submodule.span Ω (T : Set F) := by
    intro i
    have : (b i : F) ∈ Submodule.span Ω S := by rw [hS]; exact (b i).2
    exact Submodule.mem_span_finite_of_mem_span this
  choose T hT hbT using hb
  let U : Finset F := Finset.univ.biUnion T
  refine ⟨U.card, fun j => (U.equivFin.symm j : F), fun j => ?_, fun V => ?_⟩
  · have hj := (U.equivFin.symm j).2
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hj
    exact hT i hi
  · by_contra hne
    push_neg at hne
    apply hP V
    have hU : ∀ z ∈ U, z ∈ P V := by
      intro z hz
      have := hne (U.equivFin ⟨z, hz⟩)
      simpa using this
    have hbi : ∀ i, (b i : F) ∈ P V := by
      intro i
      refine (Submodule.span_le.2 ?_) (hbT i)
      intro z hz
      exact hU z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)
    intro w hw
    have e := b.sum_repr ⟨w, hw⟩
    have e' : w = ∑ i, (b.repr ⟨w, hw⟩ i) • (b i : F) := by
      have h := congrArg W.subtype e
      rw [map_sum] at h
      simp only [map_smul, Submodule.subtype_apply] at h
      exact h.symm
    rw [e']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbi i)

end PadicSections.G.ThetaVarieties.FiniteAvoidingFamily
