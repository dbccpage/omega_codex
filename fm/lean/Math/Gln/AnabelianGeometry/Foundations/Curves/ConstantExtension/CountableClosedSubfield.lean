import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionSmallField

open Cardinal

theorem fin_supp {KK F : Type} [Field KK] [Field F] [Algebra KK F] (S : Set F) {z : F}
    (hz : z ∈ IntermediateField.adjoin KK S) :
    ∃ C : Finset KK, z ∈ Subfield.closure (algebraMap KK F '' (C : Set KK) ∪ S) := by
  let T : Finset KK → Subfield F := fun C => Subfield.closure (algebraMap KK F '' (C : Set KK) ∪ S)
  have hmono : Monotone T := fun C D h => Subfield.closure_mono
    (Set.union_subset_union_left _ (Set.image_mono (by exact_mod_cast h)))
  have hdir : Directed (· ≤ ·) T := hmono.directed_le
  have hle : (IntermediateField.adjoin KK S).toSubfield ≤ ⨆ C, T C := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro w (⟨c, rfl⟩ | hw)
    · exact le_iSup T {c} (Subfield.subset_closure (Or.inl ⟨c, by simp, rfl⟩))
    · exact le_iSup T ∅ (Subfield.subset_closure (Or.inr hw))
  exact (Subfield.mem_iSup_of_directed hdir).1 (hle hz)

theorem ex_k1 {KK : Type} [Field KK] [IsAlgClosed KK] (C0 : Set KK) (hC : C0.Countable) :
    ∃ k : IntermediateField (Subfield.closure C0) KK, IsAlgClosed k ∧ Countable k ∧
      C0 ⊆ k ∧ ∀ c : KK, IsAlgebraic k c → c ∈ k := by
  refine ⟨algebraicClosure (Subfield.closure C0) KK, ?_, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (Subfield.closure C0)
  · have h1 : #(Subfield.closure C0) ≤ ℵ₀ := by
      refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
      exact Cardinal.mk_le_aleph0_iff.2 hC.to_subtype
    have h2 := Algebra.IsAlgebraic.cardinalMk_le_max (Subfield.closure C0)
      (algebraicClosure (Subfield.closure C0) KK)
    exact Cardinal.mk_le_aleph0_iff.1 (h2.trans (max_le h1 le_rfl))
  · intro c hc
    exact (algebraicClosure (Subfield.closure C0) KK).algebraMap_mem ⟨c, Subfield.subset_closure hc⟩
  · intro c hc
    have : IsAlgClosed (algebraicClosure (Subfield.closure C0) KK) :=
      IsAlgClosure.isAlgClosed (Subfield.closure C0)
    have hi := hc.isIntegral
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hi)
    obtain ⟨d, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ hdeg
    exact d.2

end ConstantExtensionSmallField
end G
end PadicSections
