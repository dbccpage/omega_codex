import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.CofinalLayers

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2StabFUp_holds : LayerInPositiveGenusLayer := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN
  classical
  have key : ∀ s : Finset (twT k₁ L A l (Set.range S)), ∃ M : IntermediateField L (twT k₁ L A l (Set.range S)),
      grdOneLayer M ∧ (s : Set (twT k₁ L A l (Set.range S))) ⊆ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨M, hM, -⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) 0
      exact ⟨M, hM, by simp⟩
    | insert a s _ ih =>
      obtain ⟨M1, hM1, hs⟩ := ih
      obtain ⟨M2, hM2, ha⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) a
      have := hM1.1; have := hM1.2; have := hM2.1; have := hM2.2
      refine ⟨M1 ⊔ M2, ⟨inferInstance, inferInstance⟩, ?_⟩
      intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact (le_sup_right : M2 ≤ M1 ⊔ M2) ha
      · exact (le_sup_left : M1 ≤ M1 ⊔ M2) (hs hx)
  obtain ⟨s, hs⟩ : N.FG :=
    IntermediateField.fg_of_fg_toSubalgebra N
      (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg (N := N.toSubalgebra.toSubmodule).1 hN))
  obtain ⟨M, hM, hsM⟩ := key s
  have hNM : N ≤ M := by rw [← hs]; exact IntermediateField.adjoin_le_iff.2 hsM
  obtain ⟨N', hN', hle, g', hg', hgen⟩ := grdOne2Cof_holds hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn M hM
  exact ⟨N', hN'.1, hNM.trans hle, g', hg', hgen⟩

end G
end PadicSections
