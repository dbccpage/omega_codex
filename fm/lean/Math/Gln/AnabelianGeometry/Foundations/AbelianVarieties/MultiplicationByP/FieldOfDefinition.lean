import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.FieldOfDefinitionDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isAlgebraic_of_intermediateField_le₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (E F : IntermediateField K Ω)
    (hle : E ≤ F) (a : Ω) (ha : IsAlgebraic E a) : IsAlgebraic F a := by
  have h1 : IsAlgebraic E.toSubalgebra a := ha
  exact IsAlgebraic.tower_top_of_subalgebra_le (show E.toSubalgebra ≤ F.toSubalgebra from hle) h1

set_option synthInstance.maxHeartbeats 400000 in
theorem multiplicationByPFirstClause_of_premises (hBc : JacobianBaseChange₂) (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (hS0a : S0a) (hS0b : S0b) (hC0 : C0) :
    MultiplicationByPFirstClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L X hL hpX
  obtain ⟨_, _, hclos, _⟩ := hC0 p K k Ω hp hU
  obtain ⟨s, hs⟩ := hT.o5a X
  have claim : ∀ t : Finset Ω, ∀ M : IntermediateField K Ω, IsAlgClosedFiniteTrdeg M → L ≤ M →
      (∀ a ∈ T.fl X, IsAlgebraic (IntermediateField.adjoin M (t : Set Ω)) a) → T.fl X ≤ M := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro M hM hLM halg
      refine fieldOfPoint_le_of_isAlgebraic_adjoin hBc hHt hS0a hS0b hC0 hp hU T hT L X hpX M hM hLM 0 fun a ha => ?_
      have h1 := halg a ha
      rw [Finset.coe_empty, IntermediateField.adjoin_empty] at h1
      have h2 : IsAlgebraic ((⊥ : IntermediateField M Ω).restrictScalars K) a := h1
      have h3 := isAlgebraic_of_intermediateField_le₂ _ ((IntermediateField.adjoin M {(0 : Ω)}).restrictScalars K)
        (by
          intro z hz
          rw [IntermediateField.mem_restrictScalars] at hz ⊢
          obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hz
          exact IntermediateField.algebraMap_mem _ c) a h2
      exact h3
    | insert s0 t hs0 ih =>
      intro M hM hLM halg
      obtain ⟨M1, hM1, hle1, halg1⟩ := hclos M (IntermediateField.adjoin K {s0}) hM.2
        (trdeg_adjoin_singleton_lt_aleph0 s0)
      have hMM1 : M ≤ M1 := le_sup_left.trans hle1
      have hs0M1 : s0 ∈ M1 := hle1 (le_sup_right (a := M) (IntermediateField.mem_adjoin_simple_self K s0))
      have hX1 : T.fl X ≤ M1 := by
        refine ih M1 hM1 (hLM.trans hMM1) fun a ha => ?_
        have h1 : IsAlgebraic ((IntermediateField.adjoin M ((insert s0 t : Finset Ω) : Set Ω)).restrictScalars K) a :=
          halg a ha
        have h2 := isAlgebraic_of_intermediateField_le₂ _ ((IntermediateField.adjoin M1 (t : Set Ω)).restrictScalars K) (by
          rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_adjoin,
            IntermediateField.adjoin_le_iff]
          intro z hz
          rcases hz with hz | hz
          · exact IntermediateField.subset_adjoin K _ (Or.inl (hMM1 hz))
          · rw [Finset.coe_insert] at hz
            rcases hz with rfl | hz
            · exact IntermediateField.subset_adjoin K _ (Or.inl hs0M1)
            · exact IntermediateField.subset_adjoin K _ (Or.inr hz)) a h1
        exact h2
      refine fieldOfPoint_le_of_isAlgebraic_adjoin hBc hHt hS0a hS0b hC0 hp hU T hT L X hpX M hM hLM s0 fun a ha => ?_
      have h1 : IsAlgebraic ((M ⊔ IntermediateField.adjoin K {s0} : IntermediateField K Ω)) a :=
        halg1 a (hX1 ha)
      have h2 := isAlgebraic_of_intermediateField_le₂ (M ⊔ IntermediateField.adjoin K {s0}) ((IntermediateField.adjoin M {s0}).restrictScalars K) (by
        refine sup_le (fun z hz => ?_) ?_
        · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin M {s0}) ⟨z, hz⟩
        · rw [IntermediateField.adjoin_le_iff]
          intro z hz
          rw [Set.mem_singleton_iff] at hz; subst hz
          exact IntermediateField.mem_adjoin_simple_self M z) a h1
      exact h2
  refine claim s L hL le_rfl fun a ha => ?_
  have hmem : a ∈ (IntermediateField.adjoin L (s : Set Ω)).restrictScalars K := by
    rw [← hs] at ha
    refine (IntermediateField.adjoin_le_iff.2 ?_) ha
    intro z hz
    exact IntermediateField.subset_adjoin L _ hz
  have : a = algebraMap (IntermediateField.adjoin L (s : Set Ω)) Ω ⟨a, hmem⟩ := rfl
  rw [this]
  exact isAlgebraic_algebraMap _

end PadicSections.G.Mv
