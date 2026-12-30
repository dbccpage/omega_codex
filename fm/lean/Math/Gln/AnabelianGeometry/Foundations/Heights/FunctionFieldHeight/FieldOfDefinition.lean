import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.AutomorphismDegree
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.BezoutCount
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.BezoutDegree

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₃ {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] :
    ∀ a : Ω, IsAlgebraic k a → a ∈ Set.range (algebraMap k Ω) := by
  intro a ha
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k {a}) :=
    IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  have h1 := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {a})
  have h2 : a ∈ (⊥ : IntermediateField k Ω) := h1 ▸ IntermediateField.mem_adjoin_simple_self k a
  exact IntermediateField.mem_bot.1 h2

theorem exists_isFunField_containing_fieldOfDefinition {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (τ : Ω) (hτ : Transcendental k τ) (y : T.M)
    (hy : IsAlgebraicOverSimpleExtension k T τ y) :
    ∃ E : IntermediateField k Ω, IsFunField k E ∧ τ ∈ E ∧ (∀ a ∈ T.fl y, a ∈ E) := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨s, hs⟩ := hT.o5a y
  refine ⟨IntermediateField.adjoin k (insert τ (s : Set Ω)), ?_, ?_, ?_⟩
  · have hA := MarkedLineValuations.isFunField_adjoin_transcendental₂ (mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₃ (k := k) (Ω := Ω)) hτ
    have hle : IntermediateField.adjoin k {τ} ≤ IntermediateField.adjoin k (insert τ (s : Set Ω)) :=
      IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
    refine AdjoinRelativeDegree.fun_le hA hle ?_
    rw [MarkedLineValuations.relfinrank_adjoin_eq_finrank_adjoin τ _ (Set.mem_insert _ _)]
    have : FiniteDimensional (IntermediateField.adjoin k {τ})
        (IntermediateField.adjoin (IntermediateField.adjoin k {τ}) (insert τ (s : Set Ω))) := by
      refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
      rcases hx with rfl | hx
      · exact isIntegral_algebraMap (x := (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ :
          IntermediateField.adjoin k {x}))
      · have : x ∈ T.fl y := by
          rw [← hs]; exact IntermediateField.subset_adjoin _ _ hx
        exact (hy x this).isIntegral
    exact (Module.finrank_pos).ne'
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  · intro a ha
    have hle : T.fl y ≤ (IntermediateField.adjoin k (insert τ (s : Set Ω))).restrictScalars K := by
      rw [← hs, IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.mem_restrictScalars K).2
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hx))
    exact (IntermediateField.mem_restrictScalars K).1 (hle ha)

end PadicSections.G.ZarhinThetaJacobians
