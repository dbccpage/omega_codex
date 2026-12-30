import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureInductionStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : St_mat → ReductionTheoryDef4 → St_cont → ColumnStepIteratedIntegral → ColumnStepConjugationModuli → ColumnStepTranslationInvariance → ColumnStepFundamentalDomain → ColumnMeasureInductionStep := by
  intro hM hQ _ hA hC hL hU k _ _ _ n l ν B hl hZ
  obtain ⟨_, hae, hmB, hone, hzB, hom, _⟩ := hA k n l ν B hl hZ
  have hL' := hL k n l ν B hl hZ
  have hC' := hC k n l ν B hl hZ
  have hU' := hU k n l ν B hl hZ
  have : Countable {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ} := by
    have := (hQ k n 0).1
    exact Function.Injective.countable (f := fun γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ} =>
      (⟨γ.1, ((hM k n).z0 γ.1).1.1 γ.2.1⟩ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}))
      (fun a b h => Subtype.ext (congrArg (fun x : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ} => x.1) h))
  refine ⟨?_, hae, fun z hz => (hL'.1 z hz).1, fun z hz => (hL'.1 z hz).2, hL'.2, hC'.1, hC'.2, hmB, hone, hom, hzB, hU'⟩
  refine Measure.sigmaFinite_of_countable (S := insert {g | ¬ IsUnipotentTrivialColumns₂ l g}
    (Set.range fun γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ} => (rat γ.1 * ·) ⁻¹' columnStepDomain l B)) ((Set.countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨γ, rfl⟩)
    · rw [ae_iff.1 hae]
      exact ENNReal.zero_lt_top
    · have hz : IsUnipotentTrivialColumns₂ l (rat γ.1 : G k n) := (((hM k n).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ.1).2.2.2 l γ.2
      rw [← Measure.map_apply (continuous_const_mul _).measurable hmB, (hL'.1 _ hz).1, hone]
      exact ENNReal.one_lt_top
  · ext g
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases h : IsUnipotentTrivialColumns₂ l g
    · obtain ⟨γ, hγ, _⟩ := hU' g h
      exact ⟨_, Set.mem_insert_of_mem _ ⟨γ, rfl⟩, hγ⟩
    · exact ⟨_, Set.mem_insert _ _, h⟩

end GeneralLinearForms.Proofs₂.UnipotentMeasureInductionStep
