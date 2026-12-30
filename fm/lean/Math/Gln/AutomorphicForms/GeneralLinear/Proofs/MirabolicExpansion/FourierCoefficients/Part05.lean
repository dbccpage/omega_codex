import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

theorem orb_fin (hc : SymmetricFunctions.St_cos) (k : Type) [Field k] [NumberField k] (v : Pl k) (n i : ℕ) (ϖ : (v.adicCompletion k)ˣ)
    (hϖ : Unif v ϖ) (hi : i ≤ n) : (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hb⟩ := hc k v n i ϖ hϖ hi
  rw [← hb.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I => ((U I).finite_toSet.image (Prod.mk I))) ?_)
  rintro ⟨I, u⟩ ⟨-, hu⟩
  exact Set.mem_iUnion.2 ⟨I, u, hu, rfl⟩

theorem main : SymmetricFunctions.St_cos → St_co1 → CoefficientSatakeParameters := by
  intro hc h1 k _ _ _ n c φ p v a ⟨ha, hK, hH⟩
  obtain ⟨L, -, hL⟩ := (h1 k n c).clm p
  have key : ∀ y g, co c p φ (g * y) = L (RightTranslationOperator₂ y φ) g := fun y g => by
    rw [hL, ← (h1 k n c).rt]; rfl
  refine ⟨ha, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [← (h1 k n c).rt]
    congr 1
    funext y
    exact hK x hx y
  · have hf := orb_fin hc k v n i ϖ hϖ hi
    have e : ∑ h ∈ hf.toFinset, RightTranslationOperator₂ (finitePlaceEmbedding v h.out) φ = ((√(q v) ^ (i * (n - i)) * a.esymm i : ℂ)) • φ := by
      ext g'
      have := hH ϖ hϖ i hi g'
      rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at this
      rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      exact this
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    simp_rw [key]
    rw [← Finset.sum_apply, ← BoundedContinuousFunction.coe_sum, ← map_sum, e, map_smul, ← hL]
    rfl

end GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart
