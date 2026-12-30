import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open NumberField IsDedekindDomain RamanujanSelberg Matrix Filter MeasureTheory
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RankZeroStage

theorem blockDiagonal_one_one {R : Type} [CommRing R] (i l : ℕ) : bl (1 : GL (Fin i) R) (1 : GL (Fin l) R) = 1 := by
  apply Units.ext
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) R) 0 0 (1 : Matrix (Fin l) (Fin l) R)) = 1
  rw [fromBlocks_one]
  ext a b
  simp [Matrix.one_apply]

theorem lo_one {R : Type} [CommRing R] {i l n : ℕ} (h : i + l = n) : lo h (1 : GL (Fin l) R) = 1 := by
  subst h
  exact blockDiagonal_one_one i l

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → LastStageCoefficientsVanish := by
  intro _ _ _ _ k _ _ _ _ v μ _ f φ c₀ i h α F c hPe e he
  obtain ⟨g, hg⟩ := hPe.ne
  obtain ⟨R, hR⟩ := (hPe.ser g).exists
  have h1 := hR e 1
  have hz : restrictToDetValuation e (TruncatedTraceCharacter₂ v 0 R) = 0 := by
    funext x
    unfold restrictToDetValuation
    rw [if_neg]
    · rfl
    · rw [Matrix.det_isEmpty, map_one, ← WithZero.exp_zero]
      intro hh
      have := WithZero.exp_injective hh
      omega
  have h0 : LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v 0 R)) (NormalizedBlockRestriction v h F g) 1 = 0 := by
    unfold LocalMatrixIntegral; rw [hz]; simp
  rw [h0] at h1
  have hL : NormalizedBlockRestriction v h F g 1 ≠ 0 := by
    unfold NormalizedBlockRestriction
    rw [lo_one, one_mul, map_one]
    simpa using hg
  exact (mul_eq_zero.mp h1.symm).resolve_right hL

end GeneralLinearForms.Proofs₂.RankZeroStage
