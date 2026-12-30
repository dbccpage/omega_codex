import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ResidueField
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.LocalIntegers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalResidueRepresentatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem le_exp_neg_one (y : WithZero (Multiplicative ℤ)) (h : y < 1) : y ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : y = 0
  · rw [h0]; exact zero_le'
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

theorem valued_algebraMap_ringOfIntegers {k : Type} [Field k] [NumberField k] (v : Pl k) (o : 𝓞 k) : Valued.v (algebraMap (𝓞 k) (v.adicCompletion k) o) = v.valuation k (algebraMap (𝓞 k) k o) := by
  rw [IsScalarTower.algebraMap_apply (𝓞 k) k (v.adicCompletion k)]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_res := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ v
  have lt1 : ∀ x : v.adicCompletion k, ‖x‖ < 1 ↔ Valued.v x < 1 := fun x => Valued.toNormedField.norm_lt_one_iff
  have outmem : ∀ r : 𝓞 k, Valued.v (algebraMap (𝓞 k) (v.adicCompletion k) r - algebraMap (𝓞 k) (v.adicCompletion k) (Ideal.Quotient.mk v.asIdeal r).out) < 1 := by
    intro r
    rw [← map_sub, valued_algebraMap_ringOfIntegers, HeightOneSpectrum.valuation_lt_one_iff_mem, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  refine ⟨Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot, fun o => ?_, fun x hx => ?_, fun o o' h => ?_, fun ϖ x hϖ hx => ?_⟩
  · rw [Valued.toNormedField.norm_le_one_iff, valued_algebraMap_ringOfIntegers]
    exact v.valuation_le_one o
  · obtain ⟨ϖ, hϖ⟩ := exUnif v
    obtain ⟨r, hr⟩ := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.approxE (hbas k) v x (Valued.toNormedField.norm_le_one_iff.mp hx) ϖ ϖ.ne_zero (by
      rw [hϖ, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)) 1
    have hr' : Valued.v (x - algebraMap (𝓞 k) (v.adicCompletion k) r) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 k) k (v.adicCompletion k)]
      refine lt_of_le_of_lt hr ?_
      rw [hϖ]
      simp only [Nat.cast_one, max_self]
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)
    refine ⟨Ideal.Quotient.mk v.asIdeal r, ?_⟩
    rw [lt1]
    have e : x - algebraMap (𝓞 k) (v.adicCompletion k) (Ideal.Quotient.mk v.asIdeal r).out =
        (x - algebraMap (𝓞 k) (v.adicCompletion k) r) + (algebraMap (𝓞 k) (v.adicCompletion k) r - algebraMap (𝓞 k) (v.adicCompletion k) (Ideal.Quotient.mk v.asIdeal r).out) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hr' (outmem r))
  · rw [lt1, ← map_sub, valued_algebraMap_ringOfIntegers, HeightOneSpectrum.valuation_lt_one_iff_mem, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at h
    exact h
  · rw [(((hbas k).nrm v x).2.2 ϖ.val).1, hϖ]
    exact le_exp_neg_one _ ((lt1 x).mp hx)

end GeneralLinearForms.Proofs₂.LocalResidueRepresentatives
