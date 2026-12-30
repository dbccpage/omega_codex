import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesEmbeddingThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → CharacterAgreesOnUnits := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT k _ _ v ϖ t ξ hL h1
  obtain ⟨hϖ, ht0, ht1⟩ := hL
  set o : (v.adicCompletion k)ˣ →* Multiplicative ℤ := (WithZero.unitsWithZeroEquiv (α := Multiplicative ℤ)).toMonoidHom.comp
    (Units.map ((Valued.v : Valuation (v.adicCompletion k) (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom)) with ho
  have hov : ∀ x : (v.adicCompletion k)ˣ, ((o x : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = Valued.v x.val := by
    intro x
    simp only [ho, MonoidHom.comp_apply]
    exact WithZero.coe_unitsWithZeroEquiv_eq_units_val _
  have hunit : ∀ x : (v.adicCompletion k)ˣ, ‖x.val‖ = 1 → o x = 1 := by
    intro x hx
    have h2 : Valued.v x.val = 1 := by
      have := (((hbas k).nrm v x.val).2.1 0).mpr (by simpa using hx)
      simpa using this
    have h3 := hov x
    rw [h2] at h3
    exact WithZero.coe_injective (h3.trans WithZero.coe_one.symm)
  have hoϖ : o ϖ = Multiplicative.ofAdd (-1 : ℤ) := by
    have h3 := hov ϖ
    rw [hϖ] at h3
    exact WithZero.coe_injective h3
  set ξ₀ : (v.adicCompletion k)ˣ →* ℂˣ := ξ * ((zpowersHom ℂˣ (ξ ϖ)).comp o) with hξ₀
  have happ : ∀ x, ξ₀ x = ξ x * zpowersHom ℂˣ (ξ ϖ) (o x) := fun x => rfl
  have hu : ∀ x : (v.adicCompletion k)ˣ, ‖x.val‖ = 1 → ξ₀ x = ξ x := by
    intro x hx; rw [happ, hunit x hx, map_one, mul_one]
  refine ⟨⟨ξ₀, ?_, fun x hx => ?_⟩, hu⟩
  · rw [happ, hoϖ, zpowersHom_apply, toAdd_ofAdd, zpow_neg_one, mul_inv_cancel]
  · have hx1 : ‖x.val‖ = 1 := by
      have hlt : ‖x.val - 1‖ < 1 := lt_of_le_of_lt hx ht1
      have a1 : ‖x.val‖ ≤ 1 := by
        have := (((hbas k).nrm v (x.val - 1)).2.2 1).2
        rw [sub_add_cancel, norm_one] at this
        exact this.trans (max_le hlt.le le_rfl)
      have a2 : 1 ≤ ‖x.val‖ := by
        by_contra hcon
        have hx2 : ‖x.val‖ < 1 := not_le.mp hcon
        have := (((hbas k).nrm v x.val).2.2 (-(x.val - 1))).2
        rw [show x.val + -(x.val - 1) = 1 by ring, norm_one, norm_neg] at this
        exact absurd this (not_le.mpr (max_lt hx2 hlt))
      linarith
    rw [hu x hx1, h1 x hx]

end GeneralLinearForms.Proofs₂.PrincipalSeriesEmbeddingThird
