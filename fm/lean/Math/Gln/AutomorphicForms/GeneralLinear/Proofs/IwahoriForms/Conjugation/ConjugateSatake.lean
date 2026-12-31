import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateSatakeParameters₂
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

theorem esymm_map_conj (a : Multiset ℂ) (i : ℕ) : (a.map fun z => conj z).esymm i = conj (a.esymm i) := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun s _ => by simp only [Function.comp]; rw [map_multiset_prod]
theorem fs {ι : Sort*} (f : ι → ℂ) : ∑ᶠ i, conj (f i) = conj (∑ᶠ i, f i) :=
  ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).injective f).symm
theorem fsm {ι : Type} (s : Set ι) (f : ι → ℂ) : ∑ᶠ i ∈ s, conj (f i) = conj (∑ᶠ i ∈ s, f i) := by
  rw [← fs]; exact finsum_congr fun i => fs _

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → ConjugateSatakeParameters := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ v n φ
  have inj : ∀ x y : ℂ, conj x = conj y ↔ x = y := fun x y => (starRingEnd ℂ).injective.eq_iff
  constructor
  · rintro a ⟨h1, h2, h3⟩
    refine ⟨by rw [Multiset.card_map, h1], fun κ hκ g => congrArg conj (h2 κ hκ g), fun ϖ hϖ i hi g => ?_⟩
    have := congrArg conj (h3 ϖ hϖ i hi g)
    unfold hecke at this ⊢
    rw [fsm, this, esymm_map_conj]
    simp only [map_mul, map_pow, Complex.conj_ofReal]
  · rintro i c ⟨h1, h2, ϖ, hϖ, h3⟩
    refine ⟨?_, fun x g => congrArg conj (h2 x g), ϖ, hϖ, fun g => ?_⟩
    · simpa only [inj] using h1
    · rw [fs, h3 g, map_mul]

end GeneralLinearForms.Proofs₂.ConjugateSatakeParameters₂
