import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.FixedVectorEndomorphisms
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.IntegralRootGroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → WhittakerRays.LevelVectorsFiniteDimensional → FixedVectorsFiniteDimensional := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hadm1 k _ _ _ _ v f φ ϖ P hϖ hCl hsub
  obtain ⟨M, -, hM, -⟩ := GeneralLinearForms.Proofs₂.NewformConstruction.idele_full (hbas k) v ϖ
  have hfd := hadm1 k f φ {v} M hCl
  set V : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := {ψ | ψ ∈ spn {v} φ ∧ ∀ x ∈ P, ∀ y, ψ (y * finitePlaceEmbedding v x) = ψ y}
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨(spn {v} φ).add_mem h1 h3, fun x hx y => by simp only [Pi.add_apply, h2 x hx y, h4 x hx y]⟩
      zero_mem' := ⟨(spn {v} φ).zero_mem, fun _ _ _ => rfl⟩
      smul_mem' := by
        rintro r a ⟨h1, h2⟩
        exact ⟨(spn {v} φ).smul_mem r h1, fun x hx y => by simp only [Pi.smul_apply, h2 x hx y]⟩ } with hV
  have hle : V ≤ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (↑({v} : Finset (Pl k))) M ψ} := by
    rintro ψ ⟨h1, h2⟩
    refine Submodule.subset_span ⟨h1, ?_⟩
    rw [Finset.coe_singleton, hlevj k v f.n M ψ, hM]
    exact fun κ hκ g => h2 κ (hsub hκ) g
  exact ⟨V, @Submodule.finiteDimensional_of_le ℂ _ _ _ _ _ _ hfd hle, fun ψ => Iff.rfl⟩

end GeneralLinearForms.Proofs₂.IwahoriAdmissibility
