import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.FixedVectorEndomorphisms
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriHeckeLinearity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem On_mul {k : Type} [Field k] [NumberField k] {n : ℕ} (T : Finset (Pl k)) (y y' : G k n) (h : IsTrivialOffPlaces T y) (h' : IsTrivialOffPlaces T y') : IsTrivialOffPlaces T (y * y') :=
  ⟨by rw [map_mul, h.1, h'.1, one_mul], fun u hu => by rw [map_mul, h.2 u hu, h'.2 u hu, one_mul]⟩

theorem translateSpan_le_of_mem₃ {k : Type} [Field k] [NumberField k] {n : ℕ} (T : Finset (Pl k)) (φ ψ : G k n → ℂ) (hψ : ψ ∈ spn T φ) : spn T ψ ≤ spn T φ := by
  rw [spn, Submodule.span_le]
  rintro F ⟨y, hy, rfl⟩
  set Ry : (G k n → ℂ) →ₗ[ℂ] (G k n → ℂ) := { toFun := fun F g => F (g * y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } with hRy
  have h1 : (spn T φ).map Ry ≤ spn T φ := by
    rw [spn, Submodule.map_span_le]
    rintro F' ⟨y', hy', rfl⟩
    exact Submodule.subset_span ⟨y * y', On_mul T y y' hy hy', by funext g; simp [hRy, mul_assoc]⟩
  exact h1 ⟨ψ, hψ, rfl⟩

theorem Uo_map_add {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F F' : G k n → ℂ) : IwahoriHeckeOperator₆ v ϖ i (F + F') = IwahoriHeckeOperator₆ v ϖ i F + IwahoriHeckeOperator₆ v ϖ i F' := by
  haveI : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  funext g
  simp only [IwahoriHeckeOperator₆, Pi.add_apply]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

theorem Uo_map_smul {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (r : ℂ) (F : G k n → ℂ) : IwahoriHeckeOperator₆ v ϖ i (r • F) = r • IwahoriHeckeOperator₆ v ϖ i F := by
  funext g
  simp only [IwahoriHeckeOperator₆, Pi.smul_apply, smul_eq_mul]
  exact (mul_finsum _ _).symm

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → IwahoriOperatorPreservesFixed → IwahoriOperatorsCommute₂ → IwahoriEndomorphismsCommute := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT huI1 huI2 k _ _ v n ϖ φ V hϖ hV
  have hmem : ∀ (a : Fin n) (ψ : V), IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ.1 ∈ V := by
    intro a ψ
    obtain ⟨h1, h2⟩ := (hV ψ.1).mp ψ.2
    obtain ⟨k1, k2, -⟩ := huI1 k v n ϖ (a.val + 1) ψ.1 hϖ a.isLt h2
    exact (hV _).mpr ⟨translateSpan_le_of_mem₃ {v} φ ψ.1 h1 k2, k1⟩
  refine ⟨fun a => { toFun := fun ψ => ⟨IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ.1, hmem a ψ⟩, map_add' := fun x y => Subtype.ext (Uo_map_add v ϖ _ _ _), map_smul' := fun r x => Subtype.ext (Uo_map_smul v ϖ _ r _) }, fun a b => ?_, fun a ψ => rfl⟩
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  exact huI2 k v n ϖ (a.val + 1) (b.val + 1) ψ.1 hϖ a.isLt b.isLt ((hV ψ.1).mp ψ.2).2

end GeneralLinearForms.Proofs₂.IwahoriHeckeLinearity
