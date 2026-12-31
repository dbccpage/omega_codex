import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ConjugationDuality
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.TorusEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.HaarModulus.LocalNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.IwahoriConjugateCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.IwahoriForms

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem characterList_map_inv_conj (B : AdeleComponentProperties k) (h1 : ∀ (ξ : CharactersOfLevelTrivialAt v ϖ t) x, ‖((ξ.1 x : ℂˣ) : ℂ)‖ = 1) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (i : ℕ) (s : (v.adicCompletion k)ˣ) :
    chL (L.map fun x => (x.1⁻¹, conj x.2)) i s = conj (chL L i s) := by
  obtain ⟨j, hj⟩ := GeneralLinearForms.Proofs₂.AdelicHaarModulus.norm_pow B v s.val s.ne_zero
  have e1 : (L.map fun x : CharactersOfLevelTrivialAt v ϖ t × ℂ => (x.1⁻¹, conj x.2)).getD i (1, 1) = ((L.getD i (1, 1)).1⁻¹, conj (L.getD i (1, 1)).2) := by
    have := List.getD_map (l := L) (n := i) (d := ((1, 1) : CharactersOfLevelTrivialAt v ϖ t × ℂ)) (fun x : CharactersOfLevelTrivialAt v ϖ t × ℂ => (x.1⁻¹, conj x.2))
    simpa using this
  have e2 : ((L.map fun x : CharactersOfLevelTrivialAt v ϖ t × ℂ => (x.1⁻¹, conj x.2)).map Prod.snd).getD i 1 = conj ((L.map Prod.snd).getD i 1) := by
    have a := List.getD_map (l := L.map fun x : CharactersOfLevelTrivialAt v ϖ t × ℂ => (x.1⁻¹, conj x.2)) (n := i) (d := ((1, 1) : CharactersOfLevelTrivialAt v ϖ t × ℂ)) Prod.snd
    have b := List.getD_map (l := L) (n := i) (d := ((1, 1) : CharactersOfLevelTrivialAt v ϖ t × ℂ)) Prod.snd
    rw [show (1 : ℂ) = ((1, 1) : CharactersOfLevelTrivialAt v ϖ t × ℂ).2 from rfl, a, b, e1]
  unfold chL LocalZetaFunction.chX
  rw [GeneralLinearForms.Proofs₂.GammaLimitFunction.unramifiedCharacter_eq_zpow _ _ _ j hj, GeneralLinearForms.Proofs₂.GammaLimitFunction.unramifiedCharacter_eq_zpow _ _ _ j hj]
  beta_reduce
  rw [e1, e2, map_mul, map_zpow₀]
  congr 1
  show (((((L.getD i (1, 1)).1⁻¹ : CharactersOfLevelTrivialAt v ϖ t).1 s : ℂˣ)) : ℂ) = conj ((((L.getD i (1, 1)).1.1 s : ℂˣ)) : ℂ)
  rw [← Complex.inv_eq_conj (h1 _ _)]
  simp

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → LocalCharactersFiniteUnitary → ConjugateOfInducedFunction := by
  intro _ _ _ hb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx k _ _ v ϖ t n L F hL hF y s g hy
  show conj (F (y * dg s * g)) = _ * conj (F g)
  rw [hF y s g hy, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, characterList_map_inv_conj (hb k) (hx k v ϖ t hL).2]

end GeneralLinearForms.Proofs₂.IwahoriConjugateCharacters
