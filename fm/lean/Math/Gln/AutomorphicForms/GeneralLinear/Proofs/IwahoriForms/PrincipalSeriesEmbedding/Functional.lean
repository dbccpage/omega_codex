import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanLemmas
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → RecurrencesAndSeparation.St_lvl → FunctionalInTranslateSpan → St_ell := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hlvl hellS k _ _ _ _ v f α hα
  obtain ⟨hl, h0, g, hS, hI, hU⟩ := hα
  haveI := (hq k).2.1
  obtain ⟨w, a, h1, h2⟩ := hS.exists
  have hn : f.n = g.n := by rw [← h1.1, h2.1]
  obtain ⟨n, pos, φf, hf⟩ := f
  obtain ⟨n', pos', φg, hg⟩ := g
  simp only at hn
  subst hn
  have hEig : Eigen (⟨n, pos', φg, hg⟩ : Form k) := hS.mono fun u ⟨a, _, ha⟩ => ⟨a, ha⟩
  obtain ⟨φ', ⟨hc, hSg, hM⟩, hrel, -, hUE⟩ := hlvl k v ⟨n, pos', φg, hg⟩ hEig (hU 1 one_pos pos').1
  have hClf : InCuspidalClass ⟨n, pos, φf, hf⟩ φ' := by
    refine ⟨hc, ?_, hM⟩
    filter_upwards [hS, hSg] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
    have : a = a' := hsatU k ⟨n, pos', φg, hg⟩ u a a' x2 x3
    exact ⟨a, x1, this ▸ x4⟩
  have hIw : IsIwahoriFixed v φ' := by
    intro x hx hx' y
    have hact : ∀ F : G k n → ℂ, act (Finsupp.single (finitePlaceEmbedding v x : G k n) (1 : ℂ) - Finsupp.single 1 1) F = fun g0 => F (g0 * finitePlaceEmbedding v x) - F g0 := by
      intro F; funext g0
      rw [act, Finsupp.sum_sub_index (fun y a b => by ring), Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
      simp
    have h3 := hrel (Finsupp.single (finitePlaceEmbedding v x : G k n) (1 : ℂ) - Finsupp.single 1 1) (fun y' hy' => by
      have h4 := Finsupp.support_sub hy'
      rcases Finset.mem_union.mp h4 with h5 | h5
      · have := Finsupp.support_single_subset h5
        rw [Finset.mem_singleton.mp this]
        exact GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.on_jFin (hcmp k n) v x
      · have := Finsupp.support_single_subset h5
        rw [Finset.mem_singleton.mp this]
        exact ⟨map_one _, fun u _ => map_one _⟩) (by
      rw [hact]; funext g0
      show φg (g0 * finitePlaceEmbedding v x) - φg g0 = 0
      have h6 : φg (g0 * finitePlaceEmbedding v x) = φg g0 := hI x hx hx' g0
      rw [h6, sub_self])
    rw [hact] at h3
    exact sub_eq_zero.mp (congrFun h3 y)
  obtain ⟨ξ, -, F, hE⟩ := hellS k v ⟨n, pos, φf, hf⟩ α φ' hClf hIw (fun i hi hi' => hUE i _ (hU i hi hi')) hl h0
  exact ⟨ξ, F, hE⟩

end GeneralLinearForms.Proofs₂.PrincipalSeriesFunctional
