import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriExponentUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem cnt {A : Type} [DecidableEq (A × ℂ)] [DecidableEq ℂ] (M : Multiset (A × ℂ)) (ξ : A) [DecidablePred fun x : A × ℂ => x.1 = ξ] (z : ℂ) : ((M.filter fun x => x.1 = ξ).map Prod.snd).count z = M.count (ξ, z) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    obtain ⟨a, w⟩ := x
    by_cases h1 : a = ξ
    · subst h1
      rw [Multiset.filter_cons_of_pos (p := fun x : A × ℂ => x.1 = a) M (show ((a, w) : A × ℂ).1 = a from rfl), Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
      by_cases h2 : z = w
      · subst h2; simp
      · have : (a, z) ≠ (a, w) := fun h => h2 (Prod.ext_iff.mp h).2
        simp [h2, this]
    · rw [Multiset.filter_cons_of_neg (p := fun x : A × ℂ => x.1 = ξ) M (show ¬ ((a, w) : A × ℂ).1 = ξ from h1), ih, Multiset.count_cons_of_ne]
      exact fun h => h1 (Prod.ext_iff.mp h).1.symm

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_q1 → GammaMultiplicativity.St_X3 → St_fix → ExistsTwistedOrder → TwistedOrderClassInvariance → LabelledPrincipalSeries.PrincipalSeriesListUnique := by
  intro hadl hq hX3 hfix hX1e hoxS k _ _ _ v ϖ t f g L L' hL hF hG hS
  haveI := hadl k
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hEig : Eigen f := hS.mono fun u ⟨a, ha, _⟩ => ⟨a, ha⟩
  have key : ∀ ξ : CharactersOfLevelTrivialAt v ϖ t, (((L : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).filter fun x => x.1 = ξ).map Prod.snd) = (((L' : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).filter fun x => x.1 = ξ).map Prod.snd) := by
    intro ξ
    obtain ⟨o, hO⟩ := hX1e k v ϖ t f ξ hL hEig
    have hO' := hoxS k v ϖ t f g ξ o hS hO
    refine hfix (q v) _ _ hq1 ?_ ?_ fun z hz => ?_
    · intro h0
      obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp h0
      exact hF.2.1 x (Multiset.mem_coe.mp (Multiset.mem_filter.mp hx).1) hx0
    · intro h0
      obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp h0
      exact hG.2.1 x (Multiset.mem_coe.mp (Multiset.mem_filter.mp hx).1) hx0
    · rw [cnt, cnt, cnt, cnt, Multiset.coe_count, Multiset.coe_count, Multiset.coe_count, Multiset.coe_count]
      have e1 := hX3 k v ϖ t f L ξ o hL hF hO z hz
      have e2 := hX3 k v ϖ t g L' ξ o hL hG hO' z hz
      convert e1.symm.trans e2
  ext ⟨ξ, z⟩
  rw [← cnt, ← cnt, key ξ]

end GeneralLinearForms.Proofs₂.IwahoriExponentUniqueness
