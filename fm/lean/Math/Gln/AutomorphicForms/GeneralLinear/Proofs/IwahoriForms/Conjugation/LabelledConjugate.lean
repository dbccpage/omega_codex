import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriComplexConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem act_conj {H : Type} [Group H] (m : H →₀ ℂ) (Φ : H → ℂ) : act m (fun g => conj (Φ g)) = fun g => conj (act (m.mapRange conj (map_zero _)) Φ g) := by
  funext g
  simp only [act]
  rw [Finsupp.sum_mapRange_index (fun a => by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun y _ => by simp

theorem aJ_conj_eq_conj_mapRange {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) :
    LocalZetaFunction.aJ v m (fun g => conj (Φ g)) = fun g => conj (LocalZetaFunction.aJ v (m.mapRange conj (map_zero _)) Φ g) := by
  rw [LocalZetaFunction.aJ, act_conj, LocalZetaFunction.aJ, Finsupp.mapDomain_mapRange _ _ _ _ (fun a b => map_add _ a b)]

theorem conj_zero {X : Type} (a : X → ℂ) : (fun g => conj (a g)) = 0 ↔ a = 0 :=
  ⟨fun h => funext fun g => by simpa using congrFun h g, fun h => by rw [h]; funext g; simp⟩

theorem main : NumberFieldPlaces.St_q1 → ConjugateOfInducedFunction → ConjugationMapsClassToClass → LabelledPrincipalSeries.PrincipalSeriesListConj := by
  intro hq hxbL hclB k _ _ _ v ϖ t f g L hL hF hpar
  haveI := (hq k).2.1
  obtain ⟨w, a, h1, h2⟩ := hpar.exists
  have hn : f.n = g.n := by rw [← h1.1, ← h2.1, Multiset.card_map]
  obtain ⟨n, pos, φf, hf⟩ := f
  obtain ⟨n', pos', φg, hg⟩ := g
  simp only at hn
  subst hn
  obtain ⟨hl, h0, φ, F, hCl, hF0, ⟨hInd, ⟨t', ht', hLj⟩, hrel⟩, hrel'⟩ := hF
  refine ⟨by rw [List.length_map]; exact hl, ?_, fun g => conj (φ g), fun g => conj (F g), hclB k n pos φf φg hf hg φ hpar hCl, fun h => hF0 ((conj_zero F).mp h),
    ⟨hxbL k v ϖ t n L F hL hInd, ⟨t', ht', fun κ hκ g => congrArg (starRingEnd ℂ) (hLj κ hκ g)⟩, fun m hm => ?_⟩, fun m hm => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa using h0 y hy
  · rw [act_conj, conj_zero] at hm
    rw [aJ_conj_eq_conj_mapRange, conj_zero]
    exact hrel _ hm
  · rw [aJ_conj_eq_conj_mapRange, conj_zero] at hm
    rw [act_conj, conj_zero]
    exact hrel' _ hm

end GeneralLinearForms.Proofs₂.IwahoriComplexConjugation
