import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeClassFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem cont_up {m n : ℕ} (h : m ≤ n) : Continuous (up h : G k m → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) n m * (g - 1) * (inc (Ad k) n m)ᵀ : Matrix (Fin n) (Fin n) (Ad k))
  fun_prop)

theorem gauge_of_uniform {m : ℕ} {W : G k (m + 1) → ℂ} {a : G k m → ℂ} (h1 : (1 : G k (m + 1)) ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))))
    (hW : Continuous W) (ha : Continuous a) (hU : GgU fun o' => rs (fun g => W (g * o')) a) : IsGaugeDominated (rs W a) := by
  refine ⟨show Continuous fun h => W (up m.le_succ h) * a h from (hW.comp (cont_up m.le_succ)).mul ha, ?_⟩
  obtain ⟨r, hr⟩ := hU
  refine ⟨r, fun C N => ?_⟩
  obtain ⟨M, B, hMB⟩ := hr 2 C N
  refine ⟨M, B, fun y t o hy ho => ?_⟩
  simpa using hMB 1 h1 y t o hy ho

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_fam → ConverseTheoremPreliminaries.GaugeBoundPassesToDual → ConverseTheoremPreliminaries.RankinSelbergUniformGauge → WhittakerProductGauge → WhittakerRestrictionGauge₂ := by
  intro hb hfam hgdu hgw hgwF k _ _ _ m S a sh w a₁ b₁ hU hS hw ha hbw
  have h1 : (1 : G k (m + 1)) ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))) := mem_of_mem_nhds (hb.om k (m + 1)).nhd
  obtain ⟨hG, hF, _⟩ := hgwF k (m + 1) S a sh w hU hS hw
  have hG' := hgdu k (m + 1) S _ hG
  have hF' := (hfam k S 1).1 (m + 1) _ hF
  obtain ⟨hac, hU1⟩ := hgw k m S 1 1 _ a₁ hG hF ha
  obtain ⟨hbc, hU2⟩ := hgw k m S (-1) (-1) _ b₁ hG' hF' hbw
  exact ⟨gauge_of_uniform h1 hG.1 hac hU1, (hfam k S 1).2 m _ a₁ hF ha, gauge_of_uniform h1 hG'.1 hbc hU2, (hfam k S (-1)).2 m _ b₁ hF' hbw⟩

end GeneralLinearForms.Proofs₂.GaugeClassFamilies
