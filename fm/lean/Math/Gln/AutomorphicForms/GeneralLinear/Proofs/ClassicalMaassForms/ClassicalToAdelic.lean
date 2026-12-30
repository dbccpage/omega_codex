import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassClassicalToAdelic
open GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → InfinitesimalCharacterSumZero → ClassicalCuspFunctionProperties → St_ad → SphericalCuspFormOfAdelicMaass → St_fS → St_q2 → St_Cl := by
  intro hb hgl htr hcf had heg hfS hq2 n N l φ hM
  obtain ⟨hn, hN, hC, hI⟩ := hM
  haveI : AdeleTopologyProperties ℚ := hb.adl ℚ
  obtain ⟨_, _, _, hsc, _⟩ := hcf n N φ hC
  have hs : l.sum = 0 := htr n φ l hI hC.ne hsc
  refine ⟨hs, ?_⟩
  let τ : ℚ →+* ℂ := algebraMap ℚ ℂ
  obtain ⟨e, _⟩ := hgl ℚ τ
  obtain ⟨M, Φ, hMd, hpv, hA, hne⟩ := had n N l φ τ e ⟨hn, hN, hC, hI⟩
  obtain ⟨ψ, hcusp, hsat, hrot, hinf⟩ := heg n τ e M l Φ hn hMd hs hA hne
  obtain ⟨S, hS⟩ := hfS N hN
  have hs' : ∀ v, v ∉ S → ∃ a, Sat v ψ a := fun v hv => hsat v (by rw [hpv v]; exact (hS v).2 hv)
  refine ⟨⟨n, hn, ψ, hcusp⟩, S, fun v => if h : v ∉ S then (hs' v h).choose else 0, rfl, fun v => (hS v).1, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    exact (hs' v hv).choose_spec
  · intro τ'
    exact ⟨fun e' => (hq2 n τ e ψ).2 hrot _ e', (hq2 n τ e ψ).1 l hinf τ'⟩

end GeneralLinearForms.Proofs₂.MaassClassicalToAdelic
