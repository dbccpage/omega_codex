import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TotallyRealAndCM

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.SolubleTowerOverTotallyReal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.FieldFamilies GeneralLinearForms.WeakTransferTowers

theorem main : WhittakerExponentBound.CMFieldQuadraticOverTotallyReal → SolubleTowerLemmas.St_q2 → ReachIffSolubleTowerOverTotallyReal := by
  intro hc hq K _ _
  refine ⟨⟨fun h 𝒯 h1 h2 => h 𝒯 (fun k _ _ hk => ?_) fun k L _ _ _ _ _ _ => h2 k L, fun h 𝒯 h1 h2 => h 𝒯 (fun k _ _ hk => h1 k (Or.inl hk)) fun k L _ _ _ _ _ _ => h2 k L⟩,
    fun C hC 𝒯 h1 _ => h1 K hC⟩
  rcases hk with hk | hk
  · exact h1 k hk
  · obtain ⟨F, _, _, hF, _, h⟩ := hc k
    obtain ⟨hg, hs⟩ := hq F k h
    exact h2 F k hs (h1 F hF)

end GeneralLinearForms.Proofs₂.SolubleTowerOverTotallyReal
