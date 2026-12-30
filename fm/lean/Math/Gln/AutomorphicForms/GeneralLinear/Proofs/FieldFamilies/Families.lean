import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TotallyRealAndCM

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.WeakTransferTowers GeneralLinearForms.SatakeUniqueness GeneralLinearForms.SphericalVectors GeneralLinearForms.FieldFamilies

theorem main : NumberFieldPlaces.ComplexConjugationRules → ProductsFromTransfers.St_Ev → ProductsFromTransfers.St_Wide → St_base → ConjugationIffTotallyRealOrCM → CommonGaloisOverfield → St_box → ReachIffSolubleTowerOverTotallyReal → FieldFamiliesHold := by
  intro hcj hEv hWide hbase hc hclo hbox hrab hF0
  have ctl := hbase.2.2.2.1 hEv hWide hF0
  refine ⟨fun hE => ⟨fun k _ _ _ => ctl.1 hE k, fun _ _ _ _ _ _ _ _ => trivial, fun k k' _ _ _ _ _ _ => ?_, hE⟩,
    fun d hd hD => ⟨fun hE => ⟨fun k _ _ h => ctl.2 d hd hD k fun C h1 _ => h1 k (Or.inl h), ?_, ?_, hE⟩,
      fun hE => ⟨fun k _ _ h => ctl.2 d hd hD k fun C h1 _ => h1 k h, ?_, ?_, hE⟩⟩, hbox, hrab⟩
  · obtain ⟨L, i1, i2, hg, h1, h2, -, -⟩ := hclo k k'
    exact ⟨L, i1, i2, hg, trivial, h1, h2⟩
  · intro k K _ _ _ _ _ h
    haveI : IsTotallyReal K := h
    exact IsTotallyReal.of_algebra k K
  · intro k k' _ _ _ _ h h'
    obtain ⟨L, i1, i2, hg, h1, h2, h3, -⟩ := hclo k k'
    exact ⟨L, i1, i2, hg, h3 h h', h1, h2⟩
  · intro k K _ _ _ _ _ h
    exact (hc k).1 ((hcj k K).2.1 ((hc K).2 h))
  · intro k k' _ _ _ _ h h'
    obtain ⟨L, i1, i2, hg, h1, h2, -, h4⟩ := hclo k k'
    exact ⟨L, i1, i2, hg, (hc L).1 (h4 ((hc k).2 h) ((hc k').2 h')), h1, h2⟩

end GeneralLinearForms.Proofs₂.FieldFamilyExistence
