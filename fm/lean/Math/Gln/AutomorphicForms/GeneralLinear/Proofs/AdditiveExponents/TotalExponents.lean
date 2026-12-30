import Gln.AutomorphicForms.GeneralLinear.Proofs.AdditiveExponents.ExponentSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TotalAdditiveExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → EulerProductPoles.St_eul → EulerProductPoles.AllFieldsEulerProductRules → PairGroupings.MultisetTensorRulesAllFields → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ProductsFromTransfers.LebesgueMeasureSelfDual → DeepCharacters.HighlyRamifiedCharacterFamily → ArchimedeanParameters.GodementJacquetRamifiedTwist → LevelFunctionalEquation.St_set → GammaFactorIdentityDeterminesExponents → ExponentsOfRelatedForms → FormPairStatement → St_all := by
  intro hq1 hok heul _ hten heb hsd hdch hGA hset hdv hil hpr k _ _ _ _ A c d W Lc Ld L hgA hW hLc hLd hL
  rcases le_total c.n d.n with hle | hle
  · exact half hq1 hok heul heb hsd hdch hGA hset hdv hil hpr k A c d W Lc Ld L hgA hW hLc hLd hL hle
  · have hW' : IsWeakProduct d c W := hW.mono fun u ⟨a, b, h1, h2, h3⟩ => ⟨b, a, h2, h1, by rw [(hten k).comm]; exact h3⟩
    rw [half hq1 hok heul heb hsd hdch hGA hset hdv hil hpr k A d c W Ld Lc L hgA hW' hLd hLc hL hle]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Multiset.bind_map_comm]
    simp only [add_comm]

end GeneralLinearForms.Proofs₂.TotalAdditiveExponents
