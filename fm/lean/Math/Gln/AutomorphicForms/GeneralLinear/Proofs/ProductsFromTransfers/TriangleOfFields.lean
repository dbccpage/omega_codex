import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangleOfFields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : RecurrencesAndSeparation.GaloisStepEmbedding → St_tri := by
  intro hMg d hd hF F K _ _ _ _ _ hs hP
  obtain ⟨M, i1, i2, i3, hG, hFM, hne, hg⟩ := hMg d hd F K hs
  refine ⟨hP, hF F K hs, M, i1, i2, i3, hG, hF F M hFM, hne, fun g => ?_⟩
  let _ := g.toRingHom.toAlgebra
  exact hF K M (hg g)

end GeneralLinearForms.Proofs₂.TriangleOfFields
