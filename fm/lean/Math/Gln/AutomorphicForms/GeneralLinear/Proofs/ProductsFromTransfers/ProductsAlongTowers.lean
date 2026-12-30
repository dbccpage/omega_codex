import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductsAlongTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : RecurrencesAndSeparation.St_M → St_evT := by
  intro hM C hC hE F K _ _ _ _ _ _ hF hK
  obtain ⟨M, _, _, a, hG, ⟨g₀⟩, -⟩ := hM ℚ K
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  letI : Algebra F M := (g₀.toRingHom.comp (algebraMap F K)).toAlgebra
  have hCF : C F := hC.1 F
  have hCM : C M := hC.1 M
  refine ⟨hF, hE F K hCF hK, M, inferInstance, inferInstance, inferInstance,
    IsGalois.tower_top_of_isGalois ℚ F M, hE F M hCF hCM, ⟨{ g₀.toRingHom with commutes' := fun _ => rfl }⟩, ?_⟩
  intro g
  exact @hE K M _ _ _ _ g.toRingHom.toAlgebra hK hCM

end GeneralLinearForms.Proofs₂.ProductsAlongTowers
