import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.SolubleExtensions.GaloisClosure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductsOverExtensions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : St_9b → St_9s → St_Wide := by
  intro h9b h9s hF d hd hD
  refine ⟨?_, ?_, ?_⟩
  · intro k K _ _ _ _ _ _ hsol hk C h1 h2
    exact h2 k K (Or.inl ⟨inferInstance, hsol⟩) (hk C h1 h2)
  · intro k _ _ hk
    have hc : CyP k := hk CyP (fun k' _ _ h => h9b hF k' (fun 𝒯 h1 _ => h1 k' h))
      (fun k' K' _ _ _ _ _ hs => h9s d hd hD k' K' hs)
    exact hc {1} k (IsCyclotomicExtension.singleton_one_of_bot_eq_top (Subsingleton.elim _ _))
  · intro k K _ _ _ _ _ _ _ hp
    exact hD k K (Or.inl ⟨inferInstance, PrimeDegreeExtensionProof.solv k K (Or.inr hp)⟩)

end GeneralLinearForms.Proofs₂.ProductsOverExtensions
