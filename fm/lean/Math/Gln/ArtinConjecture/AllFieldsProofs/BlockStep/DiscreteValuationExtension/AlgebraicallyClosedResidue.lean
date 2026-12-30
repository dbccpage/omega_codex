import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.ResidueClosure.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing

theorem exists_algClosed (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (g : V →+* W),
      Function.Injective g ∧ IsLocalHom g ∧ IsAlgClosed (ResidueField W) :=
  AlgClosedResidueField.exists_algClosed_aux V

end ArtinAllFieldsProofs.TraitExistence
