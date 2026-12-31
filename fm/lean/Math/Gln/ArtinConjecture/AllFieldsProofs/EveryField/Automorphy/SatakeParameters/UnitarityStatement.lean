import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def S5Unit : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (π : AutomorphicTensorProduct.CF E) (v : AutomorphicTensorProduct.Pl E),
  (π.f.loc v).Sph → (∀ a ∈ AutomorphicTensorProduct.sat (π.f.loc v), ‖a‖ = 1) → π.f.Unitary

end ArtinAllFieldsProofs.EfAuto
