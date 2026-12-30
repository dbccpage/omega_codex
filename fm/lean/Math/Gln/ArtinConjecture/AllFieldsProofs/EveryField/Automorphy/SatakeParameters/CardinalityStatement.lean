import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def S5Card : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (v : AutomorphicTensorProduct.Pl E),
  0 < n → (π.loc v).Sph → (AutomorphicTensorProduct.sat (π.loc v)).card = n

end ArtinAllFieldsProofs.EfAuto
