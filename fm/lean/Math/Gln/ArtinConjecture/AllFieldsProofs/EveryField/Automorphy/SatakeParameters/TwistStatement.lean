import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def S5Twist : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (z : ℂ) (v : AutomorphicTensorProduct.Pl E),
  0 < n → (π.loc v).Sph →
    ((π.twAbs z).loc v).Sph ∧ AutomorphicTensorProduct.sat ((π.twAbs z).loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z))

end ArtinAllFieldsProofs.EfAuto
