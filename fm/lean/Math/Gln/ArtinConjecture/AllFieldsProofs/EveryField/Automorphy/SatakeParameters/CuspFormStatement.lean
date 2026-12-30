import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def S5Form : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (π : AutomorphicTensorProduct.CF K), π.f.Unitary →
  ∃ f : RamanujanSelberg.Form K, f.n = π.rk ∧ ∀ v : RamanujanSelberg.Pl K, (π.f.loc v).Sph →
    ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ (AutomorphicTensorProduct.sat (π.f.loc v))

end ArtinAllFieldsProofs.EfAuto
