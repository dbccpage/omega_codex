import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
namespace ArtinGalois.ZZ
def DatumFormWeights : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) n (χ : ArtinGalois.Fam.Arith D) φ π, ArtinGalois.Fam.IsForm n χ φ →
  (∀ τ, χ.m τ = 0) → IsOf π φ → HasWeights₂ π D.K fun _ (i : Fin D.N) => (J.κ : ℤ) * ((J.b : ℤ) - i.val)
def DatumFormWeightsOfExtra : Prop := Extra → FIn → DatumFormWeights
def CommensurableLatticeOfWeights : Prop := LatEx → DatumFormWeights → CommensurableTensorLatticeExists
end ArtinGalois.ZZ
