import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.ArtinianReduction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.UniformDetection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.Reciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

def adX {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) : Representation R₀ D.K.G (MatrixVectorAlgebra n R₀) where
  toFun g := LinearMap.mulLeftRight R₀ (X g, X g⁻¹)
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc]

def obstructionRep {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀] :
    Representation R₀ D.K.G (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :=
  (adX X).tprod (Representation.trivial R₀ D.K.G N₀)

end ArtinAllFieldsProofs.BasePointObstruction
