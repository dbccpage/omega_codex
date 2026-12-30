import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.Defs
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K
open scoped Classical
namespace ArtinGalois.T.Herm
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n]
  {X : CMTypeData k p} (W : Herm n X)

variable (n X) in
def chartCut : Coch n X →ₗ[complexPadicIntegers X.ι] Coch n X :=
  LinearMap.pi fun s => if ∀ i ∈ s, IsChart i then LinearMap.proj s else 0

def rhoCut (x : n → k) : Coch n X →ₗ[complexPadicIntegers X.ι] Coch n X := chartCut n X ∘ₗ W.rhoOnCochains x
def geoCut (g : W.U) : Coch n X →ₗ[complexPadicIntegers X.ι] Coch n X := chartCut n X ∘ₗ W.geometricActionOnCochains g
def rhoOnOmega (x : n → k) : W.ω →ₗ[complexPadicIntegers X.ι] W.ω := W.onω (W.rhoCut x)
def geometricActionOnOmega (g : W.U) : W.ω →ₗ[complexPadicIntegers X.ι] W.ω := W.onω (W.geoCut g)
def Fixed (Λ : Submodule (𝓞 k) (n → k)) (φ : W.ω) : Prop := ∀ x ∈ Λ, W.rhoOnOmega x φ = φ
end ArtinGalois.T.Herm
