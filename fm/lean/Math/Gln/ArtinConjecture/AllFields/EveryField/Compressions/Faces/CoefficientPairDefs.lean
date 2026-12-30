import Mathlib
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
variable {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] {M M' : Type*} [Monoid M] [Monoid M']

def lin (g : A →+* R) (val : M → R) (F : MonoidAlgebra A M) : R := F.coeff.sum fun T a => g a * val T

structure Glue (g : A →+* R) (𝔭 : Ideal A) (val' : M' → R) (val : M → R) where
  G : Subalgebra A (MonoidAlgebra A M' × MonoidAlgebra A M)
  eq : ∀ x ∈ G, lin g val' x.1 = lin g val x.2
  left : ∀ T, ∃ c ∉ 𝔭, ∃ F, (.single T c, F) ∈ G
  right : ∀ T, ∃ c ∉ 𝔭, ∃ F, (F, .single T c) ∈ G

def Glue.Pair {g : A →+* R} {𝔭} {val' : M' → R} {val : M → R} (Γ : Glue g 𝔭 val' val) (y : A →+* R') (f' : M' → R') (f : M → R') : Prop :=
  ∀ x ∈ Γ.G, lin y f' x.1 = lin y f x.2

end ArtinAllFields.EF.Rat.CompressionFaces
