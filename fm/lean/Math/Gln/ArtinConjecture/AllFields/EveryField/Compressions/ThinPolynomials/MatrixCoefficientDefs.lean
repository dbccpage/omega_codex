import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Linkage.CoefficientAnnihilator
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open IsLocalRing
variable {P B : Type*} [Monoid P] {U R : Type} [CommRing U] [CommRing R] [Ring B] [Algebra R B]

def ev (v : P → R) : MonoidAlgebra R P →ₗ[R] R := Finsupp.linearCombination R v ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
def mp (x : U →+* R) : MonoidAlgebra U P →+* MonoidAlgebra R P := MonoidAlgebra.mapRingHom P x

variable (v v' : B →ₗ[R] R) (g T : B)
structure IsCoef [IsLocalRing R] : Prop where
  one : v 1 = 1
  mul : ∀ x y, residue R (v (x * y)) = residue R (v x) * residue R (v y)
def Akin : Prop := ∃ α β, ∀ T, v' T = v (α * T * β)
structure IsRankOneElement : Prop where
  unit : IsUnit (v g)
  eq : ∀ x y, v (x * g * y) * v g = v (x * g) * v (g * y)
def form : R := v (g * T * g) * Ring.inverse (v (g * g))

end ArtinAllFields.EF.Rat.ThinPolynomials
