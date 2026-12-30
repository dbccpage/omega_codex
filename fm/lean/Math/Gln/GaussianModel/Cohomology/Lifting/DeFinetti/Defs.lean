import Gln.GaussianModel.Cohomology.Classes.Product.Sites

namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations.Laurent (OpField)
variable {k R Λ : Type} [Field k] [OpField R] [Algebra k R] [Ring Λ] [Algebra k Λ]

def Tame (j : R →ₐ[k] Λ) : Prop := ∃ (N : NeumannAlg k) (P : Pairing k R Λ N) (σ : R →ₐ[k] N), P.comap (.id k R) j = (Pairing.sites k R).map σ

end GaussianCohomology.DeFinettiTheory
