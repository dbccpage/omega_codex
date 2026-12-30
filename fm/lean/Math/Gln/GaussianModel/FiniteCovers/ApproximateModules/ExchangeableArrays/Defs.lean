import Gln.GaussianModel.FiniteCovers.ApproximateModules.Defs
import Gln.GaussianModel.Foundations.Galois.Label.JointLabel

namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Equiv

variable {K : Lin} [Tensor K]

structure IsArray (B : Spins) (U : Label K (ℕ → ℕ → Bool)) : Prop where
  lies (i k) : (U.map (· i k)).In (On (B.sites {i, k}))
  move (π : Perm ℕ) (i k) : (U.map (· i k)).image (perm (B.move π)) = U.map (· (π i) (π k))
  symm : ∀ᵐ h ∂U.law, ∀ i k, h i k = h k i

end FiniteCoverTheory.ApproximateModules
