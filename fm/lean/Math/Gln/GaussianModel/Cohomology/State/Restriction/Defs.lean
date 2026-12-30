import Gln.GaussianModel.Cohomology.GenericBundles.Defs
import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms
import Gln.GaussianModel.Cohomology.Window.Main
import Gln.GaussianModel.Cohomology.Classes.Product.Ring

namespace GaussianCohomology.State
open RamanujanBound Variety GaussianFoundations.Laurent Formula Angles Window TensorProduct Finset
open Algebra.TensorProduct (includeLeft)
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {r L n : ℕ} {X : Variety k} [X.Projective] [X.IsSmooth] {S : X.System (Fin (r + 1))}

structure Restricted (K : GenericBundleRepresentationTester k R r L) (W : Window X (Ray.Alg S n)) where
  V : Submodule R R
  (p q : R)
  definable : Definable (words K.z (.range (algebraMap k R))) V
  moderate : Moderate (ratWords K.S K.z) K.pos K.neg 6 0 ⊤ V
  presents : Presents ⊤ V p q
  ρ : Ray.Alg S n ⊗[k] Ray.Alg S n →ₐ[k] R
  word (b : Ray.Alg S n) : ∃ y ∈ words K.z (.range (algebraMap k R)), y * q = q * ρ (b ⊗ₜ 1)
  hom_e {i : ℕ} : i ∈ Ioc 0 n → K.e i * q = (∑ a ∈ Ioc 0 n, K.e a) * q * ρ (1 ⊗ₜ (Ray.univ S n).e i)
  hom_x (s : Fin (r + 1)) : (∑ a ∈ Ioc 0 n, K.e a) * K.x s * (∑ a ∈ Ioc 0 n, K.e a) * q = (∑ a ∈ Ioc 0 n, K.e a) * q * ρ (1 ⊗ₜ (Ray.univ S n).x (.X s))
  onto {a : ℕ} : a ≤ n → ∃ y : Fin (r + 1) → R, ∑ s, y s * (K.e a * K.x s * q) = K.e (a + 1) * q
  regular {f : R} : f ∈ [K.pos, K.neg, K.e 1] → W.Regular (ρ.comp includeLeft) (p * f * q)
  norm_add : ‖p * K.pos * q‖ + ‖p * K.neg * q‖ = ‖p * K.e 1 * q‖
  cl_add : W.cl (ρ.comp includeLeft) (p * K.pos * q) + W.cl (ρ.comp includeLeft) (p * K.neg * q) = W.cl (ρ.comp includeLeft) (p * K.e 1 * q)
  regular₂ : (W.prod W).Regular ρ (p * (∑ a ∈ Ioc 0 n, K.e a) * q)
  κ : (ClassSpace X R)ˣ
  cl₂ : (W.prod W).cl ρ (p * (∑ a ∈ Ioc 0 n, K.e a) * q) = ClassSpace.push ((Map.id X).pair (.id X)) κ

end GaussianCohomology.State
