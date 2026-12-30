import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Parts.Part01

namespace TorusMeromorphicFunctions.TorusEmbedding

open ThetaGeometricPoints Matrix Complex Filter Topology Polynomial
open ThetaParts (Pro)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure Emb (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  onto : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, Pro (f z) (f w) ↔ π z = π w
  embeddingImmersion : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  cpt : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def HasDiscreteKernel (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end TorusMeromorphicFunctions.TorusEmbedding
