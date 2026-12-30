import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.FixedVectorSpace
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def IndexDetectsCochain : Prop := ArtinGalois.ArchimedeanStandardDatum.ForallGeneralLinearData fun E _ _ n _ _ l u => ∃ p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN E n) × ArtinGalois.ArchimedeanStandardDatum.δN l,
  ∀ Zs Pi y, u.d.cor Zs Pi → (∀ p, u.i y p ∈ Zs) → (∀ p, p.1.card ≠ AutomorphicCohomology.cohomologyBottomDegree E (n + 1) → u.i y p = 0) → u.i y p0 = 0 → y = 0
def KTypeMultiplicityOneOfIndex : Prop := IndexDetectsCochain → KTypeMultiplicityOne
end ArtinGalois.HarmonicCochainModel
