import Gln.ArtinConjecture.GaloisFields.Families.Statements.DatumProperties
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly

def ConjugateFrobeniusLemma : Prop := ArtinGalois.Fam.AxisWeightMapUnique → ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (A : ArtinGalois.Fam.F0 D) (L : DworkFamily.St.Fld),
  FiniteDimensional ℚ L → A.TildeCompositumField ≤ L → ∀ (P : Ideal DworkFamily.St.Zb) (f : DworkFamily.St.AbsGaloisRat), P.IsMaximal → (B.p : DworkFamily.St.Zb) ∉ P →
  DworkFamily.St.IsFrob L P f → ∀ i j : Fin B.p, i ≠ j →
    (A.xj i f = A.xj j f → A.ψ ((A.t i)⁻¹ * f * A.t i) = A.ψ ((A.t j)⁻¹ * f * A.t j)) ∧
    (DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal D.F ≤ DworkFamily.St.Gal A.TildeCompositumField → A.xj i f ≠ A.xj j f)

end ArtinGalois.ReciprocityTheoremAssembly
