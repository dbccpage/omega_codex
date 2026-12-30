import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.Statement
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.RankOneReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep)

def N_Recip : Prop := ArtinGalois.Fam.AxisWeightMapUnique → ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (A : ArtinGalois.Fam.F0 D) (L : Fld),
  FiniteDimensional ℚ L → A.TildeCompositumField ≤ L → ∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P →
  IsFrob L P f → ∀ i j : Fin B.p, i ≠ j → A.xj i f = A.xj j f → ∀ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c →
  ∀ χ : Rep B.p 1, IsRep (D.kF ⊔ A.M) χ →
    (∀ Q : Ideal Zb, Q.IsMaximal → (B.p : Zb) ∉ Q → ∀ g ∈ Ine Q ⊓ Gal (D.kF ⊔ A.M), χ g = 1) →
    χ ((A.t i)⁻¹ * f * A.t i) * (χ ((A.t j)⁻¹ * f * A.t j))⁻¹ =
      χ (c * ((A.t i)⁻¹ * f * A.t i) * c) * (χ (c * ((A.t j)⁻¹ * f * A.t j) * c))⁻¹

def N_Primes : Prop := ArtinGalois.Fam.AxisWeightMapUnique → ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (A : ArtinGalois.Fam.F0 D) (L : Fld),
  FiniteDimensional ℚ L → A.TildeCompositumField ≤ L → ∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P →
  IsFrob L P f → ∀ i j : Fin B.p, i ≠ j → A.xj i f = A.xj j f → ∀ c : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c →
    (∃ σ ∈ Gal (D.kF ⊔ A.M), A.t i * σ * (A.t j)⁻¹ ∈ DecompositionGroupAt P) ∨
    (∃ σ ∈ Gal (D.kF ⊔ A.M), A.t i * σ * c * (A.t i)⁻¹ ∈ DecompositionGroupAt P)

end ArtinGaloisProofs.RankOneReciprocity
