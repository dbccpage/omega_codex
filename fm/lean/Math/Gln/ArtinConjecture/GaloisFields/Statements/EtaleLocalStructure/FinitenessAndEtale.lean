import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGalois.Fam
def HeckeSupportFiniteOverBase : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ b : Bse D c,
  Module.Finite b.A (b.X C)
def SeparableResidueExtEtaleLift : Prop := ∀ (A : Type) [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (L : Type) [Field L] [Algebra 𝔯.ResidueField L]
  [FiniteDimensional 𝔯.ResidueField L] [Algebra.IsSeparable 𝔯.ResidueField L],
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* L),
    (∀ z : L, ∃ a b : A', ρ b ≠ 0 ∧ z = ρ a / ρ b) ∧
    ρ.comp (algebraMap A A') = (algebraMap 𝔯.ResidueField L).comp (algebraMap A 𝔯.ResidueField)
def EtaleBaseChangeReduced : Prop := ∀ (A A' R : Type) [CommRing A] [CommRing A'] [CommRing R] [Algebra A A'] [Algebra.Etale A A']
  [Algebra A R], IsReduced R → IsReduced (A' ⊗[A] R)
def EtaleDescentAlongEtale : Prop := ∀ (A A' X : Type) [CommRing A] [CommRing A'] [CommRing X] [IsNoetherianRing A] [Algebra A A']
  [Algebra.Etale A A'] [Algebra A X] [Module.Finite A X] (𝔮 : Ideal (A' ⊗[A] X)) [𝔮.IsPrime],
  (∃ h : A' ⊗[A] X, h ∉ 𝔮 ∧ Algebra.Etale A' (Localization.Away h)) →
  ∃ g : X, g ∉ 𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := X)).toRingHom ∧
    Algebra.Etale A (Localization.Away g)
def EtaleFamilyOfFinitenessAndLifting : Prop := HeckeSupportFiniteOverBase → SeparableResidueExtEtaleLift → EtaleBaseChangeReduced → EtaleDescentAlongEtale → OccurringPointsClosed → SimplePointLifting → SimplePointEtaleOverBase
end ArtinGalois.Fam
