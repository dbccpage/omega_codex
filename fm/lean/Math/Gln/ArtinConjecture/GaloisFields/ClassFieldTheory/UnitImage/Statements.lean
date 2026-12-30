import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.Statements
set_option autoImplicit false
open NumberField
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.InertiaFiniteIndex
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld)
open ArtinGalois.Data (LieOverSamePlace)

def S {B : Base} {D : Datum B} (A : F0 D) (ar : LocalCorrespondence.ArtinMapFamily) : Set A.Wax :=
  {y | ∃ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ), ArtinGalois.Fam.AxisClassFieldTheory.Rel A ar v x y}

def NoUnramifiedZpCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] [IsTotallyComplex K] (lam : AbsGaloisRat → ℤ_[p]),
  (∀ x ∈ Gal K, ∀ y ∈ Gal K, lam (x * y) = lam x + lam y) → ContinuousOn lam (Gal K) →
  (∀ P : Ideal Zb, P.IsMaximal → ∀ h ∈ Ine P ⊓ Gal K, lam h = 0) → ∀ h ∈ Gal K, lam h = 0

def InertiaImageSmallPlace : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), LocalCorrespondence.LLC → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
  ∀ P : Ideal Zb, P.IsMaximal → (LieOverSamePlace A.Gv P A.Pv ∨ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) →
  ∀ h ∈ Ine P ⊓ Gal (D.kF ⊔ A.M), A.xi h ∈ Subgroup.closure (S A ar)

def ClosedS : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), LocalCorrespondence.LLC → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
  IsClosed ((Subgroup.closure (S A ar) : Subgroup A.Wax) : Set A.Wax)

def N_join : Prop := NoUnramifiedZpCharacter → InertiaImageSmallPlace → ClosedS → ArtinGalois.Fam.AxisClassFieldTheory.FiniteIndexOfLocalLanglands
def NoUnramifiedZpReduction : Prop := LocalCorrespondence.LLC → ArtinReciprocityTotallyComplex → StrongMultiplicityOneHypothesis → NoUnramifiedZpCharacter
def N_ClosedS : Prop := ArtinGalois.Fam.AxisClassFieldTheory.LocWd → ArtinGalois.Fam.AxisClassFieldTheory.LocTot → ClosedS
def InjectiveModTorsionOfArtinReciprocity : Prop := LocalCorrespondence.LLC → ArtinReciprocityTotallyComplex → StrongMultiplicityOneHypothesis → ArtinGalois.Fam.AxisClassFieldTheory.LocWd → ArtinGalois.Fam.AxisClassFieldTheory.UnitImageInjectiveModTorsion
end ArtinGalois.Fam.InertiaFiniteIndex
