import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.AxisClassFieldTheory
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)
variable {B : Base} {D : Datum B}

def Rel (A : F0 D) (ar : LocalCorrespondence.ArtinMapFamily) (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) (y : A.Wax) : Prop :=
  ∃ (i : Qb →+* (LocalCorrespondence.lf v.1).Kb) (σ : Qb →+* Ql B.p) (P : Ideal Zb) (u : (LocalCorrespondence.lf v.1).W) (g : AbsGaloisRat),
    RegularReciprocity.St.Over v.1 i ∧ RegularReciprocity.St.InduceSamePrime i σ P ∧ LieOverSamePlace A.Gv P A.Pv ∧ RegularReciprocity.St.IsWeilGroupImage i u g ∧
    ((ar (LocalCorrespondence.lf v.1) u : (LocalCorrespondence.lf v.1).Kˣ) : (LocalCorrespondence.lf v.1).K) = (x : v.1.adicCompletionIntegers D.F) ∧ y = A.xi g

def LocWd : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), LocalCorrespondence.LLC →
  ∀ v : D.P, ∃ f : (v.1.adicCompletionIntegers D.F)ˣ →* A.Wax, Continuous f ∧
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ x y, Rel A ar v x y → f x = y

def LocTot : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), LocalCorrespondence.LLC →
  D.P.Finite ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (v : D.P) x, ∃ y, Rel A ar v x y

def UnitImageInjectiveModTorsion : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
  ∀ (x : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) (y : D.P → A.Wax), (∀ v, Rel A ar v (x v) (y v)) →
    ∀ s : Finset D.P, (∀ v, v ∈ s) → ∏ v ∈ s, y v = 1 → ∀ v, IsOfFinOrder (x v)

def UnitImageFiniteIndex : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
  (Subgroup.closure {y : A.Wax | ∃ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ), Rel A ar v x y}).FiniteIndex

def N_join : Prop := LocWd → LocTot → UnitImageInjectiveModTorsion → UnitImageFiniteIndex → AxisWeightMapImplication
def InjectiveModTorsionOfLocalLanglands : Prop := LocalCorrespondence.LLC → UnitImageInjectiveModTorsion
def FiniteIndexOfLocalLanglands : Prop := LocalCorrespondence.LLC → UnitImageFiniteIndex
end ArtinGalois.Fam.AxisClassFieldTheory
