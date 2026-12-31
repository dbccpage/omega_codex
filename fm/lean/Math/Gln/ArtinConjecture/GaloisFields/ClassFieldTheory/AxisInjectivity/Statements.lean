import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.LocalUnitInjectivity
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld)
open ArtinGalois.Data (LieOverSamePlace)
open LocalCorrespondence (lf)

def LocLog : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (v : RamanujanSelberg.Pl F),
  (p : 𝓞 F) ∈ v.asIdeal → ∀ x : (v.adicCompletionIntegers F)ˣ, ¬ IsOfFinOrder x →
  ∃ l : (v.adicCompletionIntegers F)ˣ →* Multiplicative ℤ_[p], Continuous l ∧ l x ≠ 1

def GalChar : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), LocalCorrespondence.LLC → ArtinGalois.Fam.ArtinReciprocityTotallyComplex → ArtinGalois.Fam.StrongMultiplicityOneHypothesis →
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (v0 : D.P) (l : (v0.1.adicCompletionIntegers D.F)ˣ →* Multiplicative ℤ_[B.p]), Continuous l →
  ∃ (lam : AbsGaloisRat → ℤ_[B.p]) (n : ℕ), 0 < n ∧
    (∀ x ∈ Gal (D.kF ⊔ A.M), ∀ y ∈ Gal (D.kF ⊔ A.M), lam (x * y) = lam x + lam y) ∧
    ContinuousOn lam (Gal (D.kF ⊔ A.M)) ∧
    (∀ h ∈ Gal (D.kF ⊔ A.M), lam (A.c0 * h * A.c0⁻¹) = -lam h) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ LieOverSamePlace A.Gv P A.Pv → ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv) →
      ∀ h ∈ Ine P ⊓ Gal (D.kF ⊔ A.M), lam h = 0) ∧
    (∀ (x : (v0.1.adicCompletionIntegers D.F)ˣ) (i : Qb →+* (lf v0.1).Kb) (σ : Qb →+* Ql B.p) (P : Ideal Zb)
      (u : (lf v0.1).W) (g : AbsGaloisRat), RegularReciprocity.St.Over v0.1 i → RegularReciprocity.St.InduceSamePrime i σ P → LieOverSamePlace A.Gv P A.Pv → RegularReciprocity.St.IsWeilGroupImage i u g →
      ((ar (lf v0.1) u : (lf v0.1).Kˣ) : (lf v0.1).K) = (x : v0.1.adicCompletionIntegers D.F) →
      lam g = n • Multiplicative.toAdd (l x)) ∧
    ∀ v : D.P, v ≠ v0 → ∀ (x : (v.1.adicCompletionIntegers D.F)ˣ) (i : Qb →+* (lf v.1).Kb) (σ : Qb →+* Ql B.p)
      (P : Ideal Zb) (u : (lf v.1).W) (g : AbsGaloisRat), RegularReciprocity.St.Over v.1 i → RegularReciprocity.St.InduceSamePrime i σ P → LieOverSamePlace A.Gv P A.Pv →
      RegularReciprocity.St.IsWeilGroupImage i u g → ((ar (lf v.1) u : (lf v.1).Kˣ) : (lf v.1).K) = (x : v.1.adicCompletionIntegers D.F) → lam g = 0

def N_join : Prop := LocLog → GalChar → ArtinGalois.Fam.InertiaFiniteIndex.InjectiveModTorsionOfArtinReciprocity
end ArtinGalois.Fam.LocalUnitInjectivity
