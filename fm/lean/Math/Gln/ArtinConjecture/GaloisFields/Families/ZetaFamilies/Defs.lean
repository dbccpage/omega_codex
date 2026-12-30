import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

def HasCompatibleBases (B : Base) (Z : ArtinSoluble.Z.Base B.p) (E : ArtinSoluble.ImagQuad B.p) : Prop :=
  (∀ z : Ql B.p, Z.ι (B.iC z) = algebraMap (Ql B.p) ℂ_[B.p] z) ∧ (∀ x : Qb, ArtinSoluble.Qb.toC x = B.iC (B.jp x)) ∧
  Z.E.toSubgroup = Gal B.E ∧ E.E = ArtinSoluble.LimitField.ofField B.p B.E ∧
  ∃ v : ArtinSoluble.QPlace, DworkFamily.St.Ind B.jp v.ideal ∧ E.v = ArtinSoluble.Place.ofQ B.p v
def IsZForm {K : Fld} [NumberField K] {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) (π : ArtinSoluble.Z.Form) : Prop :=
  π.K = K ∧ π.f.n = n ∧ π.x = 0 ∧ HEq π.f.φ φ
section
variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
def FamilyThroughAnchor.IsZFam (𝓕 : FamilyThroughAnchor 𝔊 φ0) {Z : ArtinSoluble.Z.Base B.p} (X : ArtinSoluble.Z.Family Z (ArtinSoluble.LimitField.ofField B.p D.K) 𝓕.HeckeRingScalarExtension) : Prop :=
  X.pts = {x | 𝓕.ClW x} ∧ X.N = D.N ∧ X.S₀ = FamilyThroughAnchor.SR D ∧
  ∀ x ∈ X.pts, ∃ χ y Fs, 𝓕.Appr χ y Fs ∧ 𝓕.Ext y x ∧ ∀ᶠ m in NatHyperfilter₂, IsZForm (Fs m) (X.π x m)
end
abbrev ClS (D : Datum B) (S : Set (ArtinSoluble.Place B.p)) : Type := ArtinSoluble.Cl (FamilyThroughAnchor.GaloisSubgroupOfK D) S
def F0.IsInd (A : F0 D) (c : Coef B) {R : Type} [CommRing R] (s : A.AxisIwasawaAlgebra c →+* R) (S : Set (ArtinSoluble.Place B.p))
    (η : FamilyThroughAnchor.GaloisSubgroupOfK D →ₜ* ℤ_[B.p]ˣ) (ι : ℤ_[B.p] →+* R) (ρ : ArtinSoluble.MatRep (FamilyThroughAnchor.GaloisSubgroupOfK D) (Fin B.p) (ArtinSoluble.Iwasawa R (ClS D S))) : Prop :=
  ∀ g, ρ g = (algebraMap R (ArtinSoluble.Iwasawa R (ClS D S)) (ι (η g)) * ArtinSoluble.Iwasawa.of R (ArtinSoluble.toCl _ S g)) •
    (A.InducedAxisMatrix c (ArtinSoluble.toAbsoluteGalois B.p g)).map ((algebraMap R (ArtinSoluble.Iwasawa R (ClS D S))).comp s)
def ZetaFamiliesTheorem : Prop := AllAx fun B D c A _ _ 𝓕 a => ∀ (Z : ArtinSoluble.Z.Base B.p) (E : ArtinSoluble.ImagQuad B.p), HasCompatibleBases B Z E → ArtinSoluble.Z.OneFormMeasureTheorem Z → ArtinSoluble.C.KatzTypeMainConjecture Z → cyc B.p ≤ D.K →
  ∀ X : ArtinSoluble.Z.Family Z (ArtinSoluble.LimitField.ofField B.p D.K) 𝓕.HeckeRingScalarExtension, 𝓕.IsZFam X → X.HasMeasures →
  ∀ (S : Set (ArtinSoluble.Place B.p)) (star : Bool) (η : FamilyThroughAnchor.GaloisSubgroupOfK D →ₜ* ℤ_[B.p]ˣ), ArtinSoluble.IsLevel (FamilyThroughAnchor.GaloisSubgroupOfK D) S → FamilyThroughAnchor.SR D ⊆ S →
    (∃ (i : ℕ) (e : FamilyThroughAnchor.GaloisSubgroupOfK D →* ℤ_[B.p]ˣ), (e = 1 ∨ ∀ g, e g ^ 2 = ArtinSoluble.eps B.p g ∧ ‖(e g : ℤ_[B.p]) - 1‖ < 1) ∧
      ∀ g, (η g : ℤ_[B.p]) = e g * (A.ω (ArtinSoluble.toAbsoluteGalois B.p g) : ℤ_[B.p]) ^ i) →
    (∀ (ι : ℤ_[B.p] →+* A.IW c) ρ, A.IsInd c (ArtinSoluble.Iwasawa.mapCoeff _ (oW c)) S η ι ρ →
      Associated (ArtinSoluble.Iwasawa.mapCoeff _ a.αW (X.meas star S η (ArtinSoluble.toCl _ S)))
        (ρ.SelmerDeterminant (ArtinSoluble.Iwasawa (A.IW c) (ClS D S)) (if star then E.star else E) S)) ∧
    (∀ (ι : ℤ_[B.p] →+* A.IW c ⧸ (Ideal.span {(B.p : A.IW c)}).radical) ρ,
      A.IsInd c ((Ideal.Quotient.mk _).comp (ArtinSoluble.Iwasawa.mapCoeff _ (oW c))) S η ι ρ →
      Associated (ArtinSoluble.Iwasawa.mapCoeff _ ((Ideal.Quotient.mk _).comp a.αW) (X.meas star S η (ArtinSoluble.toCl _ S)))
        (ρ.SelmerDeterminant (ArtinSoluble.Iwasawa (A.IW c ⧸ (Ideal.span {(B.p : A.IW c)}).radical) (ClS D S)) (if star then E.star else E) S)) ∧
    ∀ b (Λ : Slice a b) (j : A.IW c ⧸ (Ideal.span {(B.p : A.IW c)}).radical →+* Λ.Λ ⧸ Λ.P) (ι : ℤ_[B.p] →+* Λ.Λ ⧸ Λ.P) ρ,
      (∀ t, j (Ideal.Quotient.mk _ (a.αW t)) = Ideal.Quotient.mk _ (Λ.s t)) →
      A.IsInd c (j.comp ((Ideal.Quotient.mk _).comp (ArtinSoluble.Iwasawa.mapCoeff _ (oW c)))) S η ι ρ →
      Associated (ArtinSoluble.Iwasawa.mapCoeff _ ((Ideal.Quotient.mk Λ.P).comp Λ.s) (X.meas star S η (ArtinSoluble.toCl _ S)))
        (ρ.SelmerDeterminant (ArtinSoluble.Iwasawa (Λ.Λ ⧸ Λ.P) (ClS D S)) (if star then E.star else E) S)
end ArtinGalois.Fam
