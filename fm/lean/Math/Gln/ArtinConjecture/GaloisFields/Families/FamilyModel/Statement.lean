import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_fam
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)

def Rep {B : Base} (D : Datum B) (x : Place B.p) (w' : ℕ → RamanujanSelberg.Pl D.K) : Prop :=
  ∃ (g : 𝔾 B.p) (v : ℕ → QPlace), toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K ∧ x = g • Place.ofSeq B.p v ∧
    (∀ n, Lies (v n).ideal (w' n)) ∧ Off D w'

def PlacesBelowEventuallyEq : Prop := ∀ (B : Base) (D : Datum B) (g : 𝔾 B.p) (v v' : ℕ → QPlace) (w w' : ℕ → RamanujanSelberg.Pl D.K),
  toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K → (∀ n, Lies (v n).ideal (w n)) → (∀ n, Lies (v' n).ideal (w' n)) →
  g • Place.ofSeq B.p v = Place.ofSeq B.p v' → ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, w n = w' n

def BadPlacesGaloisStable : Prop := ∀ (B : Base) (D : Datum B) (h : 𝔾 B.p), D.IsGal → toAbsoluteGalois B.p h ∈ DworkFamily.St.Gal D.F →
  ∀ x ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR D, h • x ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR D

def BadPlaceCharsFinite : Prop := ∀ (B : Base) (D : Datum B), (Place.char '' ArtinGalois.Fam.FamilyThroughAnchor.SR D).Finite

def FixedPlaceTranslation : Prop := ∀ (B : Base) (D : Datum B) (h : 𝔾 B.p) (v : QPlace) (w₀ : RamanujanSelberg.Pl D.K), D.IsGal →
  toAbsoluteGalois B.p h ∈ DworkFamily.St.Gal D.F → Lies v.ideal w₀ → ∃ (k : 𝔾 B.p) (v' : QPlace) (w₀' : RamanujanSelberg.Pl D.K),
    toAbsoluteGalois B.p k ∈ DworkFamily.St.Gal D.K ∧ h • Place.ofQ B.p v = k • Place.ofQ B.p v' ∧ Lies v'.ideal w₀' ∧
    ArtinGalois.Fam.MapsPlaceTo₅ D (toAbsoluteGalois B.p h)⁻¹ w₀' w₀

def InvUnr : Prop := ∀ [CanP] (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ : RamanujanSelberg.G D.K D.N → ℂ)
  (_ : FamilyThroughAnchor 𝔊 φ), FIn → ∀ (g : DworkFamily.St.AbsGaloisRat) (w w' : RamanujanSelberg.Pl D.K), ArtinGalois.Fam.GalK D g → ArtinGalois.Fam.MapsPlaceTo₅ D g w w' →
    ArtinGalois.Fam.UnrAt w φ → ArtinGalois.Fam.UnrAt w' φ

def WeightHeckeAlgebraCompleteFlat : Prop := ∀ [CanP] (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ : RamanujanSelberg.G D.K D.N → ℂ)
  (𝓕 : FamilyThroughAnchor 𝔊 φ), FIn → (∀ [IsLocalRing 𝓕.HeckeRingScalarExtension], IsAdicComplete (maximalIdeal 𝓕.HeckeRingScalarExtension) 𝓕.HeckeRingScalarExtension) ∧
    Module.Flat 𝓕.TT 𝓕.HeckeRingScalarExtension ∧ IsLocalHom (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}

def HeckePolynomialAtPlace (𝓕 : FamilyThroughAnchor 𝔊 φ) (x : Place B.p) : 𝓕.TT[X] :=
  if h : ∃ w', Rep D x w' then 𝓕.FamilyHeckePolynomial h.choose else 1

end
end ArtinGaloisProofs.rk_fam
