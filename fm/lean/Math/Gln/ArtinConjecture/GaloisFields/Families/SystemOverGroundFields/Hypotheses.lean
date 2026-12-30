import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoherentFamilySystem
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP]

structure Hy (B : Base) (Δ : FamilySystemData B) : Prop where
  F : FIn
  S : SIn
  coord : K_coord
  fam : K_fam
  ax : K_ax
  conjugateFrobenius : ConjugateFrobeniusLemma
  enl : CoefficientEnlargement
  bc : FamilyBaseChangeExistsUnique
  set : SetEx Δ
  recip : Recip Δ
  baseChangeMapOnModels₂ : BaseChangeMapOnModels
  modelCoord : M_coord
  placeConjugateToSequenceLimit₂ : PlaceConjugateToSequenceLimit

section
variable {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {I : Type} (H : Hy B Δ) (sk : Sk Δ D₀ I)

def SystemSetting (i : I) : Setting B.p := Classical.choose (H.set (sk.D i) (sk.A i) (sk.gr i))
theorem fits_setting (i : I) : Fits Δ (sk.A i) (SystemSetting H sk i) := Classical.choose_spec (H.set (sk.D i) (sk.A i) (sk.gr i))
def mw (i : I) : ℕ := Classical.choose ((H.coord H.F B).2.1 (sk.D i))
def systemBasis (i : I) : Bas (sk.D i) (mw H sk i) := Classical.choice (Classical.choose_spec ((H.coord H.F B).2.1 (sk.D i)))
abbrev CoefficientRingIndex (Δ : FamilySystemData B) : Type := {c : Coef B // Big Δ c}
def systemCoefficients (k : CoefficientRingIndex Δ) : PadicCoefficientRing₂ B.p := Classical.choose ((H.coord H.F B).1 k.1)
theorem hkw (k : CoefficientRingIndex Δ) : (systemCoefficients H k).O = ArtinGalois.Fam.Oof B k.1.Ep := Classical.choose_spec ((H.coord H.F B).1 k.1)
theorem coordEx (i : I) (k : CoefficientRingIndex Δ) : ∃ e : WeightAlgebra (systemCoefficients H k) (mw H sk i) ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (sk.D i) k.1,
    IsCoord k.1 (systemCoefficients H k) (systemBasis H sk i).b e :=
  ((H.coord H.F B).2.2.1 k.1 (systemCoefficients H k) (hkw H k) (WeightGroup (sk.D i) × Dg (sk.D i)) (mw H sk i) (systemBasis H sk i).b).2
def ew (i : I) (k : CoefficientRingIndex Δ) : WeightAlgebra (systemCoefficients H k) (mw H sk i) ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (sk.D i) k.1 := Classical.choose (coordEx H sk i k)
theorem hew (i : I) (k : CoefficientRingIndex Δ) : IsCoord k.1 (systemCoefficients H k) (systemBasis H sk i).b (ew H sk i k) := Classical.choose_spec (coordEx H sk i k)
theorem hsd (i : I) (k : CoefficientRingIndex Δ) : ArtinGalois.Fam.Seed (sk.A i) k.1 (sk.φ i) := sk.seed i k.1 k.2
def 𝔊w (i : I) (k : CoefficientRingIndex Δ) : Loci (sk.D i) k.1 := Classical.choose (H.F.up.ex B (sk.D i) k.1 (hsd sk i k).1)
theorem canon_loci (i : I) (k : CoefficientRingIndex Δ) : ArtinGalois.Fam.Canon (𝔊w H sk i k) := Classical.choose_spec (H.F.up.ex B (sk.D i) k.1 (hsd sk i k).1)
def systemFamilyData (i : I) (k : CoefficientRingIndex Δ) := H.F.familyAxis B (sk.D i) (sk.A i) k.1 (sk.φ i) (hsd sk i k)
def 𝓕w (i : I) (k : CoefficientRingIndex Δ) : FamilyThroughAnchor (𝔊w H sk i k) (sk.φ i) := Classical.choice ((systemFamilyData H sk i k).2 _ (canon_loci H sk i k)).1
def aw (i : I) (k : CoefficientRingIndex Δ) : Axis (sk.A i) (𝓕w H sk i k) :=
  Classical.choice (((systemFamilyData H sk i k).2 _ (canon_loci H sk i k)).2 (𝓕w H sk i k)).2.1
def seedLevel (i : I) (k : CoefficientRingIndex Δ) : LevelFamily (sk.D i) k.1 :=
  ⟨(sk.D i).S0, subset_rfl, (sk.D i).qS, (sk.D i).nn, (sk.D i).hnn, sk.φ i, 𝔊w H sk i k, 𝓕w H sk i k,
    fun w _ _ => (systemFamilyData H sk i k).1.2 w⟩
def BasePointIndex (i : I) (k : CoefficientRingIndex Δ) : Type := Option {t : Finset (RamanujanSelberg.Pl (sk.D i).F) × Ideal (NumberField.RingOfIntegers (sk.D i).F) ×
  (RamanujanSelberg.G (sk.D i).K (sk.D i).N → ℂ) // ∃ L : LevelFamily (sk.D i) k.1, L.S = t.1 ∧ L.nn = t.2.1 ∧ L.φ = t.2.2}
def levelOfBasePoint {i : I} {k : CoefficientRingIndex Δ} (j : BasePointIndex sk i k) : LevelFamily (sk.D i) k.1 := j.elim (seedLevel H sk i k) fun t => Classical.choose t.2
theorem famEx (i : I) (k : CoefficientRingIndex Δ) (j : BasePointIndex sk i k) : ∃ X : Fam (SystemSetting H sk i) (systemCoefficients H k) (mw H sk i), Nonempty (IsFam (levelOfBasePoint H sk j).𝓕 (ew H sk i k) X) :=
  H.fam H.F H.S B Δ (sk.D i) (sk.A i) (SystemSetting H sk i) (sk.gr i) (fits_setting H sk i) k.1 (levelOfBasePoint H sk j) (systemCoefficients H k) (mw H sk i)
    (systemBasis H sk i) (ew H sk i k) (hkw H k) (hew H sk i k)
def SystemFamily (i : I) (k : CoefficientRingIndex Δ) (j : BasePointIndex sk i k) : Fam (SystemSetting H sk i) (systemCoefficients H k) (mw H sk i) := Classical.choose (famEx H sk i k j)
def lw (i : I) (k : CoefficientRingIndex Δ) (j : BasePointIndex sk i k) : IsFam (levelOfBasePoint H sk j).𝓕 (ew H sk i k) (SystemFamily H sk i k j) :=
  Classical.choice (Classical.choose_spec (famEx H sk i k j))
def systemPoint₂ (i : I) (k : CoefficientRingIndex Δ) : Pt Δ where
  D := sk.D i
  A := sk.A i
  gr := sk.gr i
  c := k.1
  𝔊 := 𝔊w H sk i k
  φ := sk.φ i
  seed := hsd sk i k
  𝓕 := 𝓕w H sk i k
  a := aw H sk i k
  S := SystemSetting H sk i
  fits := fits_setting H sk i
  k := systemCoefficients H k
  hk := hkw H k
  m := mw H sk i
  bas := systemBasis H sk i
  e := ew H sk i k
  he := hew H sk i k
  X := SystemFamily H sk i k none
  l := lw H sk i k none
def ρw (i : I) (k : CoefficientRingIndex Δ) : Det (SystemSetting H sk i).GK (ZMod B.p) (SystemFamily H sk i k none).T := Classical.choose (H.recip.ex (systemPoint₂ H sk i k))
theorem ρw_spec (i : I) (k : CoefficientRingIndex Δ) : DeterminantProperties (systemPoint₂ H sk i k).X (ρw H sk i k) ∧ OnAxis (systemPoint₂ H sk i k).l (systemPoint₂ H sk i k).a (ρw H sk i k) :=
  Classical.choose_spec (H.recip.ex (systemPoint₂ H sk i k))
def axEx (i : I) (k : CoefficientRingIndex Δ) := H.ax H.F H.S H.conjugateFrobenius H.coord B Δ (systemPoint₂ H sk i k) (ρw H sk i k) (ρw_spec H sk i k).2
def systemAxis (i : I) (k : CoefficientRingIndex Δ) : AxOn (SystemSetting H sk i) (SystemFamily H sk i k none) (ρw H sk i k) := Classical.choose (axEx H sk i k)
theorem systemAxis_spec (i : I) (k : CoefficientRingIndex Δ) : IsAx (systemPoint₂ H sk i k).l (systemPoint₂ H sk i k).a (systemAxis H sk i k) := Classical.choose_spec (axEx H sk i k)
end
end ArtinGaloisProofs.CoherentFamilySystem
