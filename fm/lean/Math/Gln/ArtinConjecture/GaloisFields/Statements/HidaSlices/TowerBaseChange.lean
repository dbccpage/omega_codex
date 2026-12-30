import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ZetaAndSlices
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal)
open ArtinGalois.ZW (Reached IsOf)
open ArtinGalois.ZV (AllSl)
open scoped Classical
noncomputable section
namespace ArtinGalois.BaseChangeTowerSlices
section concl
variable [CanP]
def TowerBaseChangeLevels : Prop := AllSl fun J D _ A _ _ 𝓕 _ _ _ Bz => ∀ (R : Reached D A) (star : Bool) (S : Set (Place J.p))
  (S' T' : ℕ → Set QPlace), IsLevel R.L S → ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S → IsSetSeq S S' →
  (∀ᶠ m in NatHyperfilter, Bz.IsModulus star (Gal (R.F R.m m)) (S' m) (T' m)) →
  ∃ (G : ℕ → ArtinGalois.Z.Geo Bz star ∅) (tow : ∀ m, ArtinGalois.ZZ.Tower (G m)),
    (∀ᶠ m in NatHyperfilter, (G m).G = Gal (R.F R.m m) ∧ (G m).S = S' m ∧ (G m).T = T' m) ∧
    ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ᶠ m in NatHyperfilter, letI := R.inst m; ∀ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs m) φ' →
      ∀ π' : Form, IsOf π' φ' → ∃ j, ∃ y : ((tow m).D j).R →+* ℂ_[J.p], ((tow m).D j).OccursInComplex (RingHom.id _) y π'
end concl
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.Fam.SimplePointIdealCorollary → ArtinGalois.Fam.UniqueHidaFamilyThroughForm →
  ArtinGalois.ZV.ApproximantEulerConvergence → TowerBaseChangeLevels → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.Fam.SimplePointIdealCorollary → ArtinGalois.Fam.UniqueHidaFamilyThroughForm →
  ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → TowerBaseChangeLevels → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
end ArtinGalois.BaseChangeTowerSlices
