import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerBaseChange
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf)
open ArtinGalois.ZV (AllSl)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HidaLevelTowers
section concl
variable [CanP]
def IsPtBC {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
    (m : ℕ) (Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)) (Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π' : Form) : Prop :=
  ∃ χ y Fs, ∃ yn : Zm.bar →+* Ql J.p, 𝓕.ZAppr Z χ y Fs ∧ ArtinGalois.Fam.FormLiesOnHidaFamily Zm (y.comp Z.bB) χ (Fs m) yn ∧
    Yn.comp (Zm.eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp yn ∧ (∀ o : b.c'.Br, Yn (Zm.eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧
    letI := R.inst m; ∃ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs m) φ' ∧ IsOf π' φ'
def TowHida : Prop := AllSl fun J D c A 𝔊 _ 𝓕 _ b _ Bz => ∀ (R : Reached D A) (star : Bool) (S : Set (Place J.p))
  (S' T' : ℕ → Set QPlace), IsLevel R.L S → ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S → IsSetSeq S S' →
  (∀ᶠ m in NatHyperfilter, Bz.IsModulus star (Gal (R.F R.m m)) (S' m) (T' m)) →
  ∃ (G : ℕ → Geo Bz star ∅) (tow : ∀ m, ArtinGalois.ZZ.Tower (G m)),
    (∀ᶠ m in NatHyperfilter, (G m).G = Gal (R.F R.m m) ∧ (G m).S = S' m ∧ (G m).T = T' m) ∧
    ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) →
      ∀ᶠ m in NatHyperfilter, ∃ ι : (tow m).Lim →+* (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ι.Finite ∧
        (∀ Yn π', IsPtBC 𝓕 R Z m (Zn m) Yn π' →
          ∃ j, ∃ y' : ((tow m).D j).R →+* ℂ_[J.p], ∃ ev : WittExtendedSubring (G m).O ⊗[(G m).O] ((tow m).D j).R →+* ℂ_[J.p],
            ((tow m).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a : (tow m).Lim, Yn (ι a) = ev (a.1 j)) ∧
        ∀ v ∉ (G m).S, ∀ i, ∃ h : (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', IsPtBC 𝓕 R Z m (Zn m) Yn π' →
          Yn h = (π'.H Bz.ι v).coeff i
end concl
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.Fam.SimplePointIdealCorollary → ArtinGalois.Fam.UniqueHidaFamilyThroughForm →
  ArtinGalois.ZV.ApproximantEulerConvergence → TowHida → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.Fam.SimplePointIdealCorollary → ArtinGalois.Fam.UniqueHidaFamilyThroughForm →
  ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → TowHida → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
end ArtinGalois.HidaLevelTowers
