import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaTowerLayers
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf IsBase IsBaseChangeFamily)
open ArtinGalois.ZV (AllSl)
open ArtinGalois.HidaLevelTowers (IsPtBC)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HidaFactorExtension
structure HidaFac (E : Type) [CommRing E] where
  n : ℕ
  Λ : Fin (n + 1) → Type
  [cr : ∀ i, CommRing (Λ i)]
  [dom : ∀ i, IsDomain (Λ i)]
  [nor : ∀ i, IsIntegrallyClosed (Λ i)]
  q : E ≃+* ∀ i, Λ i
attribute [instance] HidaFac.cr HidaFac.dom HidaFac.nor
section concl
variable [CanP]
def HidaExt : Prop := AllSl fun _ D c A 𝔊 _ 𝓕 _ b _ _ => ∀ (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
  (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) →
  ∀ᶠ m in NatHyperfilter, ∃ H : HidaFac ((Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')), ∀ i (a : H.Λ i),
    (∀ Y' : H.Λ i →+* ℂ_[_], (∃ π', IsPtBC 𝓕 R Z m (Zn m) ((Y'.comp (Pi.evalRingHom H.Λ i)).comp H.q.toRingHom) π') →
      Y' a = 0) → a = 0
def SlicePointAboveApproximant {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {a : ArtinGalois.Fam.Axis A 𝓕} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} (Sl : ArtinGalois.Fam.Slice a b)
    (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ) (x : Sl.Λ →+* ArtinGalois.Fam.PadicComplexUltrapower J.p)
    (π : ℕ → Form) : Prop :=
  ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ (x.comp z).comp (Z.eL _) = (ArtinGalois.Fam.cstQ J.p).comp y ∧
    (∀ o : b.c'.WW, x (z (Z.eR _ (algebraMap b.c'.WW _ o))) = o.1) ∧
    ∀ Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n), (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) → ∀ᶠ m in NatHyperfilter,
      ∃ (yn : (Zn m).bar →+* Ql J.p) (Yn : (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π' : Form),
        ArtinGalois.Fam.FormLiesOnHidaFamily (Zn m) (y.comp Z.bB) χ (Fs m) yn ∧ Yn.comp ((Zn m).eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp yn ∧
        (∀ o : b.c'.Br, Yn ((Zn m).eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧ IsPtBC 𝓕 R Z m (Zn m) Yn π' ∧ ArtinGalois.ZZ.Same π' (π m)
def HidaFactorPointExistsZero : Prop := AllSl fun _ D _ A _ _ 𝓕 a b Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ), 𝓕.IsGoodComponent Z →
    (∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) →
    ∀ R : Reached D A, R.m = 0 → ∀ x ∈ X.pts, SlicePointAboveApproximant 𝓕 Sl R Z z x (X.π x)
def HidaFactorPointExistsOne : Prop := AllSl fun _ D _ A _ _ 𝓕 a b Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ), 𝓕.IsGoodComponent Z →
    (∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) →
    ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ x ∈ Y.pts, SlicePointAboveApproximant 𝓕 Sl R Z z x (Y.π x)
end concl
def PtEx0N : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.ZV.ApproximantEulerConvergence → HidaFactorPointExistsZero
def PtEx1N : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → HidaFactorPointExistsOne
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.HidaLevelTowers.TowHida → HidaExt →
  HidaFactorPointExistsZero → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm →
  ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.HidaLevelTowers.TowHida → HidaExt → HidaFactorPointExistsOne → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
end ArtinGalois.HidaFactorExtension
