import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf IsBase IsBaseChangeFamily)
open ArtinGalois.ZV (AllSl)
open ArtinGalois.HidaLevelTowers (IsPtBC)
open ArtinGalois.HidaFactorExtension (HidaExt)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.TotalPointSequences
section concl
variable [CanP]
def LiesOverApproximantSequence {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {a : ArtinGalois.Fam.Axis A 𝓕} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} (Sl : ArtinGalois.Fam.Slice a b)
    (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ) (x : Sl.Λ →+* ArtinGalois.Fam.PadicComplexUltrapower J.p)
    (π : ℕ → Form) : Prop :=
  ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ (x.comp z).comp (Z.eL _) = (ArtinGalois.Fam.cstQ J.p).comp y ∧
    (∀ o : b.c'.WW, x (z (Z.eR _ (algebraMap b.c'.WW _ o))) = o.1) ∧
    ∀ Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n), (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) →
      ∃ (yn : ∀ n, (Zn n).bar →+* Ql J.p) (Yn : ∀ n, (Zn n).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]), ∀ᶠ m in NatHyperfilter,
        ArtinGalois.Fam.FormLiesOnHidaFamily (Zn m) (y.comp Z.bB) χ (Fs m) (yn m) ∧
        (Yn m).comp ((Zn m).eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp (yn m) ∧
        (∀ o : b.c'.Br, Yn m ((Zn m).eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧
        (∃ π', IsPtBC 𝓕 R Z m (Zn m) (Yn m) π') ∧ ∀ π', IsPtBC 𝓕 R Z m (Zn m) (Yn m) π' → ArtinGalois.ZZ.Same π' (π m)
def PointSequenceExistsZero : Prop := AllSl fun _ D _ A _ _ 𝓕 a b Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ), 𝓕.IsGoodComponent Z →
    (∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) →
    ∀ R : Reached D A, R.m = 0 → ∀ x ∈ X.pts, LiesOverApproximantSequence 𝓕 Sl R Z z x (X.π x)
def PointSequenceExistsOne : Prop := AllSl fun _ D _ A _ _ 𝓕 a b Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ), 𝓕.IsGoodComponent Z →
    (∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) →
    ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ x ∈ Y.pts, LiesOverApproximantSequence 𝓕 Sl R Z z x (Y.π x)
end concl
def PtEx0N : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.ZV.ApproximantEulerConvergence → PointSequenceExistsZero
def PtEx1N : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → PointSequenceExistsOne
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.HidaLevelTowers.TowHida → HidaExt →
  PointSequenceExistsZero → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm →
  ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.HidaLevelTowers.TowHida → HidaExt → PointSequenceExistsOne → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
end ArtinGalois.TotalPointSequences
