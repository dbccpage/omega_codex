import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.MultiplicityOneWeights
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf IsBase IsBaseChangeFamily)
open ArtinGalois.ZV (AllSl)
open ArtinGalois.HidaFactorExtension (HidaFac)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.LevelBaseChangePoints
section concl
variable [CanP]
def IsPtBC {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
    (m : ℕ) (Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)) (Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π' : Form) : Prop :=
  ∃ χ y Fs, ∃ yn : Zm.bar →+* Ql J.p, 𝓕.ZAppr Z χ y Fs ∧ ArtinGalois.Fam.IsForm m χ (Fs m) ∧ ArtinGalois.Fam.FormLiesOnHidaFamily Zm (y.comp Z.bB) χ (Fs m) yn ∧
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
def TowHidaK : Prop := AllSl fun J D c A 𝔊 _ 𝓕 _ b _ Bz => ∀ (R : Reached D A), R.m = 0 → ∀ (star : Bool) (S : Set (Place J.p))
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
def HidaExt : Prop := ArtinGalois.ZV.AllSl fun _ D c A 𝔊 _ 𝓕 _ b _ _ => ∀ (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
  (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) → (∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ᶠ n in NatHyperfilter, ∃! yn, ArtinGalois.Fam.FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn) →
  ∀ᶠ m in NatHyperfilter, ∃ H : HidaFac ((Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')), ∀ i (a : H.Λ i),
    (∀ Y' : H.Λ i →+* ℂ_[_], (∃ π', IsPtBC 𝓕 R Z m (Zn m) ((Y'.comp (Pi.evalRingHom H.Λ i)).comp H.q.toRingHom) π') →
      Y' a = 0) → a = 0
def LiesOverApproximantForm {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {a : ArtinGalois.Fam.Axis A 𝓕} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} (Sl : ArtinGalois.Fam.Slice a b)
    (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ) (x : Sl.Λ →+* ArtinGalois.Fam.PadicComplexUltrapower J.p)
    (π : ℕ → Form) : Prop :=
  ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ (x.comp z).comp (Z.eL _) = (ArtinGalois.Fam.cstQ J.p).comp y ∧
    (∀ o : b.c'.WW, x (z (Z.eR _ (algebraMap b.c'.WW _ o))) = o.1) ∧
    ∀ Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n), (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) → (∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ᶠ n in NatHyperfilter, ∃! yn, ArtinGalois.Fam.FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn) →
      ∃ (yn : ∀ n, (Zn n).bar →+* Ql J.p) (Yn : ∀ n, (Zn n).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]), ∀ᶠ m in NatHyperfilter,
        ArtinGalois.Fam.FormLiesOnHidaFamily (Zn m) (y.comp Z.bB) χ (Fs m) (yn m) ∧
        (Yn m).comp ((Zn m).eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp (yn m) ∧
        (∀ o : b.c'.Br, Yn m ((Zn m).eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧
        (∃ π', IsPtBC 𝓕 R Z m (Zn m) (Yn m) π') ∧ ∀ π', IsPtBC 𝓕 R Z m (Zn m) (Yn m) π' → ArtinGalois.ZZ.Same π' (π m)
def BaseChangePointExistsZero : Prop := AllSl fun _ D _ A _ _ 𝓕 a b Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ), 𝓕.IsGoodComponent Z →
    (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t))) →
    (∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) →
    ∀ R : Reached D A, R.m = 0 → ∀ x ∈ X.pts, LiesOverApproximantForm 𝓕 Sl R Z z x (X.π x)
def BaseChangePointExistsOne : Prop := AllSl fun _ D _ A _ _ 𝓕 a b Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ), 𝓕.IsGoodComponent Z →
    (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t))) →
    (∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) →
    ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ∀ x ∈ Y.pts, LiesOverApproximantForm 𝓕 Sl R Z z x (Y.π x)
end concl
def PtEx0N : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.ZV.ApproximantEulerConvergence → BaseChangePointExistsZero
def PtEx1N : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → BaseChangePointExistsOne
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZX.ReachK → TowHida → HidaExt →
  BaseChangePointExistsZero → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm →
  ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.ZX.ReachK → TowHida → HidaExt → BaseChangePointExistsOne → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  TowHidaK
def TowHidaN : Prop := ∀ [CanP], SMOInf → ArtinGalois.ReachedChainData.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  ArtinGalois.Fam.ToralBaseChangeIsForm → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → TowHida
end ArtinGalois.LevelBaseChangePoints
