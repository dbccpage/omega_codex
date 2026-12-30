import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf)
open ArtinGalois.ZV (AllSl)
open ArtinGalois.HidaFactorExtension (HidaFac)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.FiniteOrderLevelPoints
section concl
variable [CanP]
def IsFiniteOrderLevelPoint {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}
    (R : Reached D A) (m : ℕ) (Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)) (Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p])
    (π' : Form) : Prop :=
  ∃ (χ : ArtinGalois.Fam.Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (yn : Zm.bar →+* Ql J.p), IsOfFinOrder χ.μ ∧ ArtinGalois.Fam.IsForm m χ φ ∧
    ArtinGalois.Fam.EvF m χ φ (yn.comp Zm.bT) ∧ Yn.comp (Zm.eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp yn ∧
    (∀ o : b.c'.Br, Yn (Zm.eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧
    letI := R.inst m; ∃ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ' ∧ IsOf π' φ'

def TowHida : Prop := AllSl fun J D c A 𝔊 _ 𝓕 _ b _ Bz => ∀ (R : Reached D A) (star : Bool) (S : Set (Place J.p))
  (S' T' : ℕ → Set QPlace), IsLevel R.L S → ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S → IsSetSeq S S' →
  (∀ᶠ m in NatHyperfilter, Bz.IsModulus star (Gal (R.F R.m m)) (S' m) (T' m)) →
  ∃ (G : ℕ → Geo Bz star ∅) (tow : ∀ m, ArtinGalois.ZZ.Tower (G m)),
    (∀ᶠ m in NatHyperfilter, (G m).G = Gal (R.F R.m m) ∧ (G m).S = S' m ∧ (G m).T = T' m) ∧
    ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) →
      ∀ᶠ m in NatHyperfilter, ∃ ι : (tow m).Lim →+* (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ι.Finite ∧
        (∀ Yn π', IsFiniteOrderLevelPoint R m (Zn m) Yn π' →
          ∃ j, ∃ y' : ((tow m).D j).R →+* ℂ_[J.p], ∃ ev : WittExtendedSubring (G m).O ⊗[(G m).O] ((tow m).D j).R →+* ℂ_[J.p],
            ((tow m).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a : (tow m).Lim, Yn (ι a) = ev (a.1 j)) ∧
        ∀ v ∉ (G m).S, ∀ i, ∃ h : (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', IsFiniteOrderLevelPoint R m (Zn m) Yn π' →
          Yn h = (π'.H Bz.ι v).coeff i

def TowHidaK : Prop := AllSl fun J D c A 𝔊 _ 𝓕 _ b _ Bz => ∀ (R : Reached D A), R.m = 0 → ∀ (star : Bool) (S : Set (Place J.p))
  (S' T' : ℕ → Set QPlace), IsLevel R.L S → ArtinGalois.Fam.FamilyThroughAnchor.SR D ⊆ S → IsSetSeq S S' →
  (∀ᶠ m in NatHyperfilter, Bz.IsModulus star (Gal (R.F R.m m)) (S' m) (T' m)) →
  ∃ (G : ℕ → Geo Bz star ∅) (tow : ∀ m, ArtinGalois.ZZ.Tower (G m)),
    (∀ᶠ m in NatHyperfilter, (G m).G = Gal (R.F R.m m) ∧ (G m).S = S' m ∧ (G m).T = T' m) ∧
    ∀ (Z : ArtinGalois.Fam.Over b 𝓕.A) (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) →
      ∀ᶠ m in NatHyperfilter, ∃ ι : (tow m).Lim →+* (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ι.Finite ∧
        (∀ Yn π', IsFiniteOrderLevelPoint R m (Zn m) Yn π' →
          ∃ j, ∃ y' : ((tow m).D j).R →+* ℂ_[J.p], ∃ ev : WittExtendedSubring (G m).O ⊗[(G m).O] ((tow m).D j).R →+* ℂ_[J.p],
            ((tow m).D j).OccursInComplex (RingHom.id _) y' π' ∧ (∀ o r, ev (o ⊗ₜ r) = o * y' r) ∧ ∀ a : (tow m).Lim, Yn (ι a) = ev (a.1 j)) ∧
        ∀ v ∉ (G m).S, ∀ i, ∃ h : (Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c'), ∀ Yn π', IsFiniteOrderLevelPoint R m (Zn m) Yn π' →
          Yn h = (π'.H Bz.ι v).coeff i

def HidaExt : Prop := ArtinGalois.ZV.AllSl fun _ D c A 𝔊 _ 𝓕 a b Sl _ => ∀ (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
  (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z →
  (∃ z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ, (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t))) ∧
    ∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) → (∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ᶠ n in NatHyperfilter, ∃! yn, ArtinGalois.Fam.FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn) →
  ∀ᶠ m in NatHyperfilter, ∃ H : HidaFac ((Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')), ∀ i (a : H.Λ i),
    (∀ Y' : H.Λ i →+* ℂ_[_], (∃ π', IsFiniteOrderLevelPoint R m (Zn m) ((Y'.comp (Pi.evalRingHom H.Λ i)).comp H.q.toRingHom) π') →
      Y' a = 0) → a = 0
end concl
def HidaExtN : Prop := ∀ [CanP], HidaExt
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZX.ReachK → TowHida → HidaExt →
  ArtinGalois.LevelBaseChangePoints.BaseChangePointExistsZero → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm →
  ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.ZX.ReachK → TowHida → HidaExt → ArtinGalois.LevelBaseChangePoints.BaseChangePointExistsOne → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IwasawaAlgebraFiniteness.CoefficientExtensionFinite → ArtinGalois.HidaExtensionTowerImage.TowImFin → SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  TowHidaK
def TowHidaN : Prop := ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IwasawaAlgebraFiniteness.CoefficientExtensionFinite → ArtinGalois.HidaExtensionTowerImage.TowImFin → SMOInf → ArtinGalois.ChainDataNoPatchingPrimes.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  ArtinGalois.ChainDataNoPatchingPrimes.BaseChangeFormOfDatum → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → TowHida
def CenExN : Prop := ∀ [CanP], ArtinGalois.Fam.AutomorphicInputs → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZV.CenEx
end ArtinGalois.FiniteOrderLevelPoints
