import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ChainData
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open ArtinGalois.ZW (Reached)
open ArtinGalois.HidaFactorExtension (HidaFac)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
open ArtinGalois.LevelBaseChangePoints (IsPtBC)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HidaExtensionTowerImage
section concl
variable [CanP]
def HidaExt : Prop := ArtinGalois.ZV.AllSl fun _ D c A 𝔊 _ 𝓕 a b Sl _ => ∀ (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
  (Zn : ∀ n, ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)), 𝓕.IsGoodComponent Z →
  (∃ z : Z.ext (ArtinGalois.Fam.oW b.c') →+* Sl.Λ, (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t))) ∧
    ∀ u, z (Z.eR _ u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u)) → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsHida 𝔊 n (Zn n)) → (∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ᶠ n in NatHyperfilter, ∃! yn, ArtinGalois.Fam.FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn) →
  ∀ᶠ m in NatHyperfilter, ∃ H : HidaFac ((Zn m).ext (ArtinGalois.Fam.integersToCompletedUnramified b.c')), ∀ i (a : H.Λ i),
    (∀ Y' : H.Λ i →+* ℂ_[_], (∃ π', IsPtBC 𝓕 R Z m (Zn m) ((Y'.comp (Pi.evalRingHom H.Λ i)).comp H.q.toRingHom) π') →
      Y' a = 0) → a = 0
end concl
def HidaExtN : Prop := ∀ [CanP], HidaExt
def TowImFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : ArtinSoluble.Z.Base p) (star : Bool) (Mx : Set QPlace)
  (G : ArtinGalois.Z.Geo B star Mx) (𝒯 : ArtinGalois.ZZ.Tower G) (W' W : Type) [CommGroup W'] [TopologicalSpace W'] [ArtinSoluble.IsFiniteZpModule p W']
  [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W] (ν : W' →ₜ* W) (Bc : Subring ℂ_[p]) (hB : ArtinGalois.Z.WittExtendedSubring G.O ≤ Bc)
  (e : ∀ j, ArtinSoluble.Iwasawa G.O W' →+* (𝒯.D j).R),
  ν.toMonoidHom.range.FiniteIndex →
  (∃ s : Finset ℂ_[p], ∀ x ∈ Bc, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring G.O) ∧ x = ∑ t ∈ s, a t * t) →
  (∀ j, Function.Surjective (e j)) →
  (∀ j, RingHom.ker (e j) = ArtinSoluble.Iwasawa.augIdeal G.O {g : W' | ∃ h : W', g = h ^ p ^ j}) →
  (∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) →
  (∀ j (o : G.O), e j (algebraMap G.O _ o) = algebraMap G.O (𝒯.D j).R o) →
  ∀ Φ : 𝒯.Lim →+* ArtinSoluble.Iwasawa Bc W,
    (∀ (U : OpenSubgroup W) (j : ℕ), (∀ g : W', ν (g ^ p ^ j) ∈ U) →
      ∃ T : ArtinGalois.Z.WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* ArtinSoluble.Iwasawa.Level Bc U,
        (∀ (o : ArtinGalois.Z.WittExtendedSubring G.O) (g : W'), T (o ⊗ₜ e j (ArtinSoluble.Iwasawa.of G.O g)) =
          algebraMap Bc (ArtinSoluble.Iwasawa.Level Bc U) ⟨o, hB o.2⟩ * MonoidAlgebra.single ((ν g : W) : W ⧸ U.toSubgroup) 1) ∧
        ∀ a : 𝒯.Lim, ArtinSoluble.Iwasawa.proj U (Φ a) = T (a.1 j)) →
    Φ.Finite
def SlicedBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZX.ReachK → ArtinGalois.LevelBaseChangePoints.TowHida → HidaExt →
  ArtinGalois.LevelBaseChangePoints.BaseChangePointExistsZero → ArtinGalois.SlicedFamiliesZeta.SlicedOverBaseField
def SlicedExtensionOfInputs : Prop := ∀ [CanP], ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm →
  ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.ZX.ReachK → ArtinGalois.LevelBaseChangePoints.TowHida → HidaExt → ArtinGalois.LevelBaseChangePoints.BaseChangePointExistsOne → ArtinGalois.SlicedFamiliesZeta.SlicedOverExtension
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IwasawaAlgebraFiniteness.CoefficientExtensionFinite → TowImFin → SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  ArtinGalois.LevelBaseChangePoints.TowHidaK
def TowHidaN : Prop := ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IwasawaAlgebraFiniteness.CoefficientExtensionFinite → TowImFin → SMOInf → ArtinGalois.ChainDataNoPatchingPrimes.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  ArtinGalois.LevelBaseChangePoints.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  ArtinGalois.ChainDataNoPatchingPrimes.BaseChangeFormOfDatum → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.LevelBaseChangePoints.TowHida
end ArtinGalois.HidaExtensionTowerImage
