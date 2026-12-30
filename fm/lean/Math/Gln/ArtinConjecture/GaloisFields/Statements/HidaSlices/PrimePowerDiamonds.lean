import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Diamonds
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.TowerImagePPowerDiamonds
def TowImFinD : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : ArtinSoluble.Z.Base p) (star : Bool) (Mx : Set QPlace)
  (G : ArtinGalois.Z.Geo B star Mx) (𝒯 : ArtinGalois.ZZ.Tower G) (O₀ W' W Δ : Type) [CommRing O₀] [CommGroup W'] [TopologicalSpace W']
  [ArtinSoluble.IsFiniteZpModule p W'] [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W] [CommGroup Δ] [Finite Δ]
  (κ₀ : O₀ ≃+* G.O) (ν : W' →ₜ* W) (Bc : Subring ℂ_[p]) (hB : ArtinGalois.Z.WittExtendedSubring G.O ≤ Bc) (δ : Δ →* Bcˣ)
  (e : ∀ j, MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ →+* (𝒯.D j).R),
  ν.toMonoidHom.range.FiniteIndex →
  (∃ s : Finset ℂ_[p], ∀ x ∈ Bc, ∃ a : ℂ_[p] → ℂ_[p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring G.O) ∧ x = ∑ t ∈ s, a t * t) →
  (∀ j, Function.Surjective (e j)) →
  (∀ j, RingHom.ker (e j) = Ideal.span ({x | ∃ h : W', x = algebraMap (ArtinSoluble.Iwasawa O₀ W') (MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ) (ArtinSoluble.Iwasawa.of O₀ (h ^ p ^ j)) - 1} ∪
    {x | ∃ d : Δ, x = MonoidAlgebra.of (ArtinSoluble.Iwasawa O₀ W') Δ (d ^ p ^ j) - 1})) →
  (∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) →
  (∀ j (o : O₀), e j (algebraMap (ArtinSoluble.Iwasawa O₀ W') (MonoidAlgebra (ArtinSoluble.Iwasawa O₀ W') Δ) (algebraMap O₀ _ o)) = algebraMap G.O (𝒯.D j).R (κ₀ o)) →
  (∃ n : ℕ, ∀ d : Δ, d ^ p ^ n = 1) →
  ∀ Φ : 𝒯.Lim →+* ArtinSoluble.Iwasawa Bc W,
    (∀ (U : OpenSubgroup W) (j : ℕ), (∀ g : W', ν (g ^ p ^ j) ∈ U) → (∀ d : Δ, δ (d ^ p ^ j) = 1) →
      ∃ T : ArtinGalois.Z.WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* ArtinSoluble.Iwasawa.Level Bc U,
        (∀ (o : ArtinGalois.Z.WittExtendedSubring G.O) (g : W') (d : Δ), T (o ⊗ₜ e j (MonoidAlgebra.single d (ArtinSoluble.Iwasawa.of O₀ g))) =
          algebraMap Bc (ArtinSoluble.Iwasawa.Level Bc U) ⟨o, hB o.2⟩ * MonoidAlgebra.single ((ν g : W) : W ⧸ U.toSubgroup) (δ d : Bc)) ∧
        ∀ a : 𝒯.Lim, ArtinSoluble.Iwasawa.proj U (Φ a) = T (a.1 j)) →
    Φ.Finite
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], TowImFinD → ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → ArtinGalois.IwasawaAlgebraFiniteness.CoefficientExtensionFinite → ArtinGalois.HidaExtensionTowerImage.TowImFin → SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  ArtinGalois.FiniteOrderLevelPoints.TowHidaK
end ArtinGalois.TowerImagePPowerDiamonds
