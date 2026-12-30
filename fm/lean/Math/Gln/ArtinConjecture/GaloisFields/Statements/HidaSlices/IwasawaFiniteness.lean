import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ApproximantHypotheses
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
namespace ArtinGalois.IwasawaAlgebraFiniteness
def IwasawaFiniteOverFiniteIndex : Prop := ∀ (p : ℕ) [Fact p.Prime] (A W : Type) [CommRing A] [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W]
  (W₀ : Subgroup W), IsClosed (W₀ : Set W) → W₀.FiniteIndex → ∀ _ : ArtinSoluble.IsFiniteZpModule p W₀,
  ((ArtinSoluble.Iwasawa.push A (⟨W₀.subtype, continuous_subtype_val⟩ : W₀ →ₜ* W)).toRingHom).Finite
def CoefficientExtensionFinite : Prop := ∀ (B : ArtinGalois.Fam.Base) (c c' : ArtinGalois.Fam.Coef B), c.Ep ≤ c'.Ep → ∃ s : Finset ℂ_[B.p],
  ∀ x ∈ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof B c'.Ep), ∃ a : ℂ_[B.p] → ℂ_[B.p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring (ArtinGalois.ZZ.CoefficientSubring c)) ∧ x = ∑ t ∈ s, a t * t
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], IwasawaFiniteOverFiniteIndex → CoefficientExtensionFinite → SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  ArtinGalois.LevelBaseChangePoints.TowHidaK
def TowHidaN : Prop := ∀ [CanP], IwasawaFiniteOverFiniteIndex → CoefficientExtensionFinite → SMOInf → ArtinGalois.ReachedChainData.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  ArtinGalois.LevelBaseChangePoints.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  ArtinGalois.Fam.ToralBaseChangeIsForm → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.LevelBaseChangePoints.TowHida
end ArtinGalois.IwasawaAlgebraFiniteness
