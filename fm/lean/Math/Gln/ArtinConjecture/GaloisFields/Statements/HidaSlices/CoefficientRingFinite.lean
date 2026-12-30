import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite02
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
namespace ArtinGalois.IntegralGeneratorsFiniteness
def CoefficientExtensionFiniteSpan : Prop := ∀ (B : ArtinGalois.Fam.Base) (c c' : ArtinGalois.Fam.Coef B), c.Ep ≤ c'.Ep → ∃ s : Finset ℂ_[B.p],
  (∀ t ∈ s, t ∈ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof B c'.Ep)) ∧
  ∀ x ∈ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof B c'.Ep), ∃ a : ℂ_[B.p] → ℂ_[B.p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring (ArtinGalois.ZZ.CoefficientSubring c)) ∧ x = ∑ t ∈ s, a t * t
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], ArtinGalois.ReachedDataRamification.TowImFinD → ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → CoefficientExtensionFiniteSpan → ArtinGalois.ReachedDataRamification.TowImFin → SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  ArtinGalois.FiniteOrderLevelPoints.TowHidaK
def TowHidaN : Prop := ∀ [CanP], ArtinGalois.IwasawaAlgebraFiniteness.IwasawaFiniteOverFiniteIndex → CoefficientExtensionFiniteSpan → ArtinGalois.ReachedDataRamification.TowImFin → SMOInf → ArtinGalois.ReachedDataRamification.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  ArtinGalois.FiniteOrderLevelPoints.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  ArtinGalois.ChainDataNoPatchingPrimes.BaseChangeFormOfDatum → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.FiniteOrderLevelPoints.TowHida
end ArtinGalois.IntegralGeneratorsFiniteness
