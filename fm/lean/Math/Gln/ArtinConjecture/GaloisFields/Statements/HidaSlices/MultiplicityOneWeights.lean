import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerHypotheses
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.StrongMultiplicityOneWeights
def SMOInf : Prop := ∀ (K : DworkFamily.St.Fld) [NumberField K] (n : ℕ) (φ φ' : RamanujanSelberg.G K n → ℂ), RamanujanSelberg.IsCuspForm φ →
  RamanujanSelberg.IsCuspForm φ' → ArtinGalois.Aut.Sph φ → ArtinGalois.Aut.Sph φ' → (∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a) →
  ∀ π π' : ArtinSoluble.Z.Form, ArtinGalois.ZW.IsOf π φ → ArtinGalois.ZW.IsOf π' φ' → ∀ g, π.wt g = π'.wt g
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], SMOInf → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel →
  ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence →
  ArtinGalois.HidaTowerLayers.TowHidaK
def TowHidaN : Prop := ∀ [CanP], SMOInf → ArtinGalois.ReachedChainData.DatReach → ArtinGalois.HidaTowerFiniteness.DimPos → ArtinGalois.HidaTowerFiniteness.NormFin → ArtinGalois.HidaTowerFiniteness.SMOUnr → ArtinGalois.Fam.WeightRingProperties →
  ArtinGalois.HidaTowerLayers.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn →
  ArtinGalois.Fam.ToralBaseChangeIsForm → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.HidaLevelTowers.TowHida
end ArtinGalois.StrongMultiplicityOneWeights
