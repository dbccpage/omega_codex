import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ChainDatum
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Slices
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.Specialization
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.HidaTowerFiniteness
def DimPos : Prop := ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (n : ℕ) (χ : ArtinGalois.Fam.Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ),
  ArtinGalois.Fam.IsForm n χ φ → ArtinGalois.Aut.Sph φ → ∃ d, 0 < d ∧ ArtinGalois.Fam.IsLevelFixedDimension φ d
def NormFin : Prop := ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (c : ArtinGalois.Fam.Coef B),
  IsNoetherianRing (ArtinGalois.Fam.WeightIwasawaAlgebra D c) ∧ IsIntegrallyClosed (ArtinGalois.Fam.WeightIwasawaAlgebra D c)
def SMOUnr : Prop := ∀ (K : DworkFamily.St.Fld) [NumberField K] (n : ℕ) (φ φ' : RamanujanSelberg.G K n → ℂ), RamanujanSelberg.IsCuspForm φ →
  RamanujanSelberg.IsCuspForm φ' → ArtinGalois.Aut.Sph φ → ArtinGalois.Aut.Sph φ' → (∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a) →
  ∀ w a, ArtinGalois.Fam.SatAt w φ a → ArtinGalois.Fam.SatAt w φ' a
def HidaTowerBaseFieldOfInputs : Prop := ∀ [CanP], DimPos → NormFin → SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp →
  ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.HidaTowerLayers.TowHidaK
def TowHidaN : Prop := ∀ [CanP], ArtinGalois.ReachedChainData.DatReach → DimPos → NormFin → SMOUnr → ArtinGalois.Fam.WeightRingProperties → ArtinGalois.HidaTowerLayers.TowHidaK →
  ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists → ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.ToralBaseChangeIsForm →
  ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm → ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.HidaLevelTowers.TowHida
end ArtinGalois.HidaTowerFiniteness
