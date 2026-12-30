import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.PointSequences
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (CanP Datum DatumLiesOver ContainsBadPlacesAbove)
open ArtinGalois.Z (Under)
open scoped Classical
noncomputable section
namespace ArtinGalois.ReachedChainData
def DatReach : Prop := ∀ [CanP] (J : ArtinGalois.Fam.Base) (D : Datum J) (A : ArtinGalois.Fam.F0 D) (R : ArtinGalois.ZW.Reached D A), D.SatisfiesStandingConditions →
  ∀ᶠ m in NatHyperfilter, ∃ (D' : Datum J) (L : DatumLiesOver D D'), D'.K = R.F R.m m ∧ ContainsBadPlacesAbove D D' ∧ D'.SatisfiesStandingConditions ∧ L.ν.range.FiniteIndex ∧
    ∀ S : Set QPlace, (∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w) →
      ∀ v ∉ S, ∀ w, Under D'.K v w → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.P ∪ D'.AuxiliaryPlaceSet₂ m) w
def TowHidaN : Prop := ∀ [CanP], DatReach → ArtinGalois.HidaTowerLayers.TowHidaK → ArtinGalois.ZZ.TensoredComplexIsLevel → ArtinGalois.ZZ.CommensurableTensorLatticeExists → ArtinGalois.Fam.CanHyp → ArtinGalois.Fam.InterpolatingComplexExists →
  ArtinGalois.Fam.SpecializedCohomologyLowDegrees → ArtinGalois.Fam.CmpIn → ArtinGalois.Fam.CountIn → ArtinGalois.Fam.ToralBaseChangeIsForm → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.ZV.ApproximantEulerConvergence → ArtinGalois.ZV.CuspidalBaseChangeIsForm →
  ArtinGalois.BaseChangeFormConverse.BaseChangeConverse → ArtinGalois.HidaLevelTowers.TowHida
end ArtinGalois.ReachedChainData
