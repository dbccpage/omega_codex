import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HidaTower.Main
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.DatumForms
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.X.Fr
open ArtinGalois.Fam

theorem towHida_of [CanP] (hT : BaseChangeTowerProperties) (br : ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan) (dim : ArtinGalois.HidaTowerFiniteness.DimPos) (nf : ArtinGalois.HidaTowerFiniteness.NormFin) (hS : WeightRingProperties) (lev : ArtinGalois.ZZ.TensoredComplexIsLevel) (lat : ArtinGalois.ZZ.CommensurableTensorLatticeExists)
    (h51 : InterpolatingComplexExists) (h53 : SpecializedCohomologyLowDegrees) (dat : ArtinGalois.HidaTowerDatumForms.DatForm) : ArtinGalois.FiniteOrderLevelPoints.TowHida := by
  refine TowHida.towHida hT br dim nf hS lev lat h51 h53 fun J D A R ok => (dat J D A R ok).mono ?_
  rintro m ⟨D', L, e, -, -, -, fi, -, ram, nn, hnn, -, o, f⟩
  exact ⟨D'.lv nn hnn, ⟨L.ν, L.cont⟩, e, L.reach, o, fi, ram, f⟩

theorem tower_hida_family_holds : ArtinGalois.HidaTowerDatumForms.TowHidaN := by
  intro hT _ _ _ br _ _ dim nf _ hS _ lev lat _ h51 h53 _ _ dat _ _ _ _
  exact towHida_of hT br dim nf hS lev lat h51 h53 @dat
end ArtinSoluble.X.Fr
