import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.PushforwardMoments
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem spectralMeasureExists_holds : SpecThm → SpectralMeasureExists := by
  intro hST k _ _ _ r Z hr Sg w hc hi hk hm
  have := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨Φ, μ, hS⟩ := hST (HS Z Sg) (PlaceCartanIndex Sg r) (CartanHeckeOperator Z Sg) (commute_Tg_and_commute_star Z Sg)
  let u : SphericalL2Submodule₂ Z Sg := ⟨w, hc, hi, hk, hm⟩
  have hS' : SpecOut (CartanHeckeOperator Z Sg) Φ μ := hS
  refine ⟨Measure.map (piD Sg) (μ (toH Z Sg u)), fin_map hS' _, ?_, fun l l' hl => ⟨(F_int hS' _ l l').2, moment_map_eq_integral_heckeWord hS' u hl⟩⟩
  filter_upwards [ae_map_mem_spectralCarrier hS' (toH Z Sg u)] with y hy
  exact ⟨hy.1, fun v hv => by
    obtain ⟨t, ht, e⟩ := hy.2 v hv
    exact ⟨t, fun i => ann_ne (v := v) ht i, e⟩⟩

end ArtinGaloisProofs.HeckeSpectralMeasurePair

theorem ArtinGalois.BaseChangeLemmaOfInputs.spectralMeasureExistsReduction_holds : ArtinGalois.BaseChangeLemmaOfInputs.SpectralMeasureExistsReduction := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.SpectralMeasureExistsReduction
  intro _ hST _
  exact ArtinGaloisProofs.HeckeSpectralMeasurePair.spectralMeasureExists_holds hST
