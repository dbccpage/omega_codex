import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.RestrictionMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
theorem lp_re' : W0 → (SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → J ≤ X.PointwiseFixingSubgroup {t} → ∀ V ∈ X.PP t Bᶜ, ∃ r b, IsSheetOverDisc X t B J V r b) → RestrictionSmallCharts := by
  intro w sh p _ X hp
  exact ⟨fun _ _ M M' i o => exists_chartRing_restriction M M' i o, fun t B J n ρ h hJ => ⟨sh p X hp t B J n ρ h hJ, isOpenUnramifiedOnChart_and_matrixCocycle w.2.2.2.2.2.2.1 hp h hJ⟩,
    fun _ _ _ _ _ _ h _ hW _ h0 l => re_small h hW h0 l⟩
end ProPGrothendieck.PadicSimpsonCocycles
