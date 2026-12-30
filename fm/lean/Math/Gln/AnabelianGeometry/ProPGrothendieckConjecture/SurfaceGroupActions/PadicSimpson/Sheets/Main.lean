import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.ApproximateIdempotent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.Solution

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem sheet_statement_of_base : W0 → H1 → LevelZeroOnSheet := fun w h p _ X hp c M t B J V ρ b => ⟨exists_chartRingElementCondition w p X hp c M t B J V ρ b, exists_solution_on_sheet w h p X hp c M t B J V ρ b⟩
end ProPGrothendieck.PadicSimpsonCocycles
