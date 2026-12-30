import Gln.GaussianModel.AllRanks.Ball.Gap.HeatEquation

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]

theorem Motion.euclid [LocallyCompactSpace Q] [T2Space Q] (M : Motion n Q) : Nonempty (Euclid M) := by
  borelize Q
  let _ : MeasureSpace Q := ⟨.addHaar⟩
  have : (volume : Measure Q).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := Q)).IsAddHaarMeasure
  have : (volume : Measure Q).Regular := inferInstanceAs (Measure.addHaar (G := Q)).Regular
  exact M.frame.map Frame.euclid

end Grand.Ball.Gap
