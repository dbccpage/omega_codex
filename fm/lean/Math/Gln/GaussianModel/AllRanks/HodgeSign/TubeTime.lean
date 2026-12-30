import Gln.GaussianModel.AllRanks.Chart.Cover

namespace Grand.HodgeSignConclusion

open MeasureTheory Set Tube

variable {n : ℕ} {N : Window} {R R' : ℝ} {c : Chain n}

def heights (N : Window) (R : ℝ) (c : Chain n) : Set ℝ := {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R}

theorem measurableSet_heights : MeasurableSet (heights N R c) := measurableSet_heightLE c N R

theorem volume_heights : volume (heights N R c) ≠ ⊤ := volume_heightLE c N R

theorem stay_eq : stay N R c = volume.real (heights N R c) := Tube.stay_eq N R c

theorem stay_nonneg : 0 ≤ stay N R c := Tube.stay_nonneg N R c

theorem stay_mono (l : R ≤ R') : stay N R c ≤ stay N R' c := Tube.stay_mono l c

theorem stay_eq_zero (h : c ∉ Omega N R) : stay N R c = 0 := stay_of_notMem h

end Grand.HodgeSignConclusion
