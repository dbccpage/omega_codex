import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ : Type}

theorem gaussNorm_le_gaussNorm_add_of_lt {a e : MvPowerSeries σ K} (ha : IsInUnitTateAlgebra a) (he : IsInUnitTateAlgebra e) (h : gn e < gn a) :
    gn a ≤ gn (a + e) := by
  have h1 : gn a ≤ max (gn (a + e)) (gn e) := by
    have := gaussNorm_sub_le_max (ha.add he) he
    rwa [add_sub_cancel_right] at this
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · linarith

theorem co_le1_add {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) (hf1 : gn f ≤ 1)
    (hh1 : gn h ≤ 1) : gn (f + h) ≤ 1 :=
  (gaussNorm_add_le_max₂ hf hh).trans (max_le hf1 hh1)

theorem co_le1_mul {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) (hf1 : gn f ≤ 1)
    (hh1 : gn h ≤ 1) : gn (f * h) ≤ 1 :=
  (gaussNorm_mul_le₂ hf hh).trans (mul_le_one₀ hf1 (gaussNorm_nonneg₂ h) hh1)

theorem co_le_C {c : K} {h : MvPowerSeries σ K} (hh1 : gn h ≤ 1) : gn (C c * h) ≤ ‖c‖ := by
  rw [gaussNorm_C_mul]
  calc ‖c‖ * gn h ≤ ‖c‖ * 1 := by gcongr
    _ = ‖c‖ := mul_one _

theorem gaussNorm_one_add_of_lt_one [Fintype σ] {w : MvPowerSeries σ K} (hw : IsInUnitTateAlgebra w) (h : gn w < 1) :
    gn (1 + w) = 1 := by
  apply le_antisymm
  · exact (gaussNorm_add_le_max₂ isInUnitTateAlgebra_one hw).trans (max_le gaussNorm_one.le h.le)
  · have := gaussNorm_le_gaussNorm_add_of_lt isInUnitTateAlgebra_one hw (by rw [gaussNorm_one]; exact h)
    rwa [gaussNorm_one] at this


end

end AbsoluteGrothendieck.UltrametricPolydiscs
