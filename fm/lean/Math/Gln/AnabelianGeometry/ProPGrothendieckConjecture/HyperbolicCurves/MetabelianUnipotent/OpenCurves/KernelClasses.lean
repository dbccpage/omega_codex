import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.MatchedRowDependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.IntertwinerSupport

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem h5_k (y8 : Y8) : h5_K := by
  rintro p _ X hp Q _ _ _ _ _ _ A ok P _ _ _ _ _ _ A₀ t0 u uq Γ g₀ g ai l G G' fo wv - gd ⟨a, R₀, V₀, T₀, f₀, a1, a2, a3, a4, a5⟩ ⟨r, R, V, T, f, c1, c2, c3, c4, -⟩
  have hT : ∀ j, j ∈ T := fun j => (c3 j).2.2.2.1.2 (gd.2.2 _ (c3 j).2.2.1)
  exact ⟨a, r, R₀, R, V₀, V, T₀, (ai ∅ l r R 0 Set.finite_empty fo c1 (by simp)).1, fun i => ⟨(a3 i).2.2.1, (a3 i).2.2.2.1.2, fun m d o => (((a3 i).2.2.2.2 m).2 d o).1⟩,
    fun j => ⟨(c3 j).2.2.1, ((c3 j).2.2.2.2 (hT j)).1, fun d o => (((c3 j).2.2.2.2 (hT j)).2 d o).1⟩, a5, fun S β fS b1 b2 b3 =>
    (intertwiner_support_subset_matched_relation y8 hp t0 ok.1 uq g₀ g ai fo wv ⟨a1, a2, fun i => ⟨(a3 i).1, (a3 i).2.1⟩, a4⟩ ⟨c1, c2, fun j => ⟨(c3 j).1, (c3 j).2.1⟩, c4⟩ hT fS β b1 b2 b3).2⟩
theorem h5_of (ro : RowsOfRankTwo) (y8 : Y8) (m55 : ThreeMatchedPointsOfLift) (_ : OpenFrequentParallelPair) (lf : WeightZeroClassesLift) : H5 := h5_end (h5_core ro m55 (h5_k y8)) lf
end ProPGrothendieck.HyperbolicCurves
