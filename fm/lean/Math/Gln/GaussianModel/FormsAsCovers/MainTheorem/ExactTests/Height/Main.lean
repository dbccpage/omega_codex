import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.Main

noncomputable section

namespace FormsAsCovers.Summit.Height

open Filter Topology NumberField Grand FormsAsCovers.Infinity FormsAsCovers.Summit.Exact
open FormsAsCovers.Graph (IsGauss)
open FormsAsCovers.Near.Copy (isWhole)
open FormsAsCovers.Tests.Flat (Label std)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {n : ℕ} [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {pr : P → Graph.Pair n} {i : 𝓞 (Fld n)}
  {K : Patch.Complexify n (frank n)}

theorem eventually_hasHeight {t l} (hi : i * i = -1) (two : fdeg n = 2) (bases : Near.Copy.IsBases i K t l) (family : True.IsFamily pr) (rank : 2 ≤ frank n) :
    ∀ᶠ N in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ A : TubeFamily N pr ε, A.K = K → A.HasHeight := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨c, flags⟩ := eventually_flags hi two bases family
  obtain ⟨Q, R, q, r, height⟩ := Metric.exists_height (frank n) c rank
  filter_upwards [flags] with N flags
  filter_upwards [flags, self_mem_nhdsWithin] with ε flags (pos : 0 < ε) A same
  obtain ⟨unit, flags⟩ := flags
  unfold TubeFamily.HasHeight
  refine ⟨fun g => Q + MvPolynomial.C (Metric.volume (matOf K g)) * R, fun g => ?_, fun d => ?_, fun f j => ?_⟩
  · exact q.add (r.C_mul (Metric.volume (matOf K g)))
  · have entry (a b) : ContDiff ℝ 2 (matOf K · a b) := (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ matOf K).toContinuousLinearMap.contDiff
    have det : ContDiff ℝ 2 (matOf K · |>.det) := by simp only [Matrix.det_apply']; exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => entry ..)
    simpa [Metric.volume, -Real.log_pow] using (contDiffOn_const (c := Q.coeff d)).add (((det.norm_sq ℂ).contDiffOn.log (s := _root_.Metric.ball std ε) fun g m => by
      simpa [Matrix.isUnit_iff_isUnit_det] using unit g (_root_.Metric.ball_subset_closedBall m)).mul (contDiffOn_const (c := R.coeff d)))
  obtain ⟨close, F, slots⟩ := flags A same f j pulls_down
  obtain ⟨u, mem, e⟩ := (Patch.HasUnits.mk family.chains.2 family.chains.3).exists_z
  have one := norm_det_fore_eq_one hi two bases (f.h j)
  have edge := A.tubes.data.tube.edge
  have copy : Pulls (P := Near.Copy.Many n P A.j) fun y : Up P => (f.h j, down y) := fun _ c => pulls_down (c.2 _)
  have key := height (G := (A.patches f).G j ∘ down) (γ := (True.Tubes.frameComplexMatrix K (f.h j) * matOf K ·)) (K := _root_.Metric.closedBall std ε)
    (g := fun y => A.tubes.data.g (f.h j, down y)) F slots
  simp only [Metric.volume, Matrix.det_mul, norm_mul, one, one_mul] at key ⊢
  refine key ?_ ?_ ?_ (fun y m => ?_) ⟨3, by simp, fun y => ?_⟩ (isCompact_closedBall ..) ?_ ?_ (fun g m => ?_) (_root_.Metric.nonempty_closedBall.2 pos.le)
  · exact ⟨u ∘ down, pulls_down (.of_unit mem), pulls_down (IsConvex.of_unit (neg_mem mem)), funext fun _ => (e _).symm⟩
  · exact pulls_down A.concave
  · exact isWhole.div.2 (divisor_pull copy (isWhole.div.1 edge.div))
  · exact (close y m).trans (half_le_self pos.le)
  · obtain ⟨_, _, -, e⟩ := A.tubes.finds
    refine le_trans (min_le_left (A.tubes.e (f.h j, down y)) _) ?_
    simp [e, Pole.cutOff]
  · exact continuous_const.mul (matOf K).continuous_of_finiteDimensional
  · exact (convex_closedBall std ε).linear_image (.mulLeft ℝ (True.Tubes.frameComplexMatrix K (f.h j)) ∘ₗ matOf K)
  · exact ((Matrix.isUnit_iff_isUnit_det _).2 (.mk0 _ (norm_ne_zero_iff.1 (one.trans_ne one_ne_zero)))).mul (unit g m)

end FormsAsCovers.Summit.Height
