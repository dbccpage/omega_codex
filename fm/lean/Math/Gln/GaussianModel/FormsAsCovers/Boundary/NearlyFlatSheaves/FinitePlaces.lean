import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Filter NumberField
open scoped ContDiff
variable {n m N : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {d : P → Chain m} {ψ : ℝ → ℝ}

theorem zp_mem_units (U : Tests.Flat.IsUnits c) (z : ∀ p, (c p).z = 0) (o : N ≠ 0) : (fun p => (c p).zp N) ∈ units P := by
  simp only [← Tube.anomaly_eq (z _) o]; exact U.unit _

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero m] [HasField m] [RankOne m] [IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))]

variable (d) in
def thetaProfileValue : P → ℝ := fun p => (d p).val (thetaUnit m 0)

variable (N c d ψ) in
def edge : P → ℝ := fun p => thetaProfileValue d p - band (d p) ψ + max (2 * (c p).zp N - band (d p) ψ) 0

theorem places (U : IsChains c) (V : IsChains d) (fc : ∀ p, Graph.IsFinite (c p)) (fd : ∀ p, Graph.IsFinite (d p)) (trop : ∀ p, Tube.Tropical (c p) (graph (d p)))
    (o : N ≠ 0) (s : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (pos : 0 ≤ ψ) (le : ψ ≤ profile m) :
    Places c (thetaProfileValue d) (fun p => max (band (d p) ψ - (c p).zp N) 0) (edge N c d ψ) := by
  have sum (p) : HasSum (fun σ => graph (d p) σ * profile m σ) (thetaProfileValue d p) := by simpa using! hasSum_thetaUnit (V.fixed p) (fd p) 0
  have term (p σ) : 0 ≤ graph (d p) σ * profile m σ := mul_nonneg (graph_nonneg ..) (profile_pos (le_two m) _).le
  have facts (p) : 0 ≤ (c p).zp N ∧ 0 ≤ band (d p) ψ ∧ band (d p) ψ ≤ thetaProfileValue d p :=
    have a (σ) : 0 ≤ graph (d p) σ * ψ σ := mul_nonneg (graph_nonneg ..) (pos σ)
    have b (σ) := mul_le_mul_of_nonneg_left (le σ) (graph_nonneg (d p) σ)
    ⟨le_max_right .., tsum_nonneg a, hasSum_le b ((sum p).summable.of_nonneg_of_le a b).hasSum (sum p)⟩
  have unit : thetaProfileValue d ∈ units P := V.unit _
  have W : Tests.Flat.IsUnits c := ⟨U.unit, U.bound⟩
  obtain ⟨u, v, cu, cv, e⟩ := V.flatOn_finite_band s k
  replace cu : IsConvex fun p => band (d p) ψ := cu.congr fun p => (e p (fd p)).1.symm
  replace cv : IsConvex fun p => -band (d p) ψ := cv.congr fun p => by linarith [(e p (fd p)).2]
  have up (p) : 0 ≤ thetaProfileValue d p := (sum p).nonneg (term p)
  refine ⟨⟨U.unit, U.bound⟩, U.fixed, Tower.dwells ⟨U.unit, U.bound⟩ U.fixed trop fc up fun R => ?_, ⟨up, .of_unit unit, .of_unit (neg_mem unit)⟩,
    ⟨(cu.isDivisor.sub (W.isConvex_zp₂ N).isDivisor).max .zero, fun _ => le_max_right .., fun p => ?_⟩,
    ⟨((IsConvex.of_unit unit).add cv).add ((((W.isConvex_zp₂ N).const_mul zero_le_two).add cv).max .zero), fun p => ?_, fun p => ?_⟩,
    ⟨fun p => (c p).zp N, ⟨N, o, 1, zero_le_one, fun p => ?_⟩, fun p => ?_⟩, fun N o => ?_⟩
  · let b : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by simp⟩
    obtain ⟨K, pK, le⟩ := exists_le_profile (d := m) (le_two m) b.continuous b.hasCompactSupport
    refine ⟨K, by positivity, fun p σ l => ?_⟩
    have e : b σ = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l.trans ((le_abs_self R).trans (lt_add_one _).le)))
    grw [← le_hasSum (sum p) σ fun _ _ => term .., mul_left_comm]
    exact le_mul_of_one_le_right (graph_nonneg ..) (by simpa [e] using le σ)
  any_goals have := facts p; simp only [edge, two_nsmul, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; clear * - this; grind
  · simpa [legs, (fc p).1, (fc p).2, abs_of_nonneg (facts p).1] using show 0 ≤ (c p).mirror.zp N from le_max_right ..
  · have : (fun p => legs (c p) N) ∈ units P := by
      simpa [legs, (fc _).1, (fc _).2] using! add_mem (zp_mem_units W (fc · |>.1) o) (zp_mem_units W.mirror (fc · |>.2) o)
    exact ⟨.of_unit this, .of_unit (neg_mem this)⟩

end FormsAsCovers.Boundary.Flat
