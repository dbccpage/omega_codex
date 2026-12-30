import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.BusemannPairing
import Gln.ForMathlib.ValuedLattice.RealFiltration.Action

open Filter Topology RealFiltration EuclideanCone EuclideanCone.Ultralimit CatZeroCone
open scoped NNReal RealInnerProductSpace

structure FiltrationPairing (L : Type*) [CompleteMetricLattice L] (ν : ℝ) extends
    BusemannPairing (RealFiltration L) ν where
  eq_lovasz : ∀ {y}, y.IsFinite → ∀ x, pair y x = y.lovasz fun T => pair (indicator T) x
  monotone_sub : ∀ {x x'}, x ≤ x' → Monotone fun y => pair y x' - pair y x

namespace FiltrationPairing

variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
    (x y : RealFiltration L)
  (c : ℝ)

noncomputable def degreeChange (T : L) : ℝ := P.pair (indicator T) x

@[simp] theorem degreeChange_bot : P.degreeChange x ⊥ = 0 := P.zero_left x

theorem translate_left : P.pair (y.translate c) x = P.pair y x + c * P.degreeChange x ⊤ := by
  have continuous : Continuous (translate (L := L) · c) :=
    (Isometry.of_dist_eq (dist_translate_translate · · c)).continuous
  refine dense_isFinite.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
  rw [P.eq_lovasz (hy.translate c), P.eq_lovasz hy]
  simpa using! lovasz_translate (hy.integrable_layerCakeIntegrand (P.degreeChange x)) c

@[simp] theorem degreeChange_top : P.degreeChange x ⊤ = ν * x.mean := by
  have le (c : ℝ) : ν * (c * x.mean) ≤ c * P.degreeChange x ⊤ := by
    simpa [inner_comm (const c), inner_const_right] using
      (P.inner_le (const c) x).trans_eq (P.translate_left x 0 c)
  linarith [le 1, le (-1)]

theorem translate_right : P.pair y (x.translate c) = P.pair y x + c * (ν * y.mean) := by
  have constant (x c) : P.pair (const c) x = ν * ⟪const c, x⟫ := by
    rw [inner_comm, inner_const_right, const, translate_left, P.zero_left, degreeChange_top]
    ring
  have le (x c) : P.pair y x + ν * (c * y.mean) ≤ P.pair y (x.translate c) := by
    simpa only [coneAdd_const, inner_comm (const c), inner_const_right] using
      P.pair_add_inner_le_pair_coneAdd_of_pair_le y (constant x c).le
  have back := le (x.translate c) (-c)
  rw [x.translate_translate, add_neg_cancel, x.translate_zero] at back
  linarith [le x c]

noncomputable def scale (e : ℝ≥0) {c ν' : ℝ} (hc : 0 ≤ c) (weight : ν' = c * e * ν) :
    FiltrationPairing L ν' where
  toBusemannPairing := P.toBusemannPairing.scale e hc weight
  eq_lovasz hy x := by simp only [BusemannPairing.scale, lovasz_const_mul, ← P.eq_lovasz hy]
  monotone_sub le := by
    simpa only [mul_sub] using! (P.monotone_sub (smul_le_smul_of_le e le)).const_mul hc

open Finset in
noncomputable def sum {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (P : ∀ i, FiltrationPairing L (μ i))
    (hν : ν = ∑ i ∈ s, μ i) : FiltrationPairing L ν where
  toBusemannPairing := .sum s (P · |>.toBusemannPairing) hν
  eq_lovasz hy x :=
    (sum_congr rfl fun i _ => (P i).eq_lovasz hy x).trans (hy.lovasz_sum ..).symm
  monotone_sub le _ _ h := by
    simpa only [sum_sub_distrib] using! sum_le_sum fun i _ => (P i).monotone_sub le h

variable {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
  (f : ∀ n, MetricLatticeHom L (L' n)) (Ξ : ∀ n, RealFiltration (L' n))

noncomputable def ofTower : FiltrationPairing L 1 :=
  let Q (n) := (BusemannPairing.ofPoint (Ξ n)).comap (isNormPreservingContraction_map (f n))
  let P := (BusemannPairing.ultralimit (hyperfilter ℕ+) Q).comap
    isConeEmbedding_ofConst.isNormPreservingContraction
  have pair (y x) : Tendsto (Q · |>.pair y x) (hyperfilter ℕ+) (𝓝 (P.pair y x)) :=
    BusemannPairing.tendsto_pair _ (.const y) (.const x)
  have mono (n) : Monotone (RealFiltration.map (f n)) := fun _ _ le a => (f n).mono (le a)
  { toBusemannPairing := P
    eq_lovasz {y} hy x := by
      have level (n) : (Q n).pair y x = lovasz (fun S => (Q n).pair (indicator S) x) y := by
        simpa only [lovasz_map, ← RealFiltration.map_indicator] using!
          inner_sub_inner_eq_lovasz (y.map (f n)) (Ξ n ∔ x.map (f n)) (Ξ n)
      exact tendsto_nhds_unique ((pair y x).congr level)
        ((hy.continuous_lovasz.tendsto _).comp (tendsto_pi_nhds.2 fun _ => pair ..))
    monotone_sub {x x'} le := by
      have level (n) : Monotone fun y => (Q n).pair y x' - (Q n).pair y x := by
        simpa only [Q, BusemannPairing.comap, BusemannPairing.ofPoint, sub_sub_sub_cancel_right]
          using! (monotone_inner_sub (coneAdd_mono le_rfl (mono n le))).comp (mono n)
      exact monotone_of_frequently_monotone_of_tendsto (.of_forall level)
        fun _ => (pair ..).sub (pair ..) }

theorem tendsto_ofTower :
    Tendsto (fun n => ⟪y.map (f n), Ξ n ∔ x.map (f n)⟫ - ⟪y.map (f n), Ξ n⟫) (hyperfilter ℕ+)
      (𝓝 ((ofTower f Ξ).pair y x)) :=
  BusemannPairing.tendsto_pair _ (.const y) (.const x)

theorem _root_.PNat.tendsto_hyperfilter_atTop : Tendsto PNat.val (hyperfilter ℕ+) atTop := by
  simpa only [Nat.cofinite_eq_atTop] using
    PNat.coe_injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite

variable {f} in
theorem tendsto_degreeChange_ofTower {S} {A : ∀ n, L' n} {C : ℝ}
    (near : ∀ n : ℕ+, n * dist (f n S) (A n) ≤ C) :
    Tendsto (fun n => ⟪indicator (A n), Ξ n ∔ x.map (f n)⟫ - ⟪indicator (A n), Ξ n⟫)
      (hyperfilter ℕ+) (𝓝 ((ofTower f Ξ).degreeChange x S)) := by
  let b (n y) := (BusemannPairing.ofPoint (Ξ n)).pair y (x.map (f n))
  have error (n : ℕ+) := calc |b n ((indicator S).map (f n)) - b n (indicator (A n))|
    _ ≤ ‖x‖ * √(dist (f n S) (A n)) := by
        grw [BusemannPairing.abs_pair_sub_le]
        simp [RealFiltration.norm_map, RealFiltration.map_indicator, dist_indicator_indicator]
    _ ≤ ‖x‖ * √(C / n) := by
        grw [(le_div_iff₀' (by simp)).2 (near n)]
        exact EuclideanCone.norm_nonneg x
  have small : Tendsto (fun n : ℕ => ‖x‖ * √(C / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt.const_mul ‖x‖
  exact (tendsto_ofTower ..).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) error (small.comp PNat.tendsto_hyperfilter_atTop))

end FiltrationPairing
