import Gln.ForMathlib.CatZeroCone.ConeEstimates
import Gln.ForMathlib.CatZeroCone.Ultralimit

open Filter Topology CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ν : ℝ}

variable (X ν) in
structure BusemannPairing where
  pair : X → X → ℝ
  weight_nonneg : 0 ≤ ν
  inner_le : ∀ y x, ν * ⟪y, x⟫ ≤ pair y x
  zero_right : ∀ y, pair y 0 = 0
  smul_left : ∀ (t : ℝ≥0) y x, pair (t • y) x = t * pair y x
  four_points : ∀ y y' x x', 2 * (pair y x - pair y' x - (pair y x' - pair y' x') + pair x x') ≤
    ν * (dist y y' ^ 2 + ‖x‖ ^ 2 + ‖x'‖ ^ 2)

namespace BusemannPairing

variable (P : BusemannPairing X ν) (y y' x w x' : X)

@[simp] theorem zero_left : P.pair 0 x = 0 := by simpa [zero_smul] using P.smul_left 0 0 x

noncomputable def defect : ℝ := ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - P.pair x x'

theorem two_directions : 2 * (P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x')) ≤
    ν * dist y y' ^ 2 + 2 * P.defect x x' := by
  linarith [P.four_points y y' x x', defect.eq_1 P x x']

theorem defect_nonneg : 0 ≤ P.defect x x' := by simpa using P.two_directions 0 0 x x'

theorem defect_le_dist_sq : 2 * P.defect x x' ≤ ν * dist x x' ^ 2 := by
  grw [defect, ← P.inner_le, dist_sq_eq]
  linarith

theorem sub_sub_le_sqrt :
    P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
      dist y y' * √(ν * (2 * P.defect x x')) := by
  rw [Real.sqrt_mul P.weight_nonneg, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
  have expansion := P.two_directions (t • y) (t • y') x x'
  simp only [smul_left, dist_smul_smul, mul_pow, Real.sq_sqrt, P.weight_nonneg,
    mul_nonneg zero_le_two (defect_nonneg ..)] at expansion ⊢
  linarith

theorem sub_sub_le : P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
    dist y y' * (ν * dist x x') := by
  have weight_nonneg := P.weight_nonneg
  grw [sub_sub_le_sqrt, defect_le_dist_sq, ← mul_assoc ν, ← sq, ← mul_pow,
    Real.sqrt_sq (by positivity)]

theorem pair_sub_pair_le_mul_dist_left : P.pair y x - P.pair y' x ≤ ν * ‖x‖ * dist y y' := by
  simpa [zero_right, norm_def, mul_comm] using P.sub_sub_le y y' x 0

theorem pair_sub_pair_le_mul_dist_right : P.pair y x - P.pair y x' ≤ ‖y‖ * (ν * dist x x') := by
  simpa [norm_def] using P.sub_sub_le y 0 x x'

theorem abs_pair_sub_le : |P.pair y x - P.pair y' x'| ≤
    ν * ‖x‖ * dist y y' + ‖y'‖ * (ν * dist x x') := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.pair_sub_pair_le_mul_dist_left y y' x, P.pair_sub_pair_le_mul_dist_right y' x x']
  · rw [dist_comm, dist_comm x]
    linarith [P.pair_sub_pair_le_mul_dist_left y' y x, P.pair_sub_pair_le_mul_dist_right y' x' x]

@[fun_prop] theorem continuous_pair : Continuous (P.pair · x) :=
  (LipschitzWith.of_le_add_mul' (ν * ‖x‖) fun y y' => by
    linarith [P.pair_sub_pair_le_mul_dist_left y y' x]).continuous

theorem abs_pair_le : |P.pair y x| ≤ ν * ‖x‖ * ‖y‖ := by
  simpa [norm_def y] using P.abs_pair_sub_le y 0 x x

variable {w x x'}

theorem pair_eq_of_defect_nonpos (h : P.defect x x' ≤ 0) : P.pair y x = P.pair y x' := by
  simpa [h.antisymm (P.defect_nonneg ..), ← le_antisymm_iff] using
    And.intro (P.sub_sub_le_sqrt y 0 x x') (P.sub_sub_le_sqrt 0 y x x')

theorem inner_le_pair_sub (near : dist x' x ≤ ‖w‖) (gain : ν * ‖w‖ ^ 2 ≤ P.pair w x' - P.pair w x) :
    ν * ⟪w, y⟫ ≤ P.pair y x' - P.pair y x := by
  have weight_nonneg := P.weight_nonneg
  have short : 2 * P.defect x' x ≤ ν * ‖w‖ ^ 2 := by grw [defect_le_dist_sq, near]
  suffices ν * ⟪w, y⟫ - (P.pair y x' - P.pair y x) ≤ √ν * ‖y‖ * 0 by linarith
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity [norm_nonneg y]) le_rfl
    fun t => ?_
  have expansion : 2 * (P.pair w x' - t * P.pair y x' - (P.pair w x - t * P.pair y x)) ≤
      ν * (‖w‖ ^ 2 + (t * ‖y‖) ^ 2 - 2 * (t * ⟪w, y⟫)) + 2 * P.defect x' x := by
    simpa only [smul_left, dist_sq_eq, norm_smul, inner_smul_right] using
      P.two_directions w (t • y) x' x
  rw [mul_pow, mul_pow, Real.sq_sqrt weight_nonneg]
  linarith

theorem pair_add_inner_le_pair_coneAdd_of_pair_le (exact : P.pair w x ≤ ν * ⟪w, x⟫) :
    P.pair y x + ν * ⟪w, y⟫ ≤ P.pair y (x ∔ w) := by
  refine le_sub_iff_add_le'.1 (P.inner_le_pair_sub y (by rw [dist_comm, dist_self_coneAdd]) ?_)
  grw [exact, ← P.inner_le, coneAdd_comm, inner_self_coneAdd, mul_add, add_sub_cancel_right]

def excess (y x : X) : ℝ := P.pair y x - ν * ⟪y, x⟫

noncomputable def ofPoint (Ξ : X) : BusemannPairing X 1 where
  pair y x := ⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫
  weight_nonneg := zero_le_one
  inner_le y x := by linarith [inner_add_inner_le y Ξ x]
  zero_right y := by simp
  smul_left t y x := by simp only [inner_smul_left, mul_sub]
  four_points y y' x x' := by
    have cosines : dist (Ξ ∔ x) (Ξ ∔ x') ^ 2 ≤ ‖x'‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, Ξ ∔ x'⟫ - ⟪x, Ξ⟫) := by
      grw [dist_comm, dist_coneAdd_sq_le, dist_comm, dist_self_coneAdd]
    linarith [inner_sub_sub_add_le_dist_mul_dist y y' (Ξ ∔ x) (Ξ ∔ x'),
      two_mul_le_add_sq (dist y y') (dist (Ξ ∔ x) (Ξ ∔ x'))]

def comap {f : Y → X} (hf : IsNormPreservingContraction f) : BusemannPairing Y ν :=
  have weight_nonneg := P.weight_nonneg
  { pair y x := P.pair (f y) (f x)
    weight_nonneg
    inner_le y x := by grw [hf.inner_le_inner_map, P.inner_le]
    zero_right y := by rw [hf.map_zero, P.zero_right]
    smul_left t y x := by rw [hf.map_smul, P.smul_left]
    four_points y y' x x' := by grw [P.four_points, hf.dist_le, hf.map_norm, hf.map_norm] }

noncomputable def scale (e : ℝ≥0) {c ν' : ℝ} (hc : 0 ≤ c) (weight : ν' = c * e * ν) :
    BusemannPairing X ν' where
  pair y x := c * P.pair y (e • x)
  weight_nonneg := weight ▸ by positivity [P.weight_nonneg]
  inner_le y x := by
    grw [← P.inner_le, inner_smul_right, weight, mul_left_comm ν, mul_assoc, mul_assoc]
  zero_right y := by simp [zero_right]
  smul_left t y x := by rw [P.smul_left, mul_left_comm]
  four_points y y' x x' := by
    obtain rfl | pos := eq_zero_or_pos e
    · simp [zero_smul, zero_right, weight]
    have law := P.four_points (e • y) (e • y') (e • x) (e • x')
    simp only [smul_left, dist_smul_smul, norm_smul] at law
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
    rw [weight]
    linear_combination c * law

open Finset in
def sum {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (P : ∀ i, BusemannPairing Y (μ i))
    (hν : ν = ∑ i ∈ s, μ i) :
    BusemannPairing Y ν where
  pair y x := ∑ i ∈ s, (P i).pair y x
  weight_nonneg := hν ▸ sum_nonneg fun i _ => (P i).weight_nonneg
  inner_le y x := by simpa only [hν, sum_mul] using sum_le_sum fun i _ => (P i).inner_le y x
  zero_right y := sum_eq_zero fun i _ => (P i).zero_right y
  smul_left t y x := by simp only [smul_left, mul_sum]
  four_points y y' x x' := by
    simpa only [hν, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_add_distrib] using
      sum_le_sum fun i _ => (P i).four_points y y' x x'

open Ultralimit

variable {I : Type*} {𝒰 : Ultrafilter I} {Z : I → Type*} [∀ i, CatZeroCone (Z i)]
  (Q : ∀ i, BusemannPairing (Z i) ν) {u v : ∀ i, Z i} {ξ η : Ultralimit 𝒰 Z}

private theorem tendsto_limUnder_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰
      (𝓝 (limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i))) := by
  have hξ := ξ.represents_out
  have hη := η.represents_out
  have bound : Tendsto (fun i => ν * ‖ξ.out i‖ * ‖η.out i‖) 𝒰 (𝓝 (ν * ‖ξ‖ * ‖η‖)) :=
    (hξ.tendsto_norm.const_mul ν).mul hη.tendsto_norm
  have limit : Tendsto (fun i => (Q i).pair (η.out i) (ξ.out i)) 𝒰 _ :=
    𝒰.tendsto_limUnder_of_norm_le
    ((bound.eventually_le_const (lt_add_one _)).mono fun i => (abs_pair_le ..).trans)
  have error : Tendsto (fun i => ν * ‖ξ.out i‖ * dist (η.out i) (v i) +
      ‖v i‖ * (ν * dist (ξ.out i) (u i))) 𝒰 (𝓝 0) := by
    simpa using ((hξ.tendsto_norm.const_mul ν).mul (hη.tendsto_dist hv)).add
      (hv.tendsto_norm.mul ((hξ.tendsto_dist hu).const_mul ν))
  exact limit.congr_dist (squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_pair_sub_le ..) error)

variable (𝒰) in
noncomputable def ultralimit : BusemannPairing (Ultralimit 𝒰 Z) ν :=
  have pair (η ξ : Ultralimit 𝒰 Z) := tendsto_limUnder_pair Q η.represents_out ξ.represents_out
  have inner (η ξ : Ultralimit 𝒰 Z) := η.represents_out.tendsto_inner ξ.represents_out
  have norm_sq (ξ : Ultralimit 𝒰 Z) := ξ.represents_out.tendsto_norm.pow 2
  have dist_sq (ξ η : Ultralimit 𝒰 Z) := (ξ.represents_out.tendsto_dist η.represents_out).pow 2
  { pair η ξ := limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i)
    weight_nonneg := (nonempty_of_neBot (𝒰 : Filter I)).elim (Q · |>.weight_nonneg)
    inner_le η ξ := by
      exact le_of_tendsto_of_tendsto' ((inner η ξ).const_mul ν)
        (pair η ξ) fun i => (Q i).inner_le ..
    zero_right η := by
      simpa [zero_right, eq_comm] using tendsto_limUnder_pair Q η.represents_out .zero
    smul_left t η ξ := by
      refine tendsto_nhds_unique
        (tendsto_limUnder_pair Q (η.represents_out.smul t) ξ.represents_out) ?_
      simpa only [smul_left] using (pair η ξ).const_mul (t : ℝ)
    four_points η η' ξ ξ' := by
      refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
        (Q i).four_points (η.out i) (η'.out i) (ξ.out i) (ξ'.out i)
      all_goals apply_rules (transparency := .reducible) [Tendsto.add, Tendsto.sub, Tendsto.const_mul] }

theorem tendsto_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰 (𝓝 ((ultralimit 𝒰 Q).pair η ξ)) :=
  tendsto_limUnder_pair Q hv hu

variable (𝒰) {q : I → ℝ≥0} (pos : ∀ i, 0 < q i)

noncomputable def atScales : BusemannPairing (Ultralimit 𝒰 fun _ => X) ν :=
  ultralimit 𝒰 fun i => P.scale (q i) (inv_nonneg.2 (q i).2) (by simp [(pos i).ne'])

variable {𝒰} in
theorem tendsto_atScales {x y : I → X} {ξ η} (hy : Represents y η) (hx : Represents x ξ) :
    Tendsto (fun i => P.pair (y i) (q i • x i) / q i) 𝒰 (𝓝 ((P.atScales 𝒰 pos).pair η ξ)) := by
  simpa only [div_eq_inv_mul] using! tendsto_pair _ hy hx

end BusemannPairing

end EuclideanCone
