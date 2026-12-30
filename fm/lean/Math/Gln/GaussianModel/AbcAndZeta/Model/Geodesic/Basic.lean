import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Convexity
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Compactness
import Gln.ForMathlib.Convex.Bounded

open Finset Filter Topology

abbrev Plane : Type := ℝ × ℝ

theorem Seminorm.apply_mul_mk_mul (ν : Seminorm ℝ Plane) (t x y : ℝ) :
    ν (t * x, t * y) = |t| * ν (x, y) :=
  map_smul_eq_mul ν t (x, y)

namespace Tensor

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {V : Type}

variable (K) in
@[ext (flat := false)] structure GeodesicFunctional extends Functional K Plane where
  isBetween (p q) : ∀ r ∈ Set.Icc (0 : ℝ) 1, toFunctional.IsBetween r p ((1 - r) • p + r • q) q

namespace GeodesicFunctional

open Functional

noncomputable instance : CoeFun (GeodesicFunctional K) fun _ => Classes K Plane → ℝ :=
  ⟨(·.toFunctional)⟩

variable (F : GeodesicFunctional K)

theorem comap_le_rpow_mul_rpow (a : Classes K V) (y y' : V → Plane) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hsr : s + r = 1) :
    F.comap (s • y + r • y') a ≤ F.comap y a ^ s * F.comap y' a ^ r := by
  obtain rfl : s = 1 - r := eq_sub_of_add_eq hsr
  have r_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.mp hs⟩
  exact F.comap_le_of_isBetween a r_mem fun v => F.isBetween _ _ r r_mem

theorem comap_add_const (y : V → Plane) (c : Plane) : F.comap (y · + c) = F.comap y :=
  DFunLike.ext _ _ fun a => by
  have convex : ConvexOn ℝ Set.univ (F.comap · a) :=
    ⟨convex_univ, fun y _ y' _ _ _ hs hr hsr => (F.comap_le_rpow_mul_rpow a y y' hs hr hsr).trans
      (Real.geom_mean_le_arith_mean2_weighted hs hr (nonneg ..) (nonneg ..) hsr)⟩
  obtain ⟨b, const⟩ := exists_comap_const_le Plane a
  simpa using! convex.apply_add_eq_of_le_on_line (v := fun _ => c) (c := 0)
    (fun _ => by simpa [Pi.smul_def] using const _ _) y

theorem dist_eq_dist_zero (p q : Plane) : F.dist p q = F.dist 0 (q - p) := by
  simpa using congrArg (dist · 0 (q - p)) (F.comap_add_const id p)

noncomputable def norm : Seminorm ℝ Plane :=
  .of (F.dist 0)
    (fun p q => by simpa [F.dist_eq_dist_zero p] using F.dist_triangle 0 p (p + q)) fun t p => by
    wlog ht : 0 ≤ t generalizing t
    · simpa [F.dist_comm 0 (t • p), F.dist_eq_dist_zero (t • p)] using this (-t) (by linarith)
    have pos : 0 < t + 1 := by positivity
    have along {s} (hs : s ∈ Set.Icc 0 (t + 1)) :
        F.dist 0 (s • p) = s / (t + 1) * F.dist 0 ((t + 1) • p) := by
      simpa [smul_smul, pos.ne'] using
        (F.isBetween 0 ((t + 1) • p) _ (unitInterval.div_mem hs.1 pos.le hs.2)).left
    rw [Real.norm_of_nonneg ht, along ⟨ht, by simp⟩, ← one_smul ℝ p, along ⟨zero_le_one, by simpa⟩]
    simp [div_eq_mul_inv, mul_assoc]

theorem dist_eq_norm_sub (p q : Plane) : F.dist p q = F.norm (q - p) :=
  F.dist_eq_dist_zero p q

noncomputable def comapLinear (A : Plane →ₗ[ℝ] Plane) : GeodesicFunctional K where
  toFunctional := F.comap A
  isBetween p q r hr := by simpa [isBetween_iff] using F.isBetween (A p) (A q) r hr

@[simp] theorem norm_comapLinear (A : Plane →ₗ[ℝ] Plane) (p : Plane) :
    (F.comapLinear A).norm p = F.norm (A p) :=
  (F.dist_comap ..).trans (by simp [F.dist_eq_norm_sub])

def ofDistEq {Ω : Type} [CommRing Ω] [ValuedDomainWithHeight Ω] (G : Functional Ω Plane)
    (h : G.dist = F.dist) : GeodesicFunctional Ω where
  toFunctional := G
  isBetween p q r hr := by simpa only [isBetween_iff, h] using F.isBetween p q r hr

class IsHomogeneous : Prop where
  comap_smul {V : Type} (y : V → Plane) (a : Classes K V) {t : ℝ} (ht : 0 < t) :
    F.comap (t • y) a = F.comap y a ^ t

def HasCurvature (κ : ℝ) : Prop := (fun t => F.norm (t, 1) - 1 - κ * t ^ 2) =o[𝓝 0] (· ^ 2)

variable {F} in
theorem HasCurvature.eventually_norm_le {κ κ' : ℝ} (h : F.HasCurvature κ) (lt : κ < κ') (x : ℝ) :
    ∀ᶠ y in atTop, F.norm (x, y) ≤ y + κ' * x ^ 2 * y⁻¹ := by
  filter_upwards
    [(tendsto_id.const_div_atTop x).eventually (h.def (sub_pos.2 lt)), eventually_gt_atTop 0]
    with y (near : |F.norm (x / y, 1) - 1 - κ * (x / y) ^ 2| ≤ _ * |(x / y) ^ 2|) pos
  calc _ = y * F.norm (x / y, 1) := by
        simpa [abs_of_pos pos, mul_div_cancel₀, pos.ne'] using F.norm.apply_mul_mk_mul y (x / y) 1
    _ ≤ y * (1 + κ' * (x / y) ^ 2) := by
        gcongr
        linarith [(le_of_abs_le near).trans_eq (congrArg _ (abs_sq _))]
    _ = _ := by field

variable {F} in
theorem HasCurvature.norm_zero_mk {κ : ℝ} (h : F.HasCurvature κ) (y : ℝ) : F.norm (0, y) = |y| := by
  have north : F.norm (0, 1) = 1 := by simpa [sub_eq_zero] using h.isBigO.eq_zero_imp.self_of_nhds
  simpa [north] using F.norm.apply_mul_mk_mul y 0 1

variable {F} in
theorem HasCurvature.pos {κ : ℝ} (h : F.HasCurvature κ) (wide : 0 < F.norm (1, 0)) : 0 < κ := by
  by_contra! le
  set e := F.norm (1, 0)
  have near := h.eventually_norm_le (κ' := 2000⁻¹ * e ^ 2) (le.trans_lt (by positivity))
  obtain ⟨y, ⟨right, left⟩, hy⟩ :=
    (((near e⁻¹).and (near (-e⁻¹))).and (eventually_ge_atTop 1)).exists
  simp only [neg_sq, mul_assoc _ (e ^ 2), ← mul_pow, mul_inv_cancel₀ wide.ne', one_pow, mul_one]
    at left right
  have pos := one_pos.trans_le hy
  set d := y + 2000⁻¹ * y⁻¹
  have across : F.dist (-e⁻¹, 0) (e⁻¹, 0) = 2 := by
    simpa [e, F.dist_eq_norm_sub, ← two_mul, abs_of_pos wide, wide.ne'] using
      F.norm.apply_mul_mk_mul (2 * e⁻¹) 1 0
  have close := calc 2 * Real.log 2
    _ = F.dist (-e⁻¹, 0) (e⁻¹, 0) * Real.log 2 := by rw [across]
    _ ≤ (2 * d - F.dist (0, -y) (0, y)) * (48 / (10 * y)⁻¹) + (4 * d + 2) * (10 * y)⁻¹ :=
      F.uniform_convexity
        (by simp [F.dist_eq_norm_sub, left, right]) (by simp [F.dist_comm (0, y), F.dist_eq_norm_sub, left, right])
        ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    _ = 22 / 25 + y⁻¹ / 5 + y⁻¹ ^ 2 / 5000 := by
      simp [d, F.dist_eq_norm_sub, h.norm_zero_mk, abs_of_pos, pos, field]
      ring
    _ ≤ 22 / 25 + 1⁻¹ / 5 + 1⁻¹ ^ 2 / 5000 := by gcongr
  linarith [Real.log_two_gt_d9]

class IsCurved : Prop where
  pos : ∀ p ≠ 0, 0 < F.norm p
  hasCurvature : F.HasCurvature 1

variable [F.IsCurved]

@[simp] theorem norm_zero_mk (y : ℝ) : F.norm (0, y) = |y| := IsCurved.hasCurvature.norm_zero_mk y

theorem exists_mul_norm_le : ∃ c > 0, ∀ p, c * ‖p‖ ≤ F.norm p := by
  obtain ⟨q, hq, least⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn (by simp)
    F.norm.convexOn.locallyLipschitz.continuous.continuousOn
  refine ⟨F.norm q, IsCurved.pos q (ne_zero_of_mem_unit_sphere ⟨q, hq⟩), fun p => ?_⟩
  obtain rfl | ne := eq_or_ne p 0
  · simp
  · simpa [map_smul_eq_mul, le_inv_mul_iff₀', ne] using
      least (a := ‖p‖⁻¹ • p) (by simp [norm_smul, ne])

end GeodesicFunctional

end Tensor
