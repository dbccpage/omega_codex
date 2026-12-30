import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Basic
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.RandomPoint

open Filter Topology Set

theorem exists_nearly_geodesic_arcs {c : unitInterval → unitInterval → ℝ} {L : ℝ}
    (bound : ∀ u v, c u v ≤ L * dist u v) (apart : 0 < c 0 1) :
    ∃ σ > 0, (∀ u v, c u v ≤ σ * dist u v) ∧ ∀ R > 0, ∃ X : ℝ →
      unitInterval, ∃ t ∈ Ioc 0 (σ / (2 * R)),
      (∀ x x', σ * dist (X x) (X x') ≤ t * |x' - x|) ∧ t * (2 * R - R⁻¹) < c (X (-R)) (X R) := by
  let speeds := ⋂ (u) (v), {σ | c u v ≤ σ * dist u v}
  have closed : IsClosed speeds :=
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have pos (σ) (hσ : σ ∈ speeds) : 0 < σ :=
    pos_of_mul_pos_left (apart.trans_le (mem_iInter₂.1 hσ 0 1)) dist_nonneg
  obtain ⟨σ, mem, least⟩ : ∃ σ, IsLeast speeds σ :=
    ⟨_, closed.isLeast_csInf ⟨L, mem_iInter₂.2 bound⟩ ⟨0, fun σ hσ => (pos σ hσ).le⟩⟩
  have hσ := pos σ mem
  have slow : ∀ u v, c u v ≤ σ * dist u v := mem_iInter₂.1 mem
  refine ⟨σ, hσ, slow, fun R hR => ?_⟩
  obtain ⟨u, v, fast⟩ : ∃ u v, (σ - σ / (2 * R ^ 2)) * dist u v < c u v := by
    by_contra! slower
    exact (least (mem_iInter₂.2 slower)).not_gt (sub_lt_self σ (by positivity))
  have ne : 0 < dist u v :=
    pos_of_mul_pos_right (a := σ / (2 * R ^ 2)) (by linarith [slow u v]) (by positivity)
  let X (x : ℝ) := projIcc 0 1 zero_le_one (u + (x + R) / (2 * R) * (v - u))
  refine ⟨X, σ / (2 * R) * dist u v, ⟨by positivity, ?small⟩, fun x x' => ?slow, ?long⟩
  case small => exact mul_le_of_le_one_right (by positivity) (Real.dist_le_of_mem_Icc_01 u.2 v.2)
  case slow =>
    calc _ ≤ σ * |u + (x + R) / (2 * R) * (v - u) - (u + (x' + R) / (2 * R) * (v - u))| := by
          gcongr
          exact abs_projIcc_sub_projIcc _
      _ = σ * |(u - v) * (x' - x) / (2 * R)| := by ring_nf
      _ = _ := by simp [abs_div, abs_of_pos hR, Subtype.dist_eq, Real.dist_eq, field]
  case long =>
    calc _ = (σ - σ / (2 * R ^ 2)) * dist u v := by field
      _ < _ := by simpa [X, ← two_mul, hR.ne'] using fast

namespace Tensor

open RandomPoint

variable {O P : Type} [NormedDomain O]

namespace Functional

variable {f : Functional O Plane} {v : Plane}

variable (f v) in
def HasUnitSpeedAlong : Prop := ∀ p (s : ℝ), f.dist p (p + s • v) = |s|

theorem HasUnitSpeedAlong.isBetween (h : f.HasUnitSpeedAlong v) (p) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 1) :
    f.IsBetween r (p + a • v) (p + ((1 - r) * a + r * b) • v) (p + b • v) := by
  have line (a b : ℝ) : f.dist (p + a • v) (p + b • v) = |b - a| := by
    simpa [add_assoc, ← add_smul] using h (p + a • v) (b - a)
  have first : (1 - r) * a + r * b - a = r * (b - a) := by ring
  have last : b - ((1 - r) * a + r * b) = (1 - r) * (b - a) := by ring
  simp [isBetween_iff, line, first, last, abs_of_nonneg, hr.1, hr.2]

theorem HasUnitSpeedAlong.dist_add_eq (h : f.HasUnitSpeedAlong v) {w} {b : ℝ}
    (bounded : ∀ p, f.dist p (p + w) ≤ b) (p) (s : ℝ) :
    f.dist (p + s • v) (p + s • v + w) = f.dist p (p + w) := by
  have convex : ConvexOn ℝ .univ fun s : ℝ => f.dist (p + s • v) (p + s • v + w) := by
    refine ⟨convex_univ, fun a _ b _ r' r hr' hr sum => ?_⟩
    obtain rfl : r' = 1 - r := eq_sub_of_add_eq sum
    have mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hr'⟩
    simpa only [add_right_comm p w] using!
      f.dist_le_of_isBetween mem (h.isBetween p a b mem) (h.isBetween (p + w) a b mem)
  simpa using convex.apply_add_eq_of_le_on_line (v := s) (M := b) (c := 0) (by simp [bounded]) 0

theorem HasUnitSpeedAlong.isBetween_of_axes (across : f.HasUnitSpeedAlong (1, 0))
    (up : f.HasUnitSpeedAlong (0, 1)) (p q : Plane) (r : ℝ) (hr : r ∈ Icc 0 1) :
    f.IsBetween r p ((1 - r) • p + r • q) q := by
  have split (p w : Plane) : p + w = p + w.1 • (1, 0) + w.2 • (0, 1) := by simp [Prod.add_def]
  have bounded (w p) : f.dist p (p + w) ≤ |w.1| + |w.2| := by
    grw [split, f.dist_triangle _ (p + w.1 • (1, 0)), across p, up _]
  have shift (p x w) : f.dist (p + x) (p + x + w) = f.dist p (p + w) := by
    rw [split p, up.dist_add_eq (bounded w), across.dist_add_eq (bounded w)]
  have shrink (x) {r : ℝ} (hr : r ∈ Icc 0 1) : f.dist x (x + r • (q - p)) ≤ r * f.dist p q :=
    let o := (q.1, p.2)
    calc f.dist x (x + r • (q - p))
      _ = f.dist (o + r • (p - o)) (o + r • (q - o)) := by
          convert shift (o + r • (p - o)) (x - (o + r • (p - o))) (r • (q - p)) using 2 <;> module
      _ ≤ r * f.dist p q := by
          simpa [o, Prod.sub_def] using f.dist_le_of_isBetween hr
            (across.isBetween o 0 (p.1 - q.1) hr) (up.isBetween o 0 (q.2 - p.2) hr)
  refine .of_le ?_ ?_
  · convert shrink p hr using 2
    module
  · convert shrink _ (Icc.mem_iff_one_sub_mem.1 hr) using 2
    module

theorem exists_norm_pos_of_axis {C : ℝ}
    (bounds : ∀ p q, f.dist p q ∈ Icc |q.2 - p.2| (C * |q.1 - p.1| + |q.2 - p.2|))
    (base : ∀ x s, f.dist (x, 0) (x + s, 0) = |s|) :
    ∃ F : GeodesicFunctional O, ∀ p ≠ 0, 0 < F.norm p := by
  have up : f.HasUnitSpeedAlong (0, 1) := fun (x, y) s => by simpa using bounds (x, y) (x, y + s)
  have bounded (w p) : f.dist p (p + w) ≤ C * |w.1| + |w.2| := by simpa using (bounds p (p + w)).2
  have across : f.HasUnitSpeedAlong (1, 0) := fun (x, y) s => by
    simpa [base] using up.dist_add_eq (bounded (s, 0)) (x, 0) y
  refine ⟨⟨f, across.isBetween_of_axes up⟩, fun (x, y) ne => show 0 < f.dist 0 (x, y) from ?_⟩
  obtain rfl | slanted := eq_or_ne y 0
  · calc 0 < |x| := by simpa using ne
      _ = f.dist (0, 0) (x, 0) := by rw [← base 0 x, zero_add]
  · calc 0 < |y| := abs_pos.2 slanted
      _ ≤ f.dist 0 (x, y) := by simpa using (bounds 0 (x, y)).1

variable {G : Functional O P}

theorem exists_limit_of_rescaling {ι} {l : Filter ι} [l.NeBot] {A : ι → Plane → P} {t : ι → ℝ}
    (ht : ∀ i, 0 < t i)
    (bounded : ∀ p, ∃ c, ∀ᶠ i in l, G.dist (A i 0) (A i p) ≤ t i * c) : ∃ f : Functional O Plane,
    ∀ {p q b c},
      (∀ᶠ i in l, G.dist (A i p) (A i q) ∈ Icc (t i * b) (t i * c)) → f.dist p q ∈ Icc b c := by
  let Z (i) := (G.comap (A i)).scale (inv_pos.2 (ht i))
  obtain ⟨f, limit⟩ :=
    exists_mapClusterPt_of_dist_le (G := Z) 0 (by simpa [Z, inv_mul_le_iff₀, ht] using bounded)
  refine ⟨f, fun mem => (isClosed_Icc.preimage (continuous_dist ..)).mem_of_mapClusterPt limit ?_⟩
  simpa [Z, inv_mul_le_iff₀, le_inv_mul_iff₀, ht] using mem

theorem exists_norm_pos_of_strip {τ : unitInterval → ℝ → P} {ρ L : ℝ} {J} (hJ : J ∈ 𝓝 ρ)
    (hL : 0 ≤ L)
    (bounds : ∀ u v, ∀ y ∈ J, ∀ z ∈ J, G.dist (τ u y) (τ v z) ∈ Icc |z - y|
      (L * Dist.dist u v + |z - y|))
    (apart : 0 < G.dist (τ 0 ρ) (τ 1 ρ)) : ∃ F : GeodesicFunctional O, ∀ p ≠ 0, 0 < F.norm p := by
  let c (u v) := G.dist (τ u ρ) (τ v ρ)
  have middle (u v) : c u v ≤ L * Dist.dist u v := by
    simpa using (bounds u v ρ (mem_of_mem_nhds hJ) ρ (mem_of_mem_nhds hJ)).2
  obtain ⟨σ, hσ, slow, spread⟩ := exists_nearly_geodesic_arcs middle apart
  choose X t ht width long using fun R : Ioi (0 : ℝ) => spread R R.2
  have large : Tendsto ((↑) : Ioi (0 : ℝ) → ℝ) atTop atTop := (map_val_Ioi_atTop 0).le
  have small : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (ht · |>.1.le) (ht · |>.2) ((large.const_mul_atTop two_pos).const_div_atTop σ)
  have inside (y) : ∀ᶠ R in atTop, ρ + t R * y ∈ J :=
    ((small.mul_const y).const_add ρ).eventually_mem (by simpa)
  let A (R) (p : Plane) := τ (X R p.1) (ρ + t R * p.2)
  have near (p q : Plane) : ∀ᶠ R in atTop,
      G.dist (A R p) (A R q) ∈ Icc (t R * |q.2 - p.2|)
        (t R * (L / σ * |q.1 - p.1| + |q.2 - p.2|)) := by
    filter_upwards [inside p.2, inside q.2] with R hp hq
    have height : |ρ + t R * q.2 - (ρ + t R * p.2)| = t R * |q.2 - p.2| := by
      simp [← mul_sub, abs_of_pos (ht R).1]
    have across := calc L * Dist.dist (X R p.1) (X R q.1)
      _ = L / σ * (σ * Dist.dist (X R p.1) (X R q.1)) := by field_simp
      _ ≤ L / σ * (t R * |q.1 - p.1|) := by grw [width]
    obtain ⟨lower, upper⟩ : G.dist (A R p) (A R q) ∈ Icc (t R * |q.2 - p.2|)
        (L * Dist.dist (X R p.1) (X R q.1) + t R * |q.2 - p.2|) := height ▸ bounds _ _ _ hp _ hq
    exact ⟨lower, by linear_combination upper + across⟩
  have base (x s : ℝ) (hs : 0 ≤ s) {ε} (hε : 0 < ε) :
      ∀ᶠ R in atTop, c (X R x) (X R (x + s)) ∈ Icc (t R * (s - ε)) (t R * s) := by
    filter_upwards [large.eventually_ge_atTop (-x), large.eventually_ge_atTop (x + s),
      large.inv_tendsto_atTop.eventually_le_const hε] with R left right (loss : R.1⁻¹ ≤ ε)
    have short {x x'} (le : x ≤ x') : c (X R x) (X R x') ≤ t R * (x' - x) := by
      simpa only [abs_of_nonneg (sub_nonneg.2 le)] using (slow ..).trans (width R x x')
    have termComparisonBound := calc t R * (2 * R - ε)
      _ ≤ t R * (2 * R - R.1⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (ht R).1.le
      _ ≤ c (X R (-R)) (X R R) := (long R).le
      _ ≤ c (X R (-R)) (X R x) + c (X R x) (X R (x + s)) + c (X R (x + s)) (X R R) := by
        grw [← dist_triangle, ← dist_triangle]
      _ ≤ t R * (x + R) + c (X R x) (X R (x + s)) + t R * (R - (x + s)) := by
        grw [short (neg_le.1 left), short right, sub_neg_eq_add]
    exact ⟨by linear_combination termComparisonBound, by simpa using short (le_add_of_nonneg_right hs)⟩
  obtain ⟨f, limit⟩ :=
    exists_limit_of_rescaling (ht · |>.1) fun p => ⟨_, (near 0 p).mono fun _ => And.right⟩
  refine f.exists_norm_pos_of_axis (fun p q => limit (near p q)) fun x s => ?_
  wlog hs : 0 ≤ s generalizing x s
  · simpa [f.dist_comm] using this (x + s) (-s) (by linarith)
  have mem (ε) (hε : 0 < ε) : f.dist (x, 0) (x + s, 0) ∈ Icc (s - ε) s :=
    limit (by simpa [A] using base x s hs hε)
  rw [abs_of_nonneg hs]
  exact (mem 1 one_pos).2.antisymm (le_of_forall_sub_le fun ε hε => (mem ε hε).1)

theorem exists_norm_pos_of_rays {τ : ℝ → ℝ → P} {q : P} (side : G.IsGeodesic (τ · 1))
    (rays : ∀ u, G.IsGeodesic (τ u))
    (apex : ∀ u, τ u 0 = q) {h : ℝ → ℝ} (h_eq : ∀ u, G.dist q (τ u 1) = h u) {ρ : ℝ} (pos : 0 < ρ)
    (lt : ρ < (h 0 + h 1 - G.dist (τ 0 1) (τ 1 1)) / 2)
    (off : h 0 - ρ < G.dist (τ 0 1) (τ 1 (ρ / h 1))) :
    ∃ F : GeodesicFunctional O, ∀ p ≠ 0, 0 < F.norm p := by
  set ℓ := G.dist (τ 0 1) (τ 1 1)
  set m := (h 0 + h 1 - ℓ) / 2
  have radii (p p') : |G.dist q p' - G.dist q p| ≤ G.dist p p' := by
    grind [G.dist_triangle q p p', G.dist_triangle q p' p, G.dist_comm p p']
  have long (u : unitInterval) : m ≤ h u := by
    have left : |h u - h 0| ≤ u * ℓ := by
      simpa [h_eq, (side.isBetween u.2).left] using radii (τ 0 1) (τ u 1)
    have right : |h 1 - h u| ≤ (1 - u) * ℓ := by
      simpa [h_eq, (side.isBetween u.2).right] using radii (τ u 1) (τ 1 1)
    linear_combination (neg_le_of_abs_le left + le_of_abs_le right) / 2
  have hh (u : unitInterval) : 0 < h u := (pos.trans lt).trans_le (long u)
  let T (u : unitInterval) (y : ℝ) := τ u (y / h u)
  have share (u : unitInterval) {y} (hy : y ∈ Icc 0 m) : y / h u ∈ Icc 0 1 :=
    unitInterval.div_mem hy.1 (hh u).le (hy.2.trans (long u))
  have ray (u : unitInterval) {r y} (hr : r ∈ Icc 0 1) (hy : y ∈ Icc 0 m) :
      G.dist (τ u r) (T u y) = |y - r * h u| :=
    calc _ = |(y / h u - r) * h u| := by
          rw [(rays u).dist_eq hr (share u hy), apex, h_eq, abs_mul, abs_of_pos (hh u)]
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ (hh u).ne']
  have speed : 0 ≤ 2 * ℓ := mul_nonneg zero_le_two (G.dist_nonneg ..)
  refine G.exists_norm_pos_of_strip (τ := T) (Icc_mem_nhds pos lt) speed
    (fun u v y hy z hz => ⟨?lower, ?upper⟩) ?apart
  case lower =>
    have radius (u) {y} (hy : y ∈ Icc 0 m) : G.dist q (T u y) = y := by
      simpa [apex, abs_of_nonneg hy.1] using ray u (r := 0) (by simp) hy
    simpa [radius, hy, hz] using radii (T u y) (T v z)
  case upper =>
    let r := y / h u
    let d := G.dist (τ u 1) (τ v 1)
    have hr : r ∈ Icc 0 1 := share u hy
    have across : G.dist (τ u r) (τ v r) ≤ r * d := by
      simpa [apex] using G.dist_le_of_isBetween hr ((rays u).isBetween hr) ((rays v).isBetween hr)
    have along : G.dist (τ v r) (T v z) ≤ |z - y| + r * d :=
      calc _ = |z - y - r * (h v - h u)| := by simp [ray v hr hz, r, mul_sub, (hh u).ne']
        _ ≤ _ := by
          grw [abs_sub, abs_mul, abs_of_nonneg hr.1, ← h_eq v, ← h_eq u, radii]
          exact hr.1
    have width : d = Dist.dist u v * ℓ := _root_.dist_comm u v ▸ side.dist_eq u.2 v.2
    linarith [G.dist_triangle (τ u r) (τ v r) (T v z),
      mul_le_of_le_one_left (G.dist_nonneg (τ u 1) (τ v 1)) hr.2]
  case apart =>
    have first : ρ < h 0 := lt.trans_le (long 0)
    have rest : G.dist (τ 0 1) (T 0 ρ) = h 0 - ρ := by
      simpa [abs_of_neg, first] using ray 0 (r := 1) (by simp) ⟨pos.le, lt.le⟩
    linarith! [G.dist_triangle (τ 0 1) (T 0 ρ) (T 1 ρ)]

end Functional

open Functional in
theorem HasNonTreeFunctional.exists_norm_pos (h : HasNonTreeFunctional O) :
    ∃ F : GeodesicFunctional O, ∀ p ≠ 0, 0 < F.norm p := by
  obtain ⟨F, not_tree⟩ := h
  let product (a b) := (F.dist 3 a + F.dist 3 b - F.dist a b) / 2
  have smaller : product 0 2 < min (product 0 1) (product 2 1) := by grind [F.dist_comm]
  obtain ⟨ρ, lower, first, last⟩ : ∃ ρ, product 0 2 < ρ ∧ ρ < product 0 1 ∧ ρ < product 2 1 := by
    simpa using exists_between smaller
  have pos : 0 < ρ := by grind [F.dist_triangle 0 3 2, F.dist_comm 0 3]
  obtain ⟨E, hE, segment⟩ := F.exists_isGeodesic
  obtain ⟨G, rfl, rays⟩ := E.exists_isGeodesic
  have old (a b) : G.dist (of (of a)) (of (of b)) = F.dist a b := by simp [← hE]
  let τ (a : Fin 4) (u) := along (of 3) (along a 1 u)
  have side (a) : G.IsGeodesic (τ a · 1) := by simpa [IsGeodesic, τ] using segment a 1
  let z := along (of (3 : Fin 4)) (of 1) (ρ / F.dist 3 1)
  obtain ⟨a, lt, off⟩ : ∃ a, ρ < product a 1 ∧ F.dist 3 a - ρ < G.dist (of (of a)) z := by
    by_contra! on
    have termComparisonBound := calc F.dist 0 2
      _ ≤ G.dist (of (of 0)) z + G.dist (of (of 2)) z := by
        grw [← old, G.dist_triangle _ z, G.dist_comm z]
      _ ≤ F.dist 3 0 - ρ + (F.dist 3 2 - ρ) := add_le_add (on 0 first) (on 2 last)
    exact lower.not_ge (by linear_combination termComparisonBound / 2)
  exact exists_norm_pos_of_rays (side a) (fun _ => rays _ _) (fun _ => along_zero ..)
    (fun _ => rfl) pos
    (lt := by simpa [τ, old] using lt) (off := by simpa [τ, old] using off)

end Tensor
