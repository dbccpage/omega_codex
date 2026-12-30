import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.Sums
import Gln.ForMathlib.Probability.SitePartition

open Tensor Filter Topology Finset Discrete TopologicalSpace

noncomputable section

namespace Gaussian

variable {d d' : ℝ} {a b p : Plane}

variable (d a) in
def edge : NonemptyCompacts Plane :=
  .map (fun r : unitInterval => (1 - max d 0 * r) • a) (by fun_prop) ⊤

theorem mem_edge : p ∈ edge d a ↔ ∃ r ∈ Set.Icc 0 (max d 0), (1 - r) • a = p := by
  have scaled : Set.Icc 0 (max d 0) = (max d 0 * ·) '' Set.Icc 0 1 := by
    simp [Set.image_mul_left_Icc]
  simp [scaled, edge, ← SetLike.mem_coe]

@[simp] theorem start_mem_edge : a ∈ edge d a := ⟨0, by simp⟩

@[simp] theorem edge_zero : edge 0 a = {a} := SetLike.ext (by simp [mem_edge, eq_comm])

@[fun_prop] theorem continuous_edge : Continuous fun x : ℝ × Plane => edge x.1 x.2 :=
  continuous_const.nonemptyCompacts_map' (by fun_prop)

@[gcongr] theorem edge_mono (le : d ≤ d') : edge d a ≤ edge d' a := fun _ mem =>
  have ⟨r, _, eq⟩ := mem_edge.1 mem
  mem_edge.2 ⟨r, by grind, eq⟩

theorem exists_smul_add_smul_eq {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (hp : p ∈ edge (θ * d + θ' * d') a) :
    ∃ q ∈ edge d a, ∃ q' ∈ edge d' a, θ • q + θ' • q' = p := by
  obtain ⟨r, -, rfl⟩ : p ∈ edge (θ * max d 0 + θ' * max d' 0) a :=
    edge_mono (by grw [← le_max_left, ← le_max_left]) hp
  refine ⟨_, ⟨r, trivial, rfl⟩, _, ⟨r, trivial, rfl⟩, ?_⟩
  simp (disch := positivity) only [max_eq_left]
  linear_combination (norm := module) add_eq • a

theorem edge_sup_edge_subset (hd : d ≤ 1) :
    ↑(edge d b ⊔ edge d a) ⊆ convexHull ℝ ({0, a, b} : Set Plane) := by
  rintro _ (mem | mem) <;> obtain ⟨r, hr, rfl⟩ := mem_edge.1 mem <;>
    exact (convex_convexHull ..).smul_mem_of_zero_mem (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) (by grind)

end Gaussian

namespace Tensor.GeodesicFunctional

open Gaussian

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] (F : GeodesicFunctional K)
  {s t : ℝ} {a b : Plane}

variable (a b) in
def gromovProduct : ℝ := (F.norm a + F.norm b - F.norm (b - a)) / 2

theorem norm_mk_eq_mul {x y : ℝ} (hy : 0 < y) : F.norm (x, y) = y * F.norm (x / y, 1) := by
  simpa [abs_of_pos hy, mul_div_cancel₀, hy.ne'] using F.norm.apply_mul_mk_mul y (x / y) 1

variable [F.IsHomogeneous]

theorem ghzRateOn_triangle (a b c : Plane) :
    F.ghzRateOn {c, a, b} = F.ghzRateOn {a, b} + F.gromovProduct (a - c) (b - c) := by
  rw [gromovProduct, sub_sub_sub_cancel_right, F.ghzRateOn_pair]
  linarith [F.two_mul_ghzRateOn_triangle c a b, map_sub_rev F.norm b c]

theorem ghzRateOn_edge_sup_edge (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge t b ⊔ edge s a) =
      F.ghzRateOn {0, a, b} - F.gromovProduct ((1 - s) • a) ((1 - t) • b) := by
  set Q := edge t b ⊔ edge s a
  let D : NonemptyCompacts Plane := {(1 - s) • a, (1 - t) • b}
  have lower : D + (0 ⊔ {a, b}) ≤ Q + (0 ⊔ D) := by
    have tip {s a} (hs : 0 ≤ s) : (1 - s) • a ∈ edge s a := ⟨1, by simp [hs]⟩
    simp only [NonemptyCompacts.add_sup, add_zero, add_comm Q D]
    gcongr <;> simp [Q, D, insert, tip, hs.1, ht.1]
  have shift {s a} (hs : s ∈ Set.Icc 0 1) : edge s a ≤ edge 1 a + {(1 - s) • a} := fun _ mem => by
    obtain ⟨r, hr, rfl⟩ := mem_edge.1 mem
    exact ⟨(s - r) • a, mem_edge.2 ⟨1 - (s - r), by grind, by simp⟩, _, rfl, by module⟩
  let T := edge 1 b ⊔ edge 1 a
  have zero : Q ≤ T + D :=
    sup_le ((shift ht).trans (add_le_add le_sup_left le_sup_right))
      ((shift hs).trans (add_le_add le_sup_right le_sup_left))
  have upper : Q + (0 ⊔ D) ≤ T + D := by
    rw [NonemptyCompacts.add_sup, add_zero]
    exact sup_le zero (add_le_add_left (sup_le_sup (edge_mono ht.2) (edge_mono hs.2)) D)
  have parts : F.ghzRateOn Q + F.ghzRateOn (0 ⊔ D) = F.ghzRateOn D + F.ghzRateOn {0, a, b} := by
    apply le_antisymm
    · grw [← F.ghzRateOn_add, upper, F.ghzRateOn_add, add_comm,
        F.ghzRateOn_le_of_subset_convexHull (T := {0, a, b}) (edge_sup_edge_subset le_rfl)]
    · simpa only [F.ghzRateOn_add] using! F.ghzRateOn_mono lower
  have corner : F.ghzRateOn (0 ⊔ D) = F.ghzRateOn D + _ := F.ghzRateOn_triangle _ _ 0
  simp only [sub_zero] at corner
  linarith

theorem ghzRateOn_edge_sup_edge_self (hs : s ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge s b ⊔ edge s a) = F.ghzRateOn {0, a, b} - (1 - s) * F.gromovProduct a b := by
  simp only [F.ghzRateOn_edge_sup_edge hs hs, gromovProduct, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  ring

end Tensor.GeodesicFunctional

namespace Gaussian

open Real GeodesicFunctional

structure Stage where
  sites : Finset Site
  count : ℕ
  ε : ℝ
  rowStart : Plane
  columnStart : Plane

namespace Stage

variable (S : Stage)

abbrev side : Plane → NonemptyCompacts Plane := edge (2 * S.ε)

abbrev sides : NonemptyCompacts Plane := S.side S.rowStart ⊔ S.side S.columnStart

abbrev edgeUntil (t : ℝ) : Plane → NonemptyCompacts Plane := edge (S.ε + S.ε ^ 2 * t)

abbrev edgesUntil (s t : ℝ) : NonemptyCompacts Plane :=
  S.edgeUntil s S.rowStart ⊔ S.edgeUntil t S.columnStart

end Stage

abbrev width (ε : ℝ) (M : ℕ) : ℝ := 2 / ε ^ 2 / √M

abbrev thinStage (x : ℝ × Finset Site) (M : ℕ) : Stage :=
  ⟨x.2, M, x.1, (0, 2⁻¹), -(width x.1 M, 2⁻¹)⟩

instance instNeBotProdCurry_gaussianModel {α β} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
  (frequently_true_iff_neBot _).1 <| (frequently_curry_iff _).2 <|
    .of_forall fun _ => .of_forall fun _ => trivial

abbrev stageUltrafilter₂ : Filter Stage :=
  (Ultrafilter.of (((𝓝[>] 0 ×ˢ atTop).curry atTop).map ↿thinStage)).toFilter

theorem eventually_stageUltrafilter₂ {P : Stage → Prop}
    (h : ∀ᶠ x in 𝓝[>] 0 ×ˢ atTop, ∀ᶠ M in atTop, P (thinStage x M)) : ∀ᶠ S in stageUltrafilter₂, P S :=
  Ultrafilter.of_le _ (eventually_map.2 (eventually_curry_iff.2 h))

theorem tendsto_sites : Tendsto (fun S => (S.ε, S.sites)) stageUltrafilter₂ (𝓝[>] 0 ×ˢ atTop) :=
  fun _ large => eventually_stageUltrafilter₂ (mem_of_superset large fun _ mem => .of_forall fun _ => mem)

theorem tendsto_stageUltrafilter₂ {X : Type} [TopologicalSpace X] {f : Stage → X} {g : ℝ → X}
    (inner : ∀ᶠ ε in 𝓝[>] 0, ∀ I, Tendsto (f <| thinStage (ε, I) ·) atTop (𝓝 (g ε)))
    (outer : ContinuousAt g 0) : Tendsto f stageUltrafilter₂ (𝓝 (g 0)) :=
  tendsto_nhds.2 fun _ hU mem => eventually_stageUltrafilter₂ <|
    ((inner.and (outer.continuousWithinAt (hU.mem_nhds mem))).prod_inl _).mono
      fun _ ⟨inner, mem⟩ => inner _ (hU.mem_nhds mem)

theorem eventually_mem_Ioo (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ε + ε ^ 2 * t ∈ Set.Ioo 0 (2 * ε) ∧ 2 * ε < 1 := by
  have small (s : ℝ) : ∀ᶠ ε in 𝓝[>] 0, s * ε < 1 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [self_mem_nhdsWithin, small t, small (-t), small 2]
    with ε (pos : 0 < ε) late early short using ⟨⟨by nlinarith, by nlinarith⟩, short⟩

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] (F : GeodesicFunctional K)

def Stage.netRate (S : Stage) (s t : ℝ) : ℝ :=
  let V (s t) := F.ghzRateOn (S.edgesUntil s t)
  S.count * (V s t - (V s s + V t t) / 2)

theorem tendsto_width (ε : ℝ) : Tendsto (width ε) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

theorem tendsto_sides : Tendsto (fun S => (S.side S.rowStart, S.side S.columnStart)) stageUltrafilter₂
    (𝓝 ({(0, 2⁻¹)}, {-(0, 2⁻¹)})) := by
  let f (ε φ : ℝ) := (edge (2 * ε) (0, 2⁻¹), edge (2 * ε) (-(φ, 2⁻¹)))
  have thin (ε) : Tendsto (f ε ∘ width ε) atTop (𝓝 (f ε 0)) :=
    (Continuous.tendsto (by fun_prop) 0).comp (tendsto_width ε)
  rw [show (_, _) = f 0 0 by simp [f]]
  exact tendsto_stageUltrafilter₂ (g := (f · 0)) (.of_forall fun ε _ => thin ε) (by fun_prop)

variable [F.IsCurved]

theorem tendsto_mul_gromovProduct (ε : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun M : ℕ => M * F.gromovProduct (s • -(width ε M, 2⁻¹)) (t • (0, 2⁻¹)))
      atTop (𝓝 ((s + t - (s - t) ^ 2 / (s + t)) / ε ^ 4)) := by
  have excess {h} (hh : 0 < h) : Tendsto (fun M : ℕ => M * (F.norm (s * width ε M, h) - h))
      atTop (𝓝 (4 * s ^ 2 / h / ε ^ 4)) := by
    let slope (M) := s * width ε M / h
    have small : Tendsto slope atTop (𝓝 0) := by
      simpa using ((tendsto_width ε).const_mul s).div_const h
    have square :
        Tendsto (fun M : ℕ => M * slope M ^ 2) atTop (𝓝 ((2 * s / h / ε ^ 2) ^ 2)) := by
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun M _ => ?_)
      simp only [slope, mul_pow, div_pow, sq_sqrt M.cast_nonneg]
      field
    have error : Tendsto (fun M : ℕ => M * (F.norm (slope M, 1) - 1 - 1 * slope M ^ 2)) atTop
        (𝓝 0) :=
      ((Asymptotics.isBigO_refl ..).mul_isLittleO
        (IsCurved.hasCurvature.comp_tendsto small)).tendsto_zero_of_tendsto
        square
    convert (error.add square).const_mul h using 2
    · rw [F.norm_mk_eq_mul hh]
      ring
    · field
  convert ((excess (half_pos hs)).sub (excess (half_pos (add_pos ht hs)))).div_const 2 using 2
  · simp [gromovProduct, abs_of_pos ht, div_eq_mul_inv _ (2 : ℝ), add_mul, -Prod.neg_mk]
    ring
  · field

variable [F.IsHomogeneous]

theorem tendsto_ghzRateOn_sides : Tendsto (F.ghzRateOn ·.sides) stageUltrafilter₂ (𝓝 1) :=
  (F.continuous_ghzRateOn.tendsto' _ _ ((F.ghzRateOn_pair ..).trans (by norm_num))).comp
    (tendsto_sides.fst_nhds.sup_nhds tendsto_sides.snd_nhds)

theorem tendsto_netRate (s t : ℝ) :
    Tendsto (·.netRate F s t) stageUltrafilter₂ (𝓝 ((s - t) ^ 2 / 2)) := by
  let tip (ε t : ℝ) := 1 - (ε + ε ^ 2 * t)
  let g (ε) := (s - t) ^ 2 / (tip ε t + tip ε s)
  suffices inner : ∀ᶠ ε in 𝓝[>] 0, ∀ I,
      Tendsto (fun M => (thinStage (ε, I) M).netRate F s t) atTop (𝓝 (g ε)) by
    rw [show (s - t) ^ 2 / 2 = g 0 by norm_num [g, tip]]
    exact tendsto_stageUltrafilter₂ inner (by fun_prop (disch := simp [tip]))
  filter_upwards [eventually_mem_Ioo s, eventually_mem_Ioo t] with ε row column I
  let x := tip ε s
  let y := tip ε t
  have ⟨hε, hx, hy⟩ : 0 < ε ∧ 0 < x ∧ 0 < y := by grind
  let corner (x y : ℝ) (M : ℕ) := M * F.gromovProduct (x • -(width ε M, 2⁻¹)) (y • (0, 2⁻¹))
  let limit (x y : ℝ) := (x + y - (x - y) ^ 2 / (x + y)) / ε ^ 4
  have converges {x y} (hx : 0 < x) (hy : 0 < y) : Tendsto (corner x y) atTop (𝓝 (limit x y)) :=
    tendsto_mul_gromovProduct F ε hx hy
  have rate (M) :
      (thinStage (ε, I) M).netRate F s t = (corner x x M + corner y y M) / 2 - corner y x M := by
    simp (disch := grind) only [Stage.netRate, F.ghzRateOn_edge_sup_edge]
    ring
  have square : g ε = (limit x x + limit y y) / 2 - limit y x :=
    calc (s - t) ^ 2 / (y + x) = (y - x) ^ 2 / (y + x) / ε ^ 4 := by
          rw [show y - x = ε ^ 2 * (s - t) by ring]
          field
      _ = _ := by ring
  simpa only [rate, square] using
    (((converges hx hx).add (converges hy hy)).div_const 2).sub (converges hy hx)

end Gaussian
