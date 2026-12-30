import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.TestsWithoutThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.FiniteTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Filtration)
open Fibres (polars polars_mem)
open Lift (partAlongDirection sits_ripe_of_off_of_lies lies_ripe_of_lies abs_test_ripe_le_size)

variable {P A R : Type} [Divisors P] {d : ℕ} [NeZero d] [Ring A] {F : Filtration (convex P) d A} [Ring R] [Algebra ℚ R] [BigLength R] {H : (convex P).Convex}
  {E : (F.axes H).Mod R} {b : Band P} {C U ω : P → ℝ} {c ε : ℝ}

theorem lies_iff_nil (m : C ⊔ 0 ∈ Deg H) : Lies C E ↔ Nil ((F.cox H).form ⟨_, m⟩) E.obj := by
  rw [Lies, ← Tests.Sheaves.liesOn_sup_zero]; exact (F.cox H).liesOn_ord (g := ⟨_, m⟩) (le_sup_right (a := C))

theorem Lies.avoids {g : Deg H} (l : Lies C E) (m : C ⊔ 0 ∈ Deg H) (pos : 0 ≤ g.1) (apart : ∀ p, 0 < C p → g.1 p = 0) : Tests.Mods.Avoids ((F.cox H).form g) E.obj :=
  Tests.Mods.avoids_of_nil ((F.cox H).noZero (funext fun p => show min (g.1 p) (max (C p) 0) = 0 by have := apart p; have : 0 ≤ g.1 p := pos p; grind)) ((lies_iff_nil m).1 l)

theorem Lies.off (l : Lies C E) (m : C ⊔ 0 ∈ Deg H) (k : U ∈ Deg H) (pos : 0 ≤ U) (apart : ∀ p, 0 < C p → U p = 0) : Off U E := by
  rw [Off, show (F.cox H).deg U = ⟨U, k⟩ from (F.cox H).deg_ord ⟨U, k⟩]; exact l.avoids m pos apart

theorem Lies.both (x : Lies C E) (y : Lies U E) (m : C ⊔ 0 ∈ Deg H) (k : U ⊔ 0 ∈ Deg H) (i : C ⊓ U ⊔ 0 ∈ Deg H) : Lies (C ⊓ U) E := by
  rw [Lies, ← Tests.Sheaves.liesOn_sup_zero] at x y ⊢; rw [sup_inf_right] at i ⊢
  exact x.inf y ⟨(F.cox H).mem_div.2 ⟨⟨_, m⟩, rfl⟩, le_sup_right⟩ ⟨(F.cox H).mem_div.2 ⟨⟨_, k⟩, rfl⟩, le_sup_right⟩ ((F.cox H).mem_div.2 ⟨⟨_, i⟩, rfl⟩)

theorem eventually_part_mem (concavity : IsConvex (-C)) : ∀ᶠ H in polars P, C ⊔ 0 ∈ Deg H := polars_mem (Tests.Space.sup_div (Exact.div_of_concave concavity) (zero_mem _))

theorem isExt_image_at_point {X Y Z : (F.axes H).Mod R} (e : IsExt X Y Z) : IsExt (partAlongDirection X) (partAlongDirection Y) (partAlongDirection Z) := e.map _

variable (b) in
inductive Point
  | finite (C : P → ℝ) (concave : IsConvex (-C)) (on : ∀ p, 0 < C p → b.z p = 0 ∧ C p ≤ b.V p)
  | ball (C : P → ℝ) (β : ℂ) {w l} (good : b.Good β w l) (holds : b.Holds (b.sector β w l) C)

namespace Point
variable (k : List (LinePolynomialData d b))

def core : Point b → P → ℝ | finite C .. | ball C .. => C

theorem concave : ∀ x : Point b, IsConvex (-x.core) | finite _ c _ => c | ball _ _ _ h => h.1

def inner : Point b → P → ℝ | finite .. => strict k 1 | ball C .. => Scales.inner k C

def test (H : (convex P).Convex) : Point b → Test H | finite .. => global k H | ball _ β .. => single k H β

def IsLocal (t : (F.axes H).Mod R → ℝ) : Point b → Prop
  | finite .. => IsGlued k b.z b.V (strict k 1) (global k H) t
  | ball C β .. => IsGlued k 0 C (Scales.inner k C) (single k H β) t

def Narrows (ω : P → ℝ) (w : ℝ) : Point b → Prop | finite .. => True | ball C β .. => ∀ p, 0 < C p → 0 < ω p → ‖b.graph p - β‖ ≤ w

variable (x : Point b)

def value (E : (F.axes H).Mod R) : ℝ := Classical.epsilon (x.IsLocal (F := F) (H := H) (R := R) k) (partAlongDirection E)

def _root_.FormsAsCovers.Summit.Far.Scales.localNorm : ℝ := 4 ^ Cox.const d 0 * (2 * (b.B + 1)) ^ k.length * cost d 1

theorem _root_.FormsAsCovers.Summit.Far.Scales.localNorm_pos : 0 < localNorm k := by have := b.one_le; have := cost_twist_constant_pos d 1; unfold localNorm; positivity

structure _root_.FormsAsCovers.Summit.Far.Scales.IsBroad (F : Filtration (convex P) d A) (K : ℝ) (h : Deg H) : Prop where
  ample : IsAmple (F.rich H) h
  above : IsConvex (h.1 - b.U)
  one_le : 1 ≤ K
  long : ∀ x ∈ k, IsConvex (h.1 - K • (x.υ ⊔ 0))

variable (F H R) in
structure Works : Prop where
  glued : x.IsLocal k (Classical.epsilon (x.IsLocal (F := F) (H := H) (R := R) k))
  add ⦃X Y Z : (F.axes H).Mod R⦄ : IsExt X Y Z → Lies x.core X → Lies x.core Y → Lies x.core Z → x.value k Y = x.value k X + x.value k Z
  inner ⦃E : (F.axes H).Mod R⦄ : Lies x.core E → Lies (x.inner k) E → x.value k E = x.test k H (partAlongDirection E).obj.chi
  le ⦃h K⦄ ⦃E : (F.axes H).Mod R⦄ : IsBroad k F K h → Lies x.core E → K ^ k.length * |x.value k E| ≤ localNorm k * size h E

theorem eventually_works (plain : ∀ x ∈ k, x.IsFat 1 x.θ) (low : IsConvex (b.U - b.Z)) (fibre : IsConvex (b.U - b.z)) : ∀ᶠ H in polars P,
    ∀ ⦃A : Type⦄ [Ring A] (F : Filtration (convex P) d A) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], x.Works R F H k := by
  have B1 := b.one_le; have c0 := cost_twist_constant_pos d 1
  obtain ⟨C, concavity, on⟩ | ⟨C, β, good, holds⟩ := x
  · filter_upwards [exists_finiteTest plain, eventually_finiteTest plain fibre, eventually_part_mem concavity,
      polars_mem (Tests.Space.mem_div (Y := convex P) b.convex_z)] with H some norm mC mz A _ F R _ _ _
    have glued := Classical.epsilon_spec (some F R)
    have sits {E : (F.axes H).Mod R} (l : Lies C E) : Off b.z E ∧ Lies b.V E := ⟨l.off mC mz (b.eq ▸ le_sup_right) (on · · |>.1), l.mono (on · · |>.2)⟩
    have ripe {E : (F.axes H).Mod R} (l : Lies C E) := sits_ripe_of_off_of_lies (sits l).1 (sits l).2
    refine ⟨glued, fun _ _ _ e x y z => glued.add (isExt_image_at_point e) (ripe x) (ripe y) (ripe z), fun E l i => glued.inner (ripe l) (lies_ripe_of_lies i), fun h K E broad l => ?_⟩
    have K1 := broad.one_le; have := size_nonneg h E
    have n1 : (1 : ℝ) ≤ ⌊K⌋₊ := Nat.one_le_cast.2 (Nat.floor_pos.2 K1)
    refine (mul_le_mul_of_nonneg_left (abs_test_ripe_le_size broad.ample (by positivity) (norm broad.ample broad.above glued ⟨_, Nat.floor_pos.2 K1⟩ fun x m =>
      ((broad.long x m).add (.const_mul (Divisors.sup_mem (Divisors.unit_mem x.unit) IsConvex.zero) (sub_nonneg.2 (Nat.floor_le (zero_le_one.trans K1))))).congr fun _ => by
        simp; ring) (sits l).1 (sits l).2) (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_left_comm, ← mul_pow, localNorm]; gcongr _ * ?_ ^ _ * _ * _
    rw [PNat.mk_coe, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [Nat.lt_floor_add_one K]
  filter_upwards [exists_glued k good holds low, eventually_glued k good holds] with H some norm A _ F R _ _ _
  have glued := Classical.epsilon_spec (some F R)
  refine ⟨glued, fun _ _ _ e x y z => glued.add (isExt_image_at_point e) (sits_ripe_of_off_of_lies off_zero x) (sits_ripe_of_off_of_lies off_zero y) (sits_ripe_of_off_of_lies off_zero z),
    fun E l i => glued.inner (sits_ripe_of_off_of_lies off_zero l) (lies_ripe_of_lies i), fun h K E broad l => ?_⟩
  have K1 := broad.one_le; have := size_nonneg h E
  refine (mul_le_mul_of_nonneg_left (abs_test_ripe_le_size broad.ample (by positivity) (norm broad.ample broad.above glued K K1 broad.long) off_zero l) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_left_comm, ← mul_pow, mul_div_cancel₀ _ (by positivity), localNorm]; gcongr; linarith

variable {k} {f : LinePolynomialData d b → ℕ → Tests.Poly P} (fat : ∀ x ∈ k, x.IsFat c (f x))
include fat

theorem eventually_close (plain : ∀ x ∈ k, x.IsFat 1 x.θ) (low : IsConvex (b.U - b.Z)) (fibre : IsConvex (b.U - b.z)) (c0 : 0 < c)
    (off : ∀ x ∈ k, ∀ ε > 0, Faint d b (f x - x.θ) ε (b.V - x.υ ⊔ 0))
    (pos : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ ⦃ω w⦄, b.Under l c ω (lines k) → (∀ p, 0 < ω p → ω p ≤ strict k c p) → x.Narrows ω w → 0 ≤ w → 2 * b.B * w ≤ 1 →
      ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h⦄ ⦃E : (F.axes H).Mod R⦄,
        IsAmple (F.rich H) h → IsConvex (h.1 - b.U) → Lies x.core E → Lies ω E →
          |x.value k E - product d H k f (partAlongDirection E).obj.chi| ≤ (4 ^ Cox.const d 0 * ((k.length + b.B) * (2 * b.B) ^ k.length * w + ε)) * cost d 1 * size h E := by
  have B1 := b.one_le; have := cost_twist_constant_pos d 1
  have works := x.eventually_works k plain low fibre
  obtain ⟨C, concavity, on⟩ | ⟨C, β, good, holds⟩ := x
  · refine .of_forall fun l ω w _ le _ _ _ => ?_
    filter_upwards [works, eventually_finite_test_eq_product plain fibre fat c0 off, eventually_part_mem concavity,
      polars_mem (Tests.Space.mem_div (Y := convex P) b.convex_z)] with H works same mC mz A _ F R _ _ _ h E _ _ x y
    have := size_nonneg h E
    rw [value, same (works F R).glued _ (sits_ripe_of_off_of_lies (x.off mC mz (b.eq ▸ le_sup_right) (on · · |>.1)) (y.mono le)), sub_self, abs_zero]; positivity
  have fade : Tendsto (fun l : ℕ => Real.exp (-l / 4)) atTop (𝓝 0) := by
    simpa only [neg_div] using! Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const (four_pos (α := ℝ)))
  filter_upwards [eventually_near_glued_test fat low (half_pos pos), eventually_ge_atTop 4, (fade.const_mul (2 * b.B)).eventually_le_const (u := 1) (by simp),
    (fade.const_mul ((k.length + b.B) * (2 * b.B) ^ k.length)).eventually_le_const (u := ε / 2) (by simpa)] with l near deep small tiny ω w under _ narrow w0 thin
  have concavity : IsConvex (-(C ⊓ ω)) := neg_inf C ω ▸ Divisors.sup_mem holds.1 under.1
  have both {p} (q : 0 < (C ⊓ ω) p) : 0 < C p ∧ 0 < ω p := lt_min_iff.1 q
  filter_upwards [works, near (β := β) (w := w) (C := C ⊓ ω) ⟨good.mem, w0, deep, by linarith⟩ ⟨concavity, fun p q => ⟨min_le_of_left_le (holds.on (both q).1).1,
    narrow p (both q).1 (both q).2, sub_pos.1 ((both q).2.trans_le (under.on (both q).2).1)⟩⟩ ⟨concavity, fun p q => (under.on (both q).2).imp_left min_le_of_right_le⟩,
    eventually_part_mem holds.1, eventually_part_mem under.1, eventually_part_mem concavity] with H works near m₁ m₂ m₃ A _ F R _ _ _ h E ample above x y
  have := size_nonneg h E
  refine (abs_test_ripe_le_size (t := fun E => _ - product d H k f E.obj.chi) ample (by unfold Band.error; positivity) (near ample above
    (IsGlued.mono (works F R).glued (fun _ _ => min_le_left ..) fun _ _ => min_le_min_right _ (min_le_left ..))) off_zero (x.both y m₁ m₂ m₃)).trans ?_
  gcongr _ * ?_ * _ * _; rw [Band.error]; linarith

end Point
end FormsAsCovers.Summit.Far.Scales
