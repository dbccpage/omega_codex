import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LevelClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ChangeOfRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SixParts

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global.Walls
open RamanujanBound Filter Topology Transport _root_.FormsAsCovers.Summit.Far.Line
open Scales (Band LinePolynomialData)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Bound.Flat (Values)
open Lift.Worlds (limitTest eventually_copy)

variable {P₀ P ι : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d i : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {f : Product ι X₀ X}
  {H₀ : (convex P₀).Convex} {H : (convex P).Convex} {L : Levels f.lines H₀ H} {V : Values} {E F Q : (X.self.all.axes H).Mod V.R} {b : Band P} {k : List (LinePolynomialData d b)} (W : Walls f k) (w : ℕ)
  (D : Lift.Support (X.self.all.rich H)) (a : ℝ)

def last (V : Values) (E : (X.self.all.axes H).Mod V.R) : ℝ := limitTest (fun _ => W.value w) V E

def Normed : Prop := ∀ ⦃V : Values⦄ ⦃E : (X.self.all.axes H).Mod V.R⦄, D.Has E → |W.value w E| ≤ a * size D.h E

theorem last_eq (thick : Robustness.ExactTestTheory.IsAlong E) : W.last w V E = W.test w H E.obj.chi := Lift.Worlds.limitTest_eq fun _ _ F c =>
  (W.value_eq (Robustness.ExactTestTheory.IsAlong.thickOn (E := F) (fun p g u v => (thick u v).congr fun δ => by simp [loss_eq_sum, c.lossAt]) Exact.direction_nonneg)).trans
    (congrArg _ (funext fun a => (c.chi a).trans (one_mul _)))

namespace Normed
variable {W w D a}

section
variable (h : W.Normed w D a)
include h

theorem tendsto (has : D.Has E) : Tendsto (fun U : Lift.Worlds.LimitModel => W.value w (U.cx 1 E)) Lift.Worlds.valueSystemUltrafilter (𝓝 (W.last w V E)) :=
  Lift.Worlds.tendsto_valueSystemUltrafilter ((eventually_copy E).mono fun _ c => (h (c.has has)).trans_eq (congrArg _ (c.size _)))

theorem abs_last_le (has : D.Has E) : |W.last w V E| ≤ a * size D.h E := le_of_tendsto (h.tendsto has).abs ((eventually_copy E).mono fun _ c => by simpa [c.size] using h (c.has has))

theorem isTest {s μ : ℝ} (tiny : Lift.huge d * (|s| * a + |μ| * Lift.huge d) ≤ 1) (V : Values) : D.IsTest (R := V.R) fun E => s * W.value w E - μ * Lift.lean D.h E :=
  D.isTest_tilt (fun _ _ _ e _ _ _ => W.value_ext e) (fun _ has => h has) tiny

theorem limit_tilt (has : D.Has E) (s μ : ℝ) (q) : limitTest (fun _ F => s * W.value w F - μ * Lift.lean q F) V E = s * W.last w V E - μ * Lift.lean q E :=
  (((h.tendsto has).const_mul s).sub (tendsto_nhds_of_eventually_eq ((eventually_copy E).mono fun _ c => by simp [Lift.lean, Lift.charge, c.chi]))).limUnder_eq

end

theorem isBounded {A B} (h : W.Normed w D (L.norm B i)) (B0 : 0 ≤ B) (s : Wide.Suits L A i D) (V) : Wide.IsBounded L i (W.last w V) (B * cost d 2) := by
  refine ⟨mul_nonneg B0 (cost_twist_constant_pos ..).le, fun E F Q t x y z => tendsto_nhds_unique_of_eventuallyEq (h.tendsto (s.has y)) ((h.tendsto (s.has x)).add (h.tendsto (s.has z))) ?_,
    fun E dead => (h.abs_last_le (s.has dead)).trans ((mul_le_mul_of_nonneg_left (size_le (K := 2) (L.ample_pol i).nef (.of_nef D.ample.nef (by simpa only [two_smul] using s.nef)) E)
      (div_nonneg B0 (by simp))).trans_eq (by unfold Levels.norm; ring))⟩
  filter_upwards [Lift.Worlds.eventually_ext t] with _ t using W.value_ext t

end FormsAsCovers.Summit.Far.Global.Walls.Normed
