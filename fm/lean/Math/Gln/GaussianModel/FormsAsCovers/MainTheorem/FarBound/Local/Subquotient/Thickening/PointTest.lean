import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PolynomialTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.LongLineRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales.Point
open CategoryTheory RamanujanBound Filter Transport
open Grand.Limit (Divisors IsConvex)
open Fibres (polars)

variable {P P₀ ι R : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  [Ring R] [Algebra ℚ R] [BigLength R] {H : (convex P).Convex} {b : Band P} (k : List (LinePolynomialData d b)) (x : Point b)

def error : Point b → ℝ | finite .. => 0 | ball (w := w) (l := l) .. => b.error k.length w l

def IsClose (H : (convex P).Convex) : Prop :=
  Always d H b.U {x.inner k} fun h χ m => ∀ N ≥ (1 : ℝ), IsConvex (h - N • b.Z) → N ^ k.length * |x.test k H χ - global k H χ| ≤ x.error k * m

theorem eventually_isClose : ∀ᶠ H in polars P, x.IsClose k H := by
  obtain _ | ⟨C, β, good, holds⟩ := x
  · exact .of_forall fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [test, error]
  exact eventually_inner k good holds

variable {k x} (w : x.Works R X.self.all H k)
include w

theorem Works.bounds {f : Line.Product ι X₀ X} {H₀} {L : Line.Levels f.lines H₀ H} (card : k.length = Fintype.card ι) (lies : ∀ ⦃E : (X.self.all.axes H).Mod R⦄, L.Has E → Lies x.core E)
    (above : IsConvex (L.h.1 - b.U)) (long : ∀ y ∈ k, IsConvex (L.fits.ends.1 - y.υ ⊔ 0)) : L.Bounds R (x.value k) (localNorm k) :=
  ⟨(localNorm_pos k).le, fun _ _ _ e p q r => w.add e (lies p) (lies q) (lies r), fun {K E} one has =>
    have p := zero_le_one.trans one; have nef := (X.self.all.rich H).nef.smul_mem p (show L.fits.ends ∈ _ from sum_mem fun e _ => f.lines.convex_pole e)
    card ▸ w.le ⟨L.ample.imp fun _ => .imp_right fun m => by convert add_mem m nef using 1; abel, (above.add nef).congr fun _ => sub_add_eq_add_sub .., one,
      fun y m => (IsConvex.add L.ample.nef ((long y m).const_mul p)).congr fun q => by change L.h.1 q + K * (_ - _) = L.h.1 q + K * L.fits.ends.1 q - K * _; ring⟩ (lies has)⟩

theorem Works.close (near : x.IsClose k H) {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes H)} {π} {M ε B N : ℝ} (c : Computes T ((N ^ k.length / M) • π ⌈N⌉₊))
    (a : Approximates k π M ε B id H) (pos : 0 < M) (one : 1 ≤ B) (late : 2 * B ≤ N) (u : IsConvex (H.1 - b.U)) (z : IsConvex (H.1 - N • b.Z)) {E : (X.self.all.axes H).Mod R}
    (thick : IsThickOnMajorant E) (core : Lies x.core E) (inside : Lies (x.inner k) E) :
    |N ^ k.length / M * x.value k E - Diagonal.PartialClassEmbedding.value T.t E| ≤ (x.error k + ε) / M * size ((convex P).polar H) E := by
  obtain ⟨i⟩ := Lift.ripe_iso_of_isThickOnMajorant thick
  have N0 : 0 < N := by linarith
  have first := near Robustness.ExactTestTheory.ample_polar u thick (by simpa) N (by linarith) z
  rw [w.inner core inside, show (Lift.partAlongDirection E).obj.chi = E.obj.chi from funext fun a => TriAdditive.iso (Axes.chi_additive _ _ a) i, c.value, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
  grw [abs_sub_le _ (global k H E.obj.chi), mul_add, first, a.le one Robustness.ExactTestTheory.ample_polar u late z thick]; exact le_of_eq (by ring)

omit w in
open Topology Tests.Filtration Robustness.Ranks Diagonal.LatticeTranslates in
theorem thick_on_majorant_of_has {f : Line.Product ι X₀ X} {H₀} {L : Line.Levels f.lines H₀ H} {E : (X.self.all.axes H).Mod R} (has : L.Has E) : IsThickOnMajorant E :=
  thick_on_majorant_of_along fun h g _ pos => by
  let p := L.h
  obtain ⟨K, pK, le⟩ : ∃ K > (0 : ℝ), g.1 ≤ K • p.1 := let ⟨c, le⟩ := L.large g; ⟨c ⊔ 1, by simp, le.trans (smul_le_smul_of_nonneg_right le_sup_left L.nonneg)⟩
  have thick := (Line.thickOn_iff_loss L.ample L.nonneg).2.1 ((Line.thickOn_iff_loss L.ample L.nonneg).1.1 has.thick)
  have lim := thick.comp (by simpa using Filter.TendstoNhdsWithinIoi.const_mul pK (tendsto_id (x := 𝓝[>] 0)) : Tendsto (K * ·) (𝓝[>] 0) (𝓝[>] 0))
  simp only [loss_eq_sum]
  refine Finset.sum_const_zero (s := .range (d + 1)) (M := ℝ) |>.subst (motive := fun x => Tendsto _ (𝓝[>] 0) (𝓝 x)) (tendsto_finsetSum _ fun n _ => ?_)
  have ample := L.ample
  obtain ⟨k, x, y⟩ := (tendsto_natCast_atTop_atTop.eventually ((ample.eventually (n • h)).and (ample.eventually (K • p - g)))).exists
  refine squeeze_zero' (.of_forall fun _ => (isSize_lossAt ..).nonneg _) ?_ (by simpa only [mul_zero, add_zero] using (lim.const_mul (cost d k)).add (lim.const_mul (cost d (k + k))))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨pt, small⟩
  have u : 1 ∈ X.self.all.sec ↑(t • g) := X.self.all.one (smul_nonneg pt.le pos)
  have v : 1 ∈ X.self.all.sec ↑(t • (K • p - g)) := X.self.all.one (smul_nonneg pt.le (sub_nonneg.2 le))
  refine (lossAt_factor (t := X.self.all.of (t • (K • p - g)) 1) (a' := n • h - t • (K • p - g)) (b' := n • h + (K * t) • p)
    (by rw [add_sub_cancel_left]; exact of_mem ..) (by rw [sub_sub_cancel]; exact of_mem ..)).trans ?_
  rw [← of_mul v u (g'' := (K * t) • p) (by module), ← of_mul u v (g'' := (K * t) • p) (by module), one_mul, show n • h + t • g = n • h - t • (K • p - g) + (K * t) • p by module]
  exact add_le_add (cost_lossAt_le_const_mul_loss ample.nef x ..) (cost_lossAt_le_const_mul_loss ample.nef ((x.sub ((y.smul pt.le).of_le y.nef small)).congr (by module) rfl) ..)

end FormsAsCovers.Summit.Far.Scales.Point
