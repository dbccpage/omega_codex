import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CornerBound

namespace FormsAsCovers.Summit.Far.Line.Levels

open Filter Finset
open Grand.Limit (Divisors IsConvex)

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' : ℕ} [NeZero d] [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (L : Levels f.lines H H') {b : Far.Scales.Band P'} {lineTestList : List (Far.Scales.LinePolynomialData d' b)} {r : ℝ}

theorem eventually_bound_of_no_annihilator (z) (none : L.kill = ∅) : ∀ᶠ n in atTop, L.Late z n := by
  filter_upwards [eventually_ne_atTop 0, eventually_all.2 fun e => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (f.lines.slope L.h e)] with n a c
  exact ⟨a, c, by simp [none]⟩

variable (pos : 0 < r) (lines : ∀ y ∈ lineTestList, ∃ i, r • f.υ i = y.υ)
include pos lines

theorem top_le (p) : Far.Scales.top lineTestList p ≤ ⌈r⌉₊ * L.fits.ends.1 p := by
  rw [Short.ends_apply]
  induction lineTestList with
  | nil => change (0 : ℝ) ≤ _; positivity
  | cons y l h =>
    obtain ⟨⟨i, e⟩, rest⟩ := List.forall_mem_cons.1 lines
    exact max_le ((congrFun e p).ge.trans (by grw [Pi.smul_apply, smul_eq_mul, ← Nat.le_ceil, ← single_le_sum (fun _ _ => abs_nonneg _) (mem_univ i), ← le_abs_self])) (h rest)

theorem isBroad (above : IsConvex (L.h.1 - b.U)) (low : IsConvex (b.U - b.Z)) (n : ℕ) : Far.Scales.IsBroad lineTestList X'.self.all (1 + r⁻¹.toNNReal * 4 ^ n) (L.pol n) :=
  PrimeToPointPath.broad above low (n := n) fun y m => by
    obtain ⟨i, e⟩ := lines y m
    have rest : L.fits.ends - L.fits.tip (i, true) ∈ (X'.self.all.rich H').nef := by
      rw [Lines.Fits.ends, ← sum_erase_eq_sub (mem_univ _)]; exact sum_mem fun _ _ => f.lines.convex_pole _
    refine IsConvex.congr rest fun p => congrArg (L.fits.ends.1 p - ·) ?_
    simp [Lines.Fits.tip, pole, ← e, pos.le, mul_max_of_nonneg, pos.ne']

end FormsAsCovers.Summit.Far.Line.Levels
