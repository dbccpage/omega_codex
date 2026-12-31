import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ}

def gr_X (i : Fin R) : W0 R 4 → ℂ_[p] := fun w => if w.1 = [i] then 1 else 0
def gr_sh (i : Fin R) (y : W0 R 4 → ℂ_[p]) : W0 R 4 → ℂ_[p] := fun w => wordExtendByZero₂ y (i :: w.1)

theorem gr_low_val {d : ℕ} {y : W0 R 4 → ℂ_[p]} (hy : Low p d y) (l : List (Fin R)) (h : l.length ≤ 4)
    (hl : l.length < d) : y ⟨l, h⟩ = 0 := hy ⟨l, h⟩ hl

theorem gr_X_val (i : Fin R) (l : List (Fin R)) (h : l.length ≤ 4) :
    gr_X p i ⟨l, h⟩ = if l = [i] then 1 else 0 := rfl

theorem mul0_letter_apply_nil0 (i : Fin R) (z : W0 R 4 → ℂ_[p]) : truncMul (gr_X p i) z emptyWord = 0 := by
  rw [truncMul_emptyWord]; simp [gr_X]

theorem mul0_letter_apply_cons (i j : Fin R) (l : List (Fin R)) (h : (j :: l).length ≤ 4) (z : W0 R 4 → ℂ_[p]) :
    truncMul (gr_X p i) z ⟨j :: l, h⟩ = if j = i then z ⟨l, by simp at h; omega⟩ else 0 := by
  rw [truncMul_apply]
  simp only [List.length_cons]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [Finset.sum_eq_zero]
  · simp [gr_X]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [gr_X_val, if_neg, zero_mul]
    intro he
    have := congrArg List.length he
    simp only [List.length_take, List.length_cons, List.length_nil] at this
    omega

theorem gr_dec (y : W0 R 4 → ℂ_[p]) :
    y = y emptyWord • truncOne + ∑ i, truncMul (gr_X p i) (gr_sh p i y) := by
  funext ⟨l, hl⟩
  rw [Pi.add_apply, Finset.sum_apply]
  cases l with
  | nil => simp [truncOne, mul0_letter_apply_nil0]
  | cons j l =>
    simp only [mul0_letter_apply_cons, Pi.smul_apply, truncOne, smul_eq_mul]
    simp [gr_sh, wordExtendByZero_of_length_le _ _ hl]

theorem gr_low_sh {d : ℕ} (i : Fin R) (y : W0 R 4 → ℂ_[p]) (hy : Low p (d + 1) y) :
    Low p d (gr_sh p i y) := by
  intro w hw
  simp only [gr_sh, wordExtendByZero₂]
  split_ifs with h
  · exact hy _ (by simp; omega)
  · rfl

theorem gr_low_mul {a b : ℕ} (x z : W0 R 4 → ℂ_[p]) (hx : Low p a x) (hz : Low p b z) :
    Low p (a + b) (truncMul x z) := by
  intro w hw
  rw [truncMul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : (w.1.take k).length < a
  · rw [hx _ hk, zero_mul]
  · simp only [List.length_take] at hk
    rw [hz _ (by simp only [List.length_drop]; omega), mul_zero]

theorem gr_low_add {d : ℕ} (x z : W0 R 4 → ℂ_[p]) (hx : Low p d x) (hz : Low p d z) :
    Low p d (x + z) := by
  intro w hw; simp [hx w hw, hz w hw]

theorem gr_low_sum {d : ℕ} (f : Fin R → W0 R 4 → ℂ_[p]) (hf : ∀ i, Low p d (f i)) :
    Low p d (∑ i, f i) := by
  intro w hw; simp [Finset.sum_apply, hf _ w hw]

theorem gr_low_X (i : Fin R) : Low p 1 (gr_X p i) := by
  intro w hw
  have : w.1 ≠ [i] := fun h => by rw [h] at hw; simp at hw
  simp [gr_X, this]

theorem gr_low_mono {d e : ℕ} (h : e ≤ d) (y : W0 R 4 → ℂ_[p]) (hy : Low p d y) : Low p e y :=
  fun w hw => hy w (by omega)

end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
