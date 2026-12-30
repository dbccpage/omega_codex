import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Mass
later_mathlib

open Function Set MeasureTheory Discrete CatZeroCone EuclideanCone NumberField ModP ParabolicBundle
  FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι : Type} [Fintype ι]
  [DecidableEq ι] {t l : ℕ} {S : HeightBoundParameters L} {P : ℕ → Probe S}

theorem inner_clippedTree_one_le {lo : ℝ} (hlo : lo ∈ Ioc 0 (S.upperEnd : ℝ)) :
    letI κ := Leaf ι S.n
    ⟪clippedTree X ι P, 1⟫ ≤
      profileInner (fun _ : κ => window S.n lo S.upperEnd)
        (fun _ => onLowDigits 1 (halfSumDensity P S.n)) +
        card κ * S.n * (lo / S.leastWeight) + S.errorUnit κ ^ 2 := by
  let γ := window S.n lo S.upperEnd 0
  set u := lo / S.leastWeight
  have step (s) := calc Real.log 2 - u
    _ ≤ Real.log 2 - lo / (P s).r := by
        grw [div_le_div_of_nonneg_left hlo.1.le S.leastWeight_pos (P s).le_r]
    _ ≤ (P s).gain γ := by
        simpa using (P s).le_gain_of_eq_pow (γ := γ) (k := 0) hlo zero_le_one zero_le_one
          (by simp [γ, window_apply, S.n_pos, apply_ite])
  let κ := Leaf ι S.n
  have mass_le : ⟪clippedTree X ι P, 1⟫ ≤ card κ * (S.n / 2 * Real.log 2) + S.errorUnit κ ^ 2 :=
    inner_tree_one_le zero_le
  have le_integral := calc card κ * (S.n / 2 * (Real.log 2 - u))
    _ = card κ * ((∑ _s ∈ .range S.n, (Real.log 2 - u)) / 2) := by
        rw [Finset.sum_const, Finset.card_range]
        ring
    _ ≤ card κ * ((∑ s ∈ .range S.n, (P s).gain γ) / 2) := by grw [← step]
    _ = profileInner (fun _ : κ => window S.n lo S.upperEnd)
        (fun _ => onLowDigits 1 (halfSumDensity P S.n)) := by
        simp only [profileInner, γ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          logInner_halfSumDensity P _ (isCompactlySupported_window _ hlo.1 _)]
  have slack : 0 ≤ card κ * S.n * u := by positivity [hlo.1, S.leastWeight_pos]
  linear_combination mass_le + le_integral + slack / 2

theorem tree_le_one : LeAlong id (tree X ι P t l) 1 (2 * (2 * √(card (Leaf ι t)))) := by
  cases t
  exacts [CenteredFamily.LeAlong.zero_left.mono
    (by simp), hasSmallCarry_leastResidue_id.clipped_le_one]

theorem Probe.mul_log_side_le (P : Probe S) (hl : l ≤ S.n) :
    P.r * ((Real.log 2 + 2 / S.Q) * Real.log (S.side l) + 3860 * S.n * Real.log S.Q) ≤
      Real.log S.Q * (P.gain (S.linearProfile 0) + 6000 * S.ϖ * S.n) := by
  have side_le : Real.log (S.side l) ≤ (S.R + 5 * S.n) * Real.log S.Q := by
    grw [Nat.cast_pow, Real.log_pow, show S.R + 4 * S.n + l ≤ S.R + 5 * S.n by omega]
    simp
  have main_le := calc Real.log 2 * Real.log (S.side l)
    _ ≤ Real.log 2 * ((S.R + 5 * S.n) * Real.log S.Q) := by grw [side_le]
    _ = (Real.log 2 * S.R + 5 * S.n * Real.log 2) * Real.log S.Q := by ring
    _ ≤ (Real.log 2 * S.R + 5 * S.n) * Real.log S.Q := by
        gcongr (_ + ?_) * _
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have error_le := calc 2 / S.Q * Real.log (S.side l)
    _ ≤ 2 / S.Q * (S.n * S.Q) := by
        grw [Nat.cast_pow, Real.log_pow, S.mul_log_le_mul (by omega)]
    _ = 2 * S.n := by field
    _ ≤ 2 * S.n * Real.log S.Q := le_mul_of_one_le_right (by positivity) S.one_le_log_Q
  have r_le : (2 * P.r : ℝ) ≤ 3 * S.ϖ := P.r_le
  have le_gain : P.r * Real.log 2 * S.R - 3 * S.ϖ * S.n ≤ P.gain (S.linearProfile 0) :=
    P.le_gain_linearProfile
  calc _ ≤ Real.log S.Q * (P.r * Real.log 2 * S.R + 3867 * P.r * S.n) := by
        linear_combination (P.r : ℝ) * (main_le + error_le)
    _ ≤ Real.log S.Q * (P.gain (S.linearProfile 0) + 6000 * S.ϖ * S.n) := by
        gcongr _ * ?_
        nlinarith [S.n.cast_nonneg (α := ℝ), S.ϖ.coe_nonneg]

theorem heightLE_tree (le : t + l ≤ S.n) ⦃E⦄ (hE : Uniform E) :
    HeightLE (tree X ι P t l E) (card (Leaf ι t) *
      (Real.log S.Q *
        ((∑ s ∈ .range t, (P s).gain (S.linearProfile 0)) / 2 + t * (3000 * S.ϖ * S.n)))) := by
  induction t generalizing l with
  | zero => simpa [tree, hE] using heightLE_zero
  | succ t ih =>
    let m : ℝ := card (Leaf ι t)
    have light : ⟪tree X ι P t (l + 1), 1⟫ ≤ 2 * (m * S.n) := by
      grw [inner_tree_one_le (by omega), S.errorUnit_sq_le, show t ≤ S.n by omega,
        Real.log_le_self zero_le_two]
      exact le_of_eq (by ring)
    have step := (P t).heightLE_cubeStep tree_le_one light (ih (by omega))
    have doubles : card (Leaf ι (t + 1)) = card (Leaf ι t) + card (Leaf ι t) := Fintype.card_sum
    refine (heightLE_clipped step hE).mono le_rfl ?_
    grw [(P t).mul_log_side_le (l := l + 1) (by omega)]
    push_cast [Finset.sum_range_succ, doubles]
    exact le_of_eq (by ring)

end HeightUpperBound
