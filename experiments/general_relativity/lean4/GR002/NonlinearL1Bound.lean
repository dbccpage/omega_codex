import GR002.ExactRat

/-!
# Conditional Nonlinear `ℓ¹` Lower Bound and Local Zero Exclusion

Proves the finite dual-witness lower bound
`‖F₀ + J z + r(z)‖₁ ≥ y^T F₀ - η ρ - (M / 2) ρ²`
from explicit dual-box (`‖y‖_∞ ≤ 1`), Jacobian-annihilation (`‖J^T y‖_∞ ≤ η`),
update-ball (`‖z‖₁ ≤ ρ`), and remainder-bound hypotheses (`0 ≤ η`, `0 ≤ M`).
Explicitly includes `0 ≤ η` and `0 ≤ M` so the theorem cannot hold vacuously
at `n = 0` with negative `η`.

A positive lower bound excludes roots only inside the declared ball
`‖z‖₁ ≤ ρ`, illustrated by `F(x) = 1 - x²` (lower bound `3/4` on `|x| ≤ 1/2`,
root at `x = 1`).
-/

namespace GR002.NonlinearL1Bound

open GR002.ExactRat

theorem linfBound_neg {n : Nat} {v : QVec n} {B : Q} (h : linfBound v B) :
    linfBound (vneg v) B := by
  intro i
  dsimp [vneg]
  rw [qabs_neg]
  exact h i

theorem dotVec_le_l1Norm_of_linf_le_one {m : Nat} (y v : QVec m)
    (hy : linfBound y 1) :
    dotVec y v ≤ l1Norm v := by
  dsimp [dotVec, l1Norm]
  apply sumFin_le
  intro i
  have hbi := (qabs_le_iff_neg_le_and_le (y i) 1).mp (hy i)
  have hm := mul_le_weight_mul_qabs (y i) 1 (v i) hbi.1 hbi.2
  rwa [Q.one_mul] at hm

theorem neg_l1Norm_le_dotVec_of_linf_le_one {m : Nat} (y v : QVec m)
    (hy : linfBound y 1) :
    -(l1Norm v) ≤ dotVec y v := by
  have h1 : dotVec (vneg y) v ≤ l1Norm v :=
    dotVec_le_l1Norm_of_linf_le_one (vneg y) v (linfBound_neg hy)
  have hneg : dotVec (vneg y) v = -(dotVec y v) := by
    dsimp [dotVec, vneg]
    rw [← sumFin_neg]
    congr 1; funext i; exact Q.neg_mul (y i) (v i)
  rw [hneg] at h1
  have h2 := (Q.neg_le_neg_iff (l1Norm v) (-(dotVec y v))).mpr h1
  rwa [Q.neg_neg] at h2

theorem neg_eta_rho_le_dotVec_of_bounds {n : Nat} (a z : QVec n) (η ρ : Q)
    (hη : 0 ≤ η) (ha : linfBound a η) (hz : l1Norm z ≤ ρ) :
    -(η * ρ) ≤ dotVec a z := by
  have h1 : dotVec (vneg a) z ≤ η * l1Norm z := by
    dsimp [dotVec, l1Norm, vneg]
    rw [← sumFin_const_mul]
    apply sumFin_le
    intro j
    have hbj := (qabs_le_iff_neg_le_and_le (-a j) η).mp (by rw [qabs_neg]; exact ha j)
    exact mul_le_weight_mul_qabs (-a j) η (z j) hbj.1 hbj.2
  have hneg : dotVec (vneg a) z = -(dotVec a z) := by
    dsimp [dotVec, vneg]
    rw [← sumFin_neg]
    congr 1; funext j; exact Q.neg_mul (a j) (z j)
  rw [hneg] at h1
  have h2 : -(η * l1Norm z) ≤ dotVec a z := by
    have h := (Q.neg_le_neg_iff (η * l1Norm z) (-(dotVec a z))).mpr h1
    rwa [Q.neg_neg] at h
  have h3 : η * l1Norm z ≤ η * ρ := Q.mul_le_mul_of_nonneg_left hz hη
  have h4 : -(η * ρ) ≤ -(η * l1Norm z) := (Q.neg_le_neg_iff (η * ρ) (η * l1Norm z)).mpr h3
  exact Q.le_trans h4 h2

/-- Main Theorem (Feature 9, remainder bound in `ρ²` form):
`‖F₀ + J z + r‖₁ ≥ y^T F₀ - η ρ - (M/2) ρ²`. -/
theorem conditional_nonlinear_l1_lower_bound_of_ball_rem {m n : Nat}
    (F0 r : QVec m) (J : Mat m n) (y : QVec m) (z : QVec n)
    (η ρ M : Q)
    (hη : 0 ≤ η)
    (hy : linfBound y 1)
    (hJ : linfBound (mulVec (transpose J) y) η)
    (hz : l1Norm z ≤ ρ)
    (hr : l1Norm r ≤ (M / 2) * (ρ * ρ)) :
    dotVec y F0 - η * ρ - (M / 2) * (ρ * ρ) ≤
      l1Norm (vadd F0 (vadd (mulVec J z) r)) := by
  have hpair : dotVec y (vadd F0 (vadd (mulVec J z) r)) ≤
      l1Norm (vadd F0 (vadd (mulVec J z) r)) :=
    dotVec_le_l1Norm_of_linf_le_one y _ hy
  have hsplit : dotVec y (vadd F0 (vadd (mulVec J z) r)) =
      dotVec y F0 + dotVec (mulVec (transpose J) y) z + dotVec y r := by
    rw [dotVec_add_right, dotVec_add_right, dotVec_mulVec_transpose]
    rat_ring
  have hJz := neg_eta_rho_le_dotVec_of_bounds (mulVec (transpose J) y) z η ρ hη hJ hz
  have hr1 : -(l1Norm r) ≤ dotVec y r := neg_l1Norm_le_dotVec_of_linf_le_one y r hy
  have hr2 : -((M / 2) * (ρ * ρ)) ≤ -(l1Norm r) :=
    (Q.neg_le_neg_iff ((M / 2) * (ρ * ρ)) (l1Norm r)).mpr hr
  have hr_bd : -((M / 2) * (ρ * ρ)) ≤ dotVec y r := Q.le_trans hr2 hr1
  have hsum : dotVec y F0 + (-(η * ρ)) + (-((M / 2) * (ρ * ρ))) ≤
      dotVec y F0 + dotVec (mulVec (transpose J) y) z + dotVec y r :=
    Q.add_le_add (Q.add_le_add_left hJz (dotVec y F0)) hr_bd
  have hLHS : dotVec y F0 - η * ρ - (M / 2) * (ρ * ρ) =
      dotVec y F0 + (-(η * ρ)) + (-((M / 2) * (ρ * ρ))) := by rat_ring
  rw [hLHS]
  rw [← hsplit] at hsum
  exact Q.le_trans hsum hpair

theorem l1Norm_nonneg {n : Nat} (v : QVec n) : 0 ≤ l1Norm v :=
  sumFin_nonneg _ (fun i => qabs_nonneg (v i))

/-- Quadratic-norm remainder corollary matching `nonlinear_certificate.py`:
`‖r‖₁ ≤ (M/2) ‖z‖₁²`, `0 ≤ M`, and `‖z‖₁ ≤ ρ` imply the lower bound. -/
theorem conditional_nonlinear_l1_lower_bound {m n : Nat}
    (F0 r : QVec m) (J : Mat m n) (y : QVec m) (z : QVec n)
    (η ρ M : Q)
    (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hy : linfBound y 1)
    (hJ : linfBound (mulVec (transpose J) y) η)
    (hz : l1Norm z ≤ ρ)
    (hr : l1Norm r ≤ (M / 2) * (l1Norm z * l1Norm z)) :
    dotVec y F0 - η * ρ - (M / 2) * (ρ * ρ) ≤
      l1Norm (vadd F0 (vadd (mulVec J z) r)) := by
  have hz_nn : 0 ≤ l1Norm z := l1Norm_nonneg z
  have hρ_nn : 0 ≤ ρ := Q.le_trans hz_nn hz
  have hsq : l1Norm z * l1Norm z ≤ ρ * ρ :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left hz hz_nn) (Q.mul_le_mul_of_nonneg_right hz hρ_nn)
  have hM2 : 0 ≤ M / 2 := Q.mul_nonneg hM (by decide : (0 : Q) ≤ (2 : Q)⁻¹)
  have hr_ball : l1Norm r ≤ (M / 2) * (ρ * ρ) :=
    Q.le_trans hr (Q.mul_le_mul_of_nonneg_left hsq hM2)
  exact conditional_nonlinear_l1_lower_bound_of_ball_rem F0 r J y z η ρ M hη hy hJ hz hr_ball

/-- Local zero-exclusion corollary: positive lower bound excludes roots in `‖z‖₁ ≤ ρ`. -/
theorem conditional_no_root_in_ball {m n : Nat}
    (F0 : QVec m) (J : Mat m n) (r : QVec n → QVec m) (y : QVec m)
    (η ρ M : Q)
    (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hy : linfBound y 1)
    (hJ : linfBound (mulVec (transpose J) y) η)
    (hr : ∀ z, l1Norm z ≤ ρ → l1Norm (r z) ≤ (M / 2) * (l1Norm z * l1Norm z))
    (hpos : 0 < dotVec y F0 - η * ρ - (M / 2) * (ρ * ρ)) :
    ∀ z : QVec n, l1Norm z ≤ ρ → vadd F0 (vadd (mulVec J z) (r z)) ≠ vzero := by
  intro z hz hzero
  have hlb := conditional_nonlinear_l1_lower_bound F0 (r z) J y z η ρ M
    hη hM hy hJ hz (hr z hz)
  have hl1z : l1Norm (vadd F0 (vadd (mulVec J z) (r z))) = 0 := by
    rw [hzero]
    dsimp [l1Norm, vzero]
    apply sumOver_eq_zero_of_all_zero
    intro i _
    exact qabs_zero
  rw [hl1z] at hlb
  exact Q.not_le_of_lt hpos hlb

/-! ### Exact `F(x) = 1 - x²` Fixture (`nonlinear_certificate.py`) -/

theorem one_minus_sq_remainder_bound (x : Q) :
    qabs (-(x * x)) ≤ (2 / 2 : Q) * (qabs x * qabs x) := by
  rw [qabs_neg, qabs_mul]
  have h22 : (2 / 2 : Q) = 1 := by decide
  rw [h22, Q.one_mul]
  exact Q.le_refl _

theorem one_minus_sq_lower_bound_on_half_ball (x : Q) (hx : qabs x ≤ 1 / 2) :
    (3 / 4 : Q) ≤ qabs (1 - x * x) ∧ (1 - x * x ≠ 0) := by
  let F0 : QVec 1 := fun _ => 1
  let J : Mat 1 1 := zeroMat 1 1
  let y : QVec 1 := fun _ => 1
  let z : QVec 1 := fun _ => x
  let r : QVec 1 := fun _ => -(x * x)
  have hl1z : l1Norm z = qabs x := by
    change qabs x + 0 = qabs x; rat_ring
  have hl1r : l1Norm r = qabs (-(x * x)) := by
    change qabs (-(x * x)) + 0 = qabs (-(x * x)); rat_ring
  have hlb := conditional_nonlinear_l1_lower_bound F0 r J y z 0 (1 / 2) 2
    (Q.le_refl 0) (by decide)
    (fun i => match i with | ⟨0, _⟩ => by decide)
    (fun i => match i with | ⟨0, _⟩ => by dsimp [mulVec, transpose, J, zeroMat, sumFin, sumOver]; decide)
    (by rw [hl1z]; exact hx)
    (by rw [hl1r, hl1z]; exact one_minus_sq_remainder_bound x)
  have hLHS : dotVec y F0 - 0 * (1 / 2) - (2 / 2) * ((1 / 2) * (1 / 2)) = (3 / 4 : Q) := by
    dsimp [dotVec, sumFin, sumOver, y, F0]
    decide
  have hRHS : l1Norm (vadd F0 (vadd (mulVec J z) r)) = qabs (1 - x * x) := by
    change qabs (1 + ((0 * x + 0) + -(x * x))) + 0 = qabs (1 - x * x)
    have hval : 1 + ((0 * x + 0) + -(x * x)) = 1 - x * x := by rat_ring
    rw [hval, Q.add_zero]
  rw [hLHS, hRHS] at hlb
  refine ⟨hlb, ?_⟩
  intro h0
  rw [h0, qabs_zero] at hlb
  exact (by decide : ¬ ((3 / 4 : Q) ≤ 0)) hlb

theorem one_minus_sq_root_at_one :
    (1 : Q) - 1 * 1 = 0 := by
  decide

end GR002.NonlinearL1Bound
