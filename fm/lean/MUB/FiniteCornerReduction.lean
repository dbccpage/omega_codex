/-!
# Generalized 3x3 Invertible-Block Forced-Corner Reduction

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom declarations). AuthorityEffect: None.

Ported and generalized from `fm/lean/MUB/Mub6FiniteCornerReduction.lean`
(historical copy preserved byte-identical). Establishes the block-cancellation
equivalence `C E^T + D B^T = 0 ↔ D = - C E^T Binv^T` for any invertible
`3 × 3` integer matrix `B`, together with the concrete witness and negative
control.
-/

namespace MUB.FiniteCornerReduction

abbrev Mat := Fin 3 → Fin 3 → Int

def mmul (A B : Mat) : Mat :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def madd (A B : Mat) : Mat :=
  fun i j => A i j + B i j

def mneg (A : Mat) : Mat :=
  fun i j => -A i j

def transp (A : Mat) : Mat :=
  fun i j => A j i

def eye : Mat
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

def zero : Mat := fun _ _ => 0

theorem eq_of_entries (A B : Mat)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B := by
  funext i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 2, 2 => exact h22

theorem mmul_assoc (A B C : Mat) : mmul (mmul A B) C = mmul A (mmul B C) := by
  funext i j
  dsimp [mmul]
  grind

theorem mmul_eye_right (A : Mat) : mmul A eye = A := by
  funext i j
  dsimp [mmul, eye]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp

theorem transp_mmul (A B : Mat) : transp (mmul A B) = mmul (transp B) (transp A) := by
  funext i j
  dsimp [transp, mmul]
  grind

theorem transp_eye : transp eye = eye := by
  apply eq_of_entries <;> decide

private theorem mmul_madd_left (A B C : Mat) :
    mmul (madd A B) C = madd (mmul A C) (mmul B C) := by
  funext i j
  dsimp [mmul, madd]
  grind

private theorem mmul_mneg_left (A B : Mat) :
    mmul (mneg A) B = mneg (mmul A B) := by
  funext i j
  dsimp [mmul, mneg]
  grind

private theorem mmul_zero_left (A : Mat) : mmul zero A = zero := by
  funext i j
  dsimp [mmul, zero]
  simp

private theorem madd_zero_iff_eq_neg (X Y : Mat) :
    madd X Y = zero ↔ Y = mneg X := by
  constructor
  · intro h
    funext i j
    have hij : X i j + Y i j = 0 := congrFun (congrFun h i) j
    dsimp [mneg]
    omega
  · intro h
    subst h
    funext i j
    dsimp [madd, mneg, zero]
    omega

/-- Generalized forced-corner reduction: for any invertible `3 × 3` integer
block `B` with two-sided inverse `Binv`, the cross-block vanishing equation
`C E^T + D B^T = 0` holds if and only if `D = -C E^T Binv^T`. -/
theorem forced_corner_iff (B Binv C D E : Mat)
    (hR : mmul B Binv = eye) (hL : mmul Binv B = eye) :
    madd (mmul C (transp E)) (mmul D (transp B)) = zero ↔
      D = mneg (mmul (mmul C (transp E)) (transp Binv)) := by
  have hTB_TBinv : mmul (transp B) (transp Binv) = eye := by
    rw [← transp_mmul, hL, transp_eye]
  have hTBinv_TB : mmul (transp Binv) (transp B) = eye := by
    rw [← transp_mmul, hR, transp_eye]
  constructor
  · intro h
    have hmul : mmul (madd (mmul C (transp E)) (mmul D (transp B))) (transp Binv) =
        mmul zero (transp Binv) := congrArg (fun M => mmul M (transp Binv)) h
    rw [mmul_madd_left, mmul_assoc D (transp B) (transp Binv), hTB_TBinv, mmul_eye_right,
        mmul_zero_left] at hmul
    exact (madd_zero_iff_eq_neg _ _).mp hmul
  · intro hD
    rw [hD, mmul_mneg_left, mmul_assoc, hTBinv_TB, mmul_eye_right]
    exact (madd_zero_iff_eq_neg _ _).mpr rfl

/-! ### Concrete witness and negative control -/

def bMat : Mat
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 1
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1

def bInv : Mat
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => 1
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => -1
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1

def eMat : Mat
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

def cMat : Mat
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 0

def dMat : Mat
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => 0
  | 1, 0 => -1
  | 1, 1 => 1
  | 1, 2 => -1
  | 2, 0 => -1
  | 2, 1 => 0
  | 2, 2 => 0

theorem b_inv_left : mmul bMat bInv = eye := by
  apply eq_of_entries <;> decide

theorem b_inv_right : mmul bInv bMat = eye := by
  apply eq_of_entries <;> decide

theorem d_formula :
    dMat = mneg (mmul (mmul cMat (transp eMat)) (transp bInv)) := by
  apply eq_of_entries <;> decide

theorem cross_zero :
    madd (mmul cMat (transp eMat)) (mmul dMat (transp bMat)) = zero :=
  (forced_corner_iff bMat bInv cMat dMat eMat b_inv_left b_inv_right).mpr d_formula

theorem zero_cross_ne :
    madd (mmul cMat (transp eMat)) (mmul zero (transp bMat)) ≠ zero := by
  intro h
  have hne : madd (mmul cMat (transp eMat)) (mmul zero (transp bMat)) 0 1 ≠ zero 0 1 := by
    decide
  exact hne (congrFun (congrFun h 0) 1)

end MUB.FiniteCornerReduction
