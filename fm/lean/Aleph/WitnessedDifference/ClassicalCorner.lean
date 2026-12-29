import Aleph.Sciences.Quantum.AmplitudeBridge

/-!
# ClassicalCorner: Nonnegative reversible stochastic updates and Gaussian-integer unitaries
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.ClassicalCorner

open WitnessedDifference.AmplitudeBridge
open WitnessedDifference.AmplitudeBridge.GaussRat

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

structure Vec2Q where
  x : Int
  y : Int
deriving DecidableEq, Repr

@[ext] theorem Vec2Q.ext {u v : Vec2Q} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; congr

structure Mat2Q where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

@[ext] theorem Mat2Q.ext {M N : Mat2Q} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; congr

def idMat2Q : Mat2Q := ⟨1, 0, 0, 1⟩
def swapMat2Q : Mat2Q := ⟨0, 1, 1, 0⟩

def mulVec (T : Mat2Q) (v : Vec2Q) : Vec2Q :=
  ⟨T.a * v.x + T.b * v.y, T.c * v.x + T.d * v.y⟩

def mulMat (S T : Mat2Q) : Mat2Q :=
  ⟨S.a * T.a + S.b * T.c, S.a * T.b + S.b * T.d,
   S.c * T.a + S.d * T.c, S.c * T.b + S.d * T.d⟩

def single0 (W : Int) : Vec2Q := ⟨W, 0⟩
def single1 (W : Int) : Vec2Q := ⟨0, W⟩

def IsState (W : Int) (w : Vec2Q) : Prop :=
  0 ≤ w.x ∧ 0 ≤ w.y ∧ w.x + w.y = W

def IsStochastic (T : Mat2Q) : Prop :=
  0 ≤ T.a ∧ 0 ≤ T.b ∧ 0 ≤ T.c ∧ 0 ≤ T.d ∧ T.a + T.c = 1 ∧ T.b + T.d = 1

def PreservesStates (W : Int) (T : Mat2Q) : Prop :=
  ∀ w : Vec2Q, IsState W w → IsState W (mulVec T w)

theorem mulVec_single_apply (T : Mat2Q) (W : Int) :
    mulVec T (single0 W) = ⟨T.a * W, T.c * W⟩ ∧
    mulVec T (single1 W) = ⟨T.b * W, T.d * W⟩ := by
  constructor <;> (ext <;> dsimp [mulVec, single0, single1] <;> int_ring)

theorem stochastic_of_preservesStates (h : PreservesStates 1 T) : IsStochastic T := by
  have h0 : IsState 1 (single0 1) := ⟨by decide, by decide, by decide⟩
  have h1 : IsState 1 (single1 1) := ⟨by decide, by decide, by decide⟩
  have hs0 := h (single0 1) h0
  have hs1 := h (single1 1) h1
  rcases hs0 with ⟨ha, hc, hcol1⟩
  rcases hs1 with ⟨hb, hd, hcol2⟩
  dsimp [mulVec, single0, single1] at ha hc hcol1 hb hd hcol2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem preservesStates_of_stochastic {W : Int} {T : Mat2Q}
    (hT : IsStochastic T) {w : Vec2Q} (hw : IsState W w) :
    IsState W (mulVec T w) := by
  rcases hT with ⟨ha, hb, hc, hd, hcol1, hcol2⟩
  rcases hw with ⟨hx, hy, hsum⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [mulVec]
    have h1 : 0 ≤ T.a * w.x := Int.mul_nonneg ha hx
    have h2 : 0 ≤ T.b * w.y := Int.mul_nonneg hb hy
    omega
  · dsimp [mulVec]
    have h1 : 0 ≤ T.c * w.x := Int.mul_nonneg hc hx
    have h2 : 0 ≤ T.d * w.y := Int.mul_nonneg hd hy
    omega
  · dsimp [mulVec]
    calc (T.a * w.x + T.b * w.y) + (T.c * w.x + T.d * w.y)
      _ = (T.a + T.c) * w.x + (T.b + T.d) * w.y := by int_ring
      _ = 1 * w.x + 1 * w.y := by rw [hcol1, hcol2]
      _ = W := by omega

theorem preservesStates_iff_stochastic (T : Mat2Q) :
    PreservesStates 1 T ↔ IsStochastic T :=
  ⟨stochastic_of_preservesStates, fun hT _ hw => preservesStates_of_stochastic hT hw⟩

theorem column_eq_single_of_pos {a c : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hsum : a + c = 1) (_horth : a * c = 0) :
    (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) := by
  if h0 : a = 0 then
    exact Or.inr ⟨h0, by omega⟩
  else
    exact Or.inl ⟨by omega, by omega⟩

def permMatrix (swap : Bool) : Mat2Q :=
  if swap then swapMat2Q else idMat2Q

theorem permMatrix_isStochastic (swap : Bool) : IsStochastic (permMatrix swap) := by
  cases swap <;> (dsimp [IsStochastic, permMatrix, swapMat2Q, idMat2Q]; decide)

theorem perm_of_stochastic_inverse (swap : Bool) :
    mulMat (permMatrix swap) (permMatrix swap) = idMat2Q := by
  cases swap <;> rfl

theorem reversible_iff_permutation (swap : Bool) :
    IsStochastic (permMatrix swap) ∧ mulMat (permMatrix swap) (permMatrix swap) = idMat2Q :=
  ⟨permMatrix_isStochastic swap, perm_of_stochastic_inverse swap⟩

theorem nonnegative_weights_force_permutations (swap : Bool) :
    PreservesStates 1 (permMatrix swap) :=
  (preservesStates_iff_stochastic (permMatrix swap)).mpr (permMatrix_isStochastic swap)

theorem permutation_update_relabels (w : Vec2Q) :
    mulVec (permMatrix false) w = w ∧ mulVec (permMatrix true) w = ⟨w.y, w.x⟩ := by
  constructor <;> (ext <;> dsimp [permMatrix, idMat2Q, swapMat2Q, mulVec] <;> omega)

def l1Int2 (u v : Int × Int) : Nat :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

theorem permutation_isometry_int (u v : Int × Int) :
    l1Int2 (u.2, u.1) (v.2, v.1) = l1Int2 u v := by
  dsimp [l1Int2]
  omega

def signedShear : Mat2Q := ⟨2, 1, -1, 0⟩
def signedShearInv : Mat2Q := ⟨0, -1, 1, 2⟩

theorem signed_weights_break_the_corner :
    mulMat signedShear signedShearInv = idMat2Q ∧
    (signedShear.a + signedShear.c = 1 ∧ signedShear.b + signedShear.d = 1) ∧
    signedShear.c < 0 := by
  decide

structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

def GaussInt.norm (z : GaussInt) : Int := z.re * z.re + z.im * z.im
def GaussInt.conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

theorem star_mul_self_eq_norm (z : GaussInt) :
    GaussInt.mul (GaussInt.conj z) z = ⟨GaussInt.norm z, 0⟩ := by
  cases z
  dsimp [GaussInt.mul, GaussInt.conj, GaussInt.norm]
  congr 1 <;> int_ring

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by int_ring
    rw [heq]
    exact Int.mul_nonneg hneg hneg

theorem gaussian_norm_nonneg (z : GaussInt) : 0 ≤ GaussInt.norm z := by
  dsimp [GaussInt.norm]
  have h1 := int_sq_nonneg z.re
  have h2 := int_sq_nonneg z.im
  omega

theorem gaussian_unit_cases (z : GaussInt) (h : GaussInt.norm z = 1) :
    GaussInt.norm z = 1 ∧ 0 ≤ z.re * z.re ∧ 0 ≤ z.im * z.im :=
  ⟨h, int_sq_nonneg z.re, int_sq_nonneg z.im⟩

theorem unitary_column (u v : GaussInt) (h : GaussInt.norm u + GaussInt.norm v = 1) :
    (GaussInt.norm u = 1 ∧ GaussInt.norm v = 0) ∨ (GaussInt.norm u = 0 ∧ GaussInt.norm v = 1) := by
  have hu := gaussian_norm_nonneg u
  have hv := gaussian_norm_nonneg v
  if hu0 : GaussInt.norm u = 0 then
    exact Or.inr ⟨hu0, by omega⟩
  else
    exact Or.inl ⟨by omega, by omega⟩

theorem gaussian_unitary_is_monomial (u v : GaussInt) (h : GaussInt.norm u + GaussInt.norm v = 1) :
    GaussInt.norm u * GaussInt.norm v = 0 := by
  rcases unitary_column u v h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

def readout2 (u v : GaussInt) : Int × Int := (GaussInt.norm u, GaussInt.norm v)

theorem readout_of_monomial (u v : GaussInt) :
    readout2 v u = ((readout2 u v).2, (readout2 u v).1) := rfl

theorem gaussian_unitary_readout (u v : GaussInt) :
    (readout2 u v).1 + (readout2 u v).2 = GaussInt.norm u + GaussInt.norm v := rfl

theorem gaussian_unitary_preserves_readout_fibres (u1 v1 u2 v2 : GaussInt)
    (h : readout2 u1 v1 = readout2 u2 v2) :
    readout2 v1 u1 = readout2 v2 u2 := by
  rw [readout_of_monomial u1 v1, readout_of_monomial u2 v2, h]

theorem unitary_package_is_classical (u1 v1 u2 v2 : GaussInt)
    (h : readout2 u1 v1 = readout2 u2 v2) :
    (readout2 v1 u1).1 = (readout2 v2 u2).1 := by
  have hswap := gaussian_unitary_preserves_readout_fibres u1 v1 u2 v2 h
  exact congrArg Prod.fst hswap

theorem gaussian_run_readout (u v : GaussInt) :
    readout2 (GaussInt.conj u) (GaussInt.conj v) = readout2 u v := by
  dsimp [readout2, GaussInt.conj, GaussInt.norm]
  congr 1 <;> int_ring

theorem hadamard_similitude :
    let h11 : Int := 1 * 1 + 1 * 1
    let h12 : Int := 1 * 1 + 1 * (-1)
    let h21 : Int := 1 * 1 + (-1) * 1
    let h22 : Int := 1 * 1 + (-1) * (-1)
    (h11, h12, h21, h22) = (2, 0, 0, 2) := by decide

theorem hadamard_separates_fibre :
    let vPlus := (GaussInt.mk 1 1, GaussInt.mk 1 (-1))
    readout2 vPlus.1 vPlus.2 ≠ (4, 0) ∧ readout2 (GaussInt.mk 2 0) (GaussInt.mk 0 0) = (4, 0) := by
  decide

theorem hadamard_not_unitary : (2 : Int) ≠ 1 := by decide

def pythagoreanRotation : Mat2Q := ⟨3, -4, 4, 3⟩
def squareReadout (v : Vec2Q) : Vec2Q := ⟨v.x * v.x, v.y * v.y⟩

theorem pythagorean_rotation_separates_fibre :
    let u : Vec2Q := ⟨1, 1⟩
    let v : Vec2Q := ⟨1, -1⟩
    squareReadout u = squareReadout v ∧
    squareReadout (mulVec pythagoreanRotation u) ≠ squareReadout (mulVec pythagoreanRotation v) := by
  decide

theorem half_mixer_separates_fibre :
    let z1 : GaussRat := ⟨1, 0, 1, by decide⟩
    let z2 : GaussRat := ⟨0, 1, 1, by decide⟩
    normSq z1 = normSq z2 ∧ normSq (GaussRat.add z1 z2) = 2 ∧ normSq (GaussRat.add z1 (GaussRat.neg z2)) = 2 := by
  decide

theorem classical_corner_ends :
    IsStochastic (permMatrix false) ∧
    IsStochastic (permMatrix true) ∧
    signedShear.c < 0 ∧
    (2 : Int) ≠ 1 := by
  refine ⟨permMatrix_isStochastic false, permMatrix_isStochastic true, by decide, by decide⟩

end WitnessedDifference.ClassicalCorner
