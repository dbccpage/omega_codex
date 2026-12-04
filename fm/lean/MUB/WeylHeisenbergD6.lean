-- SPDX-License-Identifier: Apache-2.0 (Section 2 derivative of Invariant Systems Zenodo 20682233)
-- Copyright (c) 2026 Invariant Systems (Section 2 upstream source)

/-!
# Dimension-6 Weyl–Heisenberg Algebra over Z[zeta_6] and Z_6^2 Full-Line Cap = 3

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom declarations). AuthorityEffect: None.

This module combines two exact finite dimension-6 Weyl–Heisenberg formalizations:
1. Section 1 (ported cleanly from `fm/lean/MUB/Mub6WeylHeisenbergD6.lean` with
   compact `Fin 6 → Fin 6 → R` matrices and Lean 4.33.0 `if_pos`/`if_neg`
   proofs; historical copy preserved byte-identical): the clock `Z_6` and
   shift `X_6` operators over `Z[zeta_6]`, unitarity, commutation law
   `Z_6 X_6 = zeta_6 X_6 Z_6`, negative control `X_6 Z_6 ≠ zeta_6 Z_6 X_6`,
   and exact Hilbert–Schmidt orthogonality of all 36 operators `X_6^p Z_6^q`.
2. Section 2 (Apache-2.0 derivative of Noah Erlwein / Invariant Systems' Zenodo
   `20682233` `public-export/lean/Mub6Lemmas/{RookBound,IChingBoardCap}.lean`,
   `Copyright (c) 2026 Invariant Systems`, licensed under the Apache License,
   Version 2.0 per
   `experiments/mub_derivations/0_mub_invariant_systems/public-export/LICENSE`;
   also mirrored in `1_mub_omega_extension/public-export/`; historical deposits
   preserved byte-identical): the `Z_6^2` Weyl phase-space order census
   (24/8/3/1), 12 full lines, seam incidence `24·1 + 8·3 + 3·4 + 1·12 = 72`,
   certified factor-board line sets `z2z3_lines_certified`, `3 × 4` CRT
   bijection `lines_crt`, sharp 7-rook collision defect bound (`≥ 11`),
   zero-defect cap (`≤ 3`), exact almost-disjoint full-line cap `= 3`, and
   census of all 24 maximal triples.

Apache-2.0 §4(b) modification notice for Section 2: combined upstream
`Mub6Lemmas/RookBound.lean` and `Mub6Lemmas/IChingBoardCap.lean` into a single
section namespaced under `MUB.WeylHeisenbergD6` alongside Section 1's
`Z[zeta_6]` Weyl–Heisenberg algebra, renamed `smul` to `smul6`, and marked
internal dyadic sweep lemmas `private`.
-/

namespace MUB.WeylHeisenbergD6

-- ============================================================================
-- Section 1: Exact Dimension-6 Weyl–Heisenberg Algebra over Z[zeta_6]
-- ============================================================================

/-- Element `re + im * zeta_6` of `Z[zeta_6]` with `zeta_6^2 = zeta_6 - 1`. -/
structure R where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def rAdd (x y : R) : R := ⟨x.re + y.re, x.im + y.im⟩
def rSub (x y : R) : R := ⟨x.re - y.re, x.im - y.im⟩
def rMul (x y : R) : R :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩
def rConj (x : R) : R := ⟨x.re + x.im, -x.im⟩
def rZero : R := ⟨0, 0⟩
def rOne : R := ⟨1, 0⟩
def rNegOne : R := ⟨-1, 0⟩
def rSix : R := ⟨6, 0⟩
def w : R := ⟨0, 1⟩

def wpow : Nat → R
  | 0 => rOne
  | n + 1 => rMul w (wpow n)

theorem w_sq : rMul w w = rSub w rOne := by decide
theorem w_cube : wpow 3 = rNegOne := by decide
theorem w_six : wpow 6 = rOne := by decide
theorem conj_pair (a b : Int) : rConj ⟨a, b⟩ = ⟨a + b, -b⟩ := rfl

abbrev Mat := Fin 6 → Fin 6 → R

def dot6 (f : Fin 6 → R) : R :=
  rAdd (f 0) (rAdd (f 1) (rAdd (f 2) (rAdd (f 3) (rAdd (f 4) (f 5)))))

def mAdj (A : Mat) : Mat := fun i j => rConj (A j i)

def mMul (A B : Mat) : Mat :=
  fun i j => dot6 (fun k => rMul (A i k) (B k j))

def mScale (c : R) (A : Mat) : Mat :=
  fun i j => rMul c (A i j)

def mTr (A : Mat) : R := dot6 (fun i => A i i)

def mHs (A B : Mat) : R :=
  dot6 (fun i => dot6 (fun k => rMul (rConj (A k i)) (B k i)))

def eye : Mat := fun i j => if i = j then rOne else rZero

def shiftX : Mat := fun i j => if i.val = (j.val + 1) % 6 then rOne else rZero

def clockZ : Mat := fun i j => if i = j then wpow i.val else rZero

def mPow (A : Mat) : Nat → Mat
  | 0 => eye
  | n + 1 => mMul A (mPow A n)

def dispEntry (p q i j : Nat) : R :=
  if i = (j + p) % 6 then wpow (q * j) else rZero

def raw (p q r s : Fin 6) : R :=
  dot6 (fun i => dot6 (fun k =>
    rMul (rConj (dispEntry p.val q.val k.val i.val))
         (dispEntry r.val s.val k.val i.val)))

theorem shift_entry :
    ∀ i j : Fin 6, shiftX i j = if i.val = (j.val + 1) % 6 then rOne else rZero :=
  fun _ _ => rfl

theorem clock_entry :
    ∀ i j : Fin 6, clockZ i j = if i = j then wpow i.val else rZero :=
  fun _ _ => rfl

/-- Exact Weyl–Heisenberg commutation law `Z_6 X_6 = zeta_6 X_6 Z_6`. -/
theorem zx_eq : mMul clockZ shiftX = mScale w (mMul shiftX clockZ) := by
  funext i j
  revert i j
  decide

/-- Negative control: reversing the commutation order fails (`X_6 Z_6 ≠ zeta_6 Z_6 X_6`). -/
theorem xz_ne : mMul shiftX clockZ ≠ mScale w (mMul clockZ shiftX) := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  revert h10
  decide

/-- Unitarity of the shift operator `X_6^* X_6 = I_6` and `X_6 X_6^* = I_6`. -/
theorem unitary_shiftX :
    mMul (mAdj shiftX) shiftX = eye ∧ mMul shiftX (mAdj shiftX) = eye := by
  constructor <;> (funext i j; revert i j; decide)

/-- Unitarity of the clock operator `Z_6^* Z_6 = I_6` and `Z_6 Z_6^* = I_6`. -/
theorem unitary_clockZ :
    mMul (mAdj clockZ) clockZ = eye ∧ mMul clockZ (mAdj clockZ) = eye := by
  constructor <;> (funext i j; revert i j; decide)

theorem trace_eq_hs (A B : Mat) : mTr (mMul (mAdj A) B) = mHs A B := rfl

private theorem rAdd_zero_left (x : R) : rAdd rZero x = x := by
  rcases x with ⟨a, b⟩; simp [rAdd, rZero]

private theorem rAdd_zero_right (x : R) : rAdd x rZero = x := by
  rcases x with ⟨a, b⟩; simp [rAdd, rZero]

private theorem rMul_one_left (x : R) : rMul rOne x = x := by
  rcases x with ⟨a, b⟩; simp [rMul, rOne]

private theorem rMul_zero_left (x : R) : rMul rZero x = rZero := by
  rcases x with ⟨a, b⟩; simp [rMul, rZero]

private theorem rMul_zero_right (x : R) : rMul x rZero = rZero := by
  rcases x with ⟨a, b⟩; simp [rMul, rZero]

private theorem rConj_zero : rConj rZero = rZero := rfl

private theorem rMul_assoc (x y z : R) : rMul (rMul x y) z = rMul x (rMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [rMul, R.mk.injEq]
  constructor <;> grind

private theorem wpow_add (a b : Nat) : rMul (wpow a) (wpow b) = wpow (a + b) := by
  induction a with
  | zero => simp [wpow, rMul_one_left]
  | succ a ih =>
    change rMul (rMul w (wpow a)) (wpow b) = wpow (a + 1 + b)
    rw [rMul_assoc, ih]
    have hsum : a + 1 + b = a + b + 1 := by omega
    rw [hsum]
    rfl

private theorem rMul_bits (c d : Prop) [Decidable c] [Decidable d] :
    rMul (if c then rOne else rZero) (if d then rOne else rZero) =
      if c ∧ d then rOne else rZero := by
  by_cases hc : c <;> by_cases hd : d <;>
    simp [hc, hd, rMul_one_left, rMul_zero_left, rMul_zero_right]

private theorem dot6_zero : dot6 (fun _ : Fin 6 => rZero) = rZero := rfl

private theorem dot6_pick (t : Fin 6) (v : R) (f : Fin 6 → R)
    (h : ∀ k : Fin 6, f k = if k = t then v else rZero) : dot6 f = v := by
  unfold dot6
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  match t with
  | 0 => simp [h0, h1, h2, h3, h4, h5, rAdd_zero_right]
  | 1 => simp [h0, h1, h2, h3, h4, h5, rAdd_zero_left, rAdd_zero_right]
  | 2 => simp [h0, h1, h2, h3, h4, h5, rAdd_zero_left, rAdd_zero_right]
  | 3 => simp [h0, h1, h2, h3, h4, h5, rAdd_zero_left, rAdd_zero_right]
  | 4 => simp [h0, h1, h2, h3, h4, h5, rAdd_zero_left, rAdd_zero_right]
  | 5 => simp [h0, h1, h2, h3, h4, h5, rAdd_zero_left]

private def pred6 (i : Fin 6) : Fin 6 := ⟨(i.val + 5) % 6, Nat.mod_lt _ (by decide)⟩

private theorem add_mod_right (a b : Nat) : (a + b) % 6 = (a + b % 6) % 6 := by
  have h1 := Nat.add_mod a b 6
  have h2 := Nat.add_mod a (b % 6) 6
  rw [Nat.mod_mod] at h2
  rw [h1, h2]

private theorem shift_step_fin :
    ∀ i j k r : Fin 6,
      (i.val = (k.val + 1) % 6 ∧ k.val = (j.val + r.val) % 6) ↔
        (k = pred6 i ∧ i.val = (j.val + r.val + 1) % 6) := by
  decide

private theorem shift_step_n (i j k : Fin 6) (n : Nat) :
    (i.val = (k.val + 1) % 6 ∧ k.val = (j.val + n) % 6) ↔
      (k = pred6 i ∧ i.val = (j.val + (n + 1)) % 6) := by
  let r : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  have hcol : (j.val + n) % 6 = (j.val + r.val) % 6 := add_mod_right j.val n
  have hrow : (j.val + (n + 1)) % 6 = (j.val + r.val + 1) % 6 := by
    have h := add_mod_right (j.val + 1) n
    have happ : j.val + (n + 1) = j.val + 1 + n := by omega
    have happ2 : j.val + r.val + 1 = j.val + 1 + r.val := by omega
    rw [happ, h, happ2]
  rw [hcol, hrow]
  exact shift_step_fin i j k r

theorem shift_pow_entry (n : Nat) (i j : Fin 6) :
    mPow shiftX n i j = if i.val = (j.val + n) % 6 then rOne else rZero := by
  induction n generalizing i j with
  | zero =>
    unfold mPow eye
    by_cases h : i = j
    · simp [h, Nat.mod_eq_of_lt j.isLt]
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv, Nat.mod_eq_of_lt j.isLt]
  | succ n ih =>
    change dot6 (fun k => rMul (shiftX i k) (mPow shiftX n k j)) =
      if i.val = (j.val + (n + 1)) % 6 then rOne else rZero
    have hfun : ∀ k : Fin 6,
        rMul (shiftX i k) (mPow shiftX n k j) =
          if k = pred6 i ∧ i.val = (j.val + (n + 1)) % 6 then rOne else rZero := by
      intro k
      rw [shift_entry i k, ih k j, rMul_bits]
      by_cases hL : i.val = (k.val + 1) % 6 ∧ k.val = (j.val + n) % 6
      · have hR := (shift_step_n i j k n).mp hL
        rw [if_pos hL, if_pos hR]
      · have hR : ¬ (k = pred6 i ∧ i.val = (j.val + (n + 1)) % 6) :=
          fun h => hL ((shift_step_n i j k n).mpr h)
        rw [if_neg hL, if_neg hR]
    by_cases hc : i.val = (j.val + (n + 1)) % 6
    · have hf : ∀ k : Fin 6,
          rMul (shiftX i k) (mPow shiftX n k j) =
            if k = pred6 i then rOne else rZero := by
        intro k; rw [hfun k]; simp [hc]
      rw [dot6_pick (pred6 i) rOne _ hf, if_pos hc]
    · have hf : (fun k => rMul (shiftX i k) (mPow shiftX n k j)) = fun _ => rZero := by
        funext k; rw [hfun k]; simp [hc]
      rw [hf, dot6_zero, if_neg hc]

theorem clock_pow_entry (n : Nat) (i j : Fin 6) :
    mPow clockZ n i j = if i = j then wpow (n * i.val) else rZero := by
  induction n generalizing i j with
  | zero =>
    unfold mPow eye
    by_cases h : i = j <;> simp [h, wpow]
  | succ n ih =>
    change dot6 (fun k => rMul (clockZ i k) (mPow clockZ n k j)) =
      if i = j then wpow ((n + 1) * i.val) else rZero
    have hfun : ∀ k : Fin 6,
        rMul (clockZ i k) (mPow clockZ n k j) =
          if k = i ∧ i = j then wpow ((n + 1) * i.val) else rZero := by
      intro k
      rw [clock_entry i k, ih k j]
      by_cases hk : i = k
      · subst hk
        rw [if_pos rfl]
        by_cases hj : i = j
        · subst hj
          rw [if_pos rfl, wpow_add, if_pos ⟨rfl, rfl⟩]
          congr 1
          rw [Nat.succ_mul, Nat.add_comm]
        · have hn : ¬ (i = i ∧ i = j) := fun h => hj h.2
          rw [if_neg hj, rMul_zero_right, if_neg hn]
      · have hn : ¬ (k = i ∧ i = j) := fun h => hk h.1.symm
        rw [if_neg hk, rMul_zero_left, if_neg hn]
    by_cases hj : i = j
    · have hf : ∀ k : Fin 6,
          rMul (clockZ i k) (mPow clockZ n k j) =
            if k = i then wpow ((n + 1) * i.val) else rZero := by
        intro k; rw [hfun k]; simp [hj]
      rw [dot6_pick i (wpow ((n + 1) * i.val)) _ hf, if_pos hj]
    · have hf : (fun k => rMul (clockZ i k) (mPow clockZ n k j)) = fun _ => rZero := by
        funext k; rw [hfun k]; simp [hj]
      rw [hf, dot6_zero, if_neg hj]

theorem pow_entry (p q : Nat) (i j : Fin 6) :
    mMul (mPow shiftX p) (mPow clockZ q) i j = dispEntry p q i.val j.val := by
  change dot6 (fun k => rMul (mPow shiftX p i k) (mPow clockZ q k j)) =
    dispEntry p q i.val j.val
  let v : R := if i.val = (j.val + p) % 6 then wpow (q * j.val) else rZero
  have hf : ∀ k : Fin 6,
      rMul (mPow shiftX p i k) (mPow clockZ q k j) = if k = j then v else rZero := by
    intro k
    rw [shift_pow_entry p i k, clock_pow_entry q k j]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, if_pos rfl]
      by_cases hi : i.val = (k.val + p) % 6
      · simp [v, hi, rMul_one_left]
      · simp [v, hi, rMul_zero_left]
    · rw [if_neg hk, if_neg hk, rMul_zero_right]
  exact dot6_pick j v _ hf

private def slot (i : Fin 6) (p : Nat) : Fin 6 := ⟨(i.val + p) % 6, Nat.mod_lt _ (by decide)⟩

private theorem slot_eq_iff : ∀ i p r : Fin 6, slot i p.val = slot i r.val ↔ p = r := by decide

private theorem term_off (p q r s i k : Fin 6) (hp : p ≠ r) :
    rMul (rConj (dispEntry p.val q.val k.val i.val))
         (dispEntry r.val s.val k.val i.val) = rZero := by
  unfold dispEntry
  by_cases h1 : k.val = (i.val + p.val) % 6
  · by_cases h2 : k.val = (i.val + r.val) % 6
    · have hs : slot i p.val = slot i r.val := by
        apply Fin.ext; simp only [slot]; rw [← h1, h2]
      exact absurd ((slot_eq_iff i p r).mp hs) hp
    · rw [if_neg h2, rMul_zero_right]
  · rw [if_neg h1, rConj_zero, rMul_zero_left]

private theorem term_on (p q s i k : Fin 6) :
    rMul (rConj (dispEntry p.val q.val k.val i.val))
         (dispEntry p.val s.val k.val i.val) =
      if k = slot i p.val then
        rMul (rConj (wpow (q.val * i.val))) (wpow (s.val * i.val))
      else rZero := by
  unfold dispEntry
  by_cases hk : k.val = (i.val + p.val) % 6
  · have he : k = slot i p.val := Fin.ext hk
    simp only [he, slot, ite_true]
  · have he : k ≠ slot i p.val := fun h => hk (congrArg Fin.val h)
    simp only [hk, he, ite_false, rConj_zero, rMul_zero_left]

private theorem inner_at (p q r s i : Fin 6) :
    dot6 (fun k => rMul (rConj (dispEntry p.val q.val k.val i.val))
         (dispEntry r.val s.val k.val i.val)) =
      if p = r then rMul (rConj (wpow (q.val * i.val))) (wpow (s.val * i.val)) else rZero := by
  by_cases hp : p = r
  · subst hp
    rw [if_pos rfl]
    exact dot6_pick (slot i p.val) _ _ (term_on p q s i)
  · have hf : (fun k : Fin 6 => rMul (rConj (dispEntry p.val q.val k.val i.val))
        (dispEntry r.val s.val k.val i.val)) = fun _ => rZero := by
      funext k; exact term_off p q r s i k hp
    rw [hf, dot6_zero, if_neg hp]

theorem sum_phase_diag : ∀ q : Fin 6,
    dot6 (fun i => rMul (rConj (wpow (q.val * i.val))) (wpow (q.val * i.val))) = rSix := by
  decide

theorem sum_phase_off : ∀ q s : Fin 6, q ≠ s →
    dot6 (fun i => rMul (rConj (wpow (q.val * i.val))) (wpow (s.val * i.val))) = rZero := by
  decide

/-- Hilbert–Schmidt orthogonality of all 36 dimension-6 Weyl–Heisenberg operators:
`Tr((X_6^p Z_6^q)^* (X_6^r Z_6^s)) = 6 * delta_{p, r} * delta_{q, s}`. -/
theorem hs_orth (p q r s : Fin 6) :
    mTr (mMul (mAdj (mMul (mPow shiftX p.val) (mPow clockZ q.val)))
              (mMul (mPow shiftX r.val) (mPow clockZ s.val))) =
      if p = r ∧ q = s then rSix else rZero := by
  rw [trace_eq_hs]
  have hraw :
      mHs (mMul (mPow shiftX p.val) (mPow clockZ q.val))
          (mMul (mPow shiftX r.val) (mPow clockZ s.val)) = raw p q r s := by
    unfold mHs raw
    apply congrArg dot6; funext i
    apply congrArg dot6; funext k
    rw [pow_entry p.val q.val k i, pow_entry r.val s.val k i]
  rw [hraw]
  unfold raw
  have hstep :
      dot6 (fun i => dot6 (fun k =>
        rMul (rConj (dispEntry p.val q.val k.val i.val))
             (dispEntry r.val s.val k.val i.val))) =
        dot6 (fun i => if p = r then
          rMul (rConj (wpow (q.val * i.val))) (wpow (s.val * i.val)) else rZero) := by
    apply congrArg dot6; funext i; exact inner_at p q r s i
  rw [hstep]
  by_cases hp : p = r
  · subst hp
    by_cases hq : q = s
    · subst hq
      simpa using sum_phase_diag q
    · simpa [hq] using sum_phase_off q s hq
  · have hfn :
        (fun i : Fin 6 => if p = r then
          rMul (rConj (wpow (q.val * i.val))) (wpow (s.val * i.val)) else rZero) =
          fun _ => rZero := by
      funext i; simp [hp]
    rw [hfn, dot6_zero]
    simp [hp]

-- ============================================================================
-- Section 2: Z_6^2 Weyl Phase-Space Full-Line Cap = 3 & 3x4 CRT Rook Bound
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Invariant Systems
-- Apache-2.0 §4(b) modification notice: derived from Noah Erlwein / Invariant
-- Systems' Zenodo 20682233 `public-export/lean/Mub6Lemmas/{RookBound,IChingBoardCap}.lean`
-- (license text in `experiments/mub_derivations/0_mub_invariant_systems/public-export/LICENSE`),
-- modified by namespacing under `MUB.WeylHeisenbergD6` alongside Section 1's
-- `Z[zeta_6]` algebra, renaming `smul` to `smul6`, and marking internal sweep
-- witnesses `private`.
-- ============================================================================

def rows : Nat := 3
def cols : Nat := 4

def choose2 (k : Nat) : Nat := k * (k - 1) / 2

def popcount (mask : Nat) : Nat :=
  ((List.range (rows * cols)).filter fun i => Nat.testBit mask i).length

def rowCount (mask r : Nat) : Nat :=
  ((List.range cols).filter fun c => Nat.testBit mask (r * cols + c)).length

def colCount (mask c : Nat) : Nat :=
  ((List.range rows).filter fun r => Nat.testBit mask (r * cols + c)).length

def defect (mask : Nat) : Nat :=
  1 * ((List.range rows).foldl (fun a r => a + choose2 (rowCount mask r)) 0)
  + 2 * ((List.range cols).foldl (fun a c => a + choose2 (colCount mask c)) 0)

/-- Balanced dyadic sweep deciding `check` on `[lo, lo + 2^d)`. -/
def sweepD (check : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => check lo
  | d + 1, lo => sweepD check d lo && sweepD check d (lo + 2 ^ d)

theorem sweepD_sound (check : Nat → Bool) :
    ∀ d lo, sweepD check d lo = true → ∀ r < 2 ^ d, check (lo + r) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h r hr
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr
    subst hr0
    simpa [sweepD] using h
  | succ d ih =>
    intro lo h r hr
    rw [sweepD, Bool.and_eq_true] at h
    by_cases hcase : r < 2 ^ d
    · exact ih lo h.left r hcase
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      have hr' : r - 2 ^ d < 2 ^ d := by omega
      have hsub := ih (lo + 2 ^ d) h.right (r - 2 ^ d) hr'
      have harith : lo + 2 ^ d + (r - 2 ^ d) = lo + r := by omega
      simpa [harith] using hsub

def checkEleven (mask : Nat) : Bool :=
  popcount mask != 7 || Nat.ble 11 (defect mask)

def checkCap (mask : Nat) : Bool :=
  defect mask != 0 || Nat.ble (popcount mask) 3

private theorem sweep_eleven : sweepD checkEleven 12 0 = true := by decide +kernel
private theorem sweep_cap : sweepD checkCap 12 0 = true := by decide +kernel

/-- Every 7-rook placement on the `3 × 4` CRT board has weighted collision defect `≥ 11`
(crediting Noah Erlwein, `Mub6Lemmas/RookBound.lean`). -/
theorem seven_rooks_defect_at_least_eleven :
    ∀ mask < 4096, popcount mask = 7 → 11 ≤ defect mask := by
  intro mask hmask hpop
  have h := sweepD_sound checkEleven 12 0 sweep_eleven mask (by simpa using hmask)
  simp only [Nat.zero_add, checkEleven] at h
  rcases Bool.or_eq_true_iff.mp h with hne | hble
  · exact absurd hpop (by simpa using hne)
  · exact Nat.le_of_ble_eq_true hble

theorem witness_attains_eleven :
    popcount 0b011010010111 = 7 ∧ defect 0b011010010111 = 11 := by decide

/-- Zero collision defect on the `3 × 4` CRT board caps at `≤ 3` classes
(crediting Noah Erlwein, `Mub6Lemmas/RookBound.lean`). -/
theorem zero_defect_caps_at_three :
    ∀ mask < 4096, defect mask = 0 → popcount mask ≤ 3 := by
  intro mask hmask hzero
  have h := sweepD_sound checkCap 12 0 sweep_cap mask (by simpa using hmask)
  simp only [Nat.zero_add, checkCap] at h
  rcases Bool.or_eq_true_iff.mp h with hne | hble
  · exact absurd hzero (by simpa using hne)
  · exact Nat.le_of_ble_eq_true hble

theorem diagonal_attains_three :
    popcount 0b10000100001 = 3 ∧ defect 0b10000100001 = 0 := by decide

def px (p : Nat) : Nat := p / 6
def pz (p : Nat) : Nat := p % 6

def smul6 (t p : Nat) : Nat := 6 * ((t * px p) % 6) + ((t * pz p) % 6)

def orderOf (p : Nat) : Nat :=
  (((List.range 6).map (· + 1)).filter fun n => smul6 n p == 0).headD 0

def points : List Nat := List.range 36

/-- Order census of `Z_6^2`: 24 order-6, 8 order-3, 3 order-2, and 1 origin
(crediting Noah Erlwein, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem order6_count :
    ((points.filter fun p => orderOf p == 6).length = 24) ∧
    ((points.filter fun p => orderOf p == 3).length = 8) ∧
    ((points.filter fun p => orderOf p == 2).length = 3) ∧
    ((points.filter fun p => orderOf p == 1).length = 1) := by decide

def lineMask (g : Nat) : Nat :=
  (List.range 6).foldl (fun m t => m ||| (1 <<< smul6 t g)) 0

def gens : List Nat := [1, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 20]

def lineMasks : List Nat :=
  [63, 1090785345, 34630287489, 17247305985, 8608813569, 4563682305,
   2216757249, 604053513, 151031817, 302137353, 11010069, 5505045]

theorem lineMasks_eq : lineMasks = gens.map lineMask := by decide

def maskCard (m : Nat) : Nat :=
  ((List.range 36).filter fun p => Nat.testBit m p).length

/-- Exact census of the 12 full cyclic lines in `Z_6^2`
(crediting Noah Erlwein, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem lines_count :
    gens.length = 12 ∧
    (gens.all fun g => orderOf g == 6) ∧
    (gens.all fun g =>
      ((points.filter fun p =>
        Nat.testBit (lineMask g) p && orderOf p == 6).headD 99) == g) ∧
    (lineMasks.all fun m => maskCard m == 6) ∧
    lineMasks.Pairwise (· ≠ ·) ∧
    (points.all fun p => orderOf p != 6 || lineMasks.contains (lineMask p)) := by decide

def linesThrough (p : Nat) : Nat :=
  (lineMasks.filter fun m => Nat.testBit m p).length

/-- Seam incidence on `Z_6^2`: order-6 points lie on 1 line, order-3 on 3,
order-2 on 4, and the origin on 12 (`24·1 + 8·3 + 3·4 + 1·12 = 72`)
(crediting Noah Erlwein, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem seam_incidence :
    (points.all fun p =>
      (orderOf p != 6 || linesThrough p == 1) &&
      (orderOf p != 3 || linesThrough p == 3) &&
      (orderOf p != 2 || linesThrough p == 4) &&
      (p != 0 || linesThrough p == 12)) ∧
    24 * 1 + 8 * 3 + 3 * 4 + 1 * 12 = 72 := by decide

def almostDisjoint (i j : Nat) : Bool :=
  (lineMasks.getD i 0) &&& (lineMasks.getD j 0) == 1

def selected (mask : Nat) : List Nat :=
  (List.range 12).filter fun i => Nat.testBit mask i

def allPairsAD : List Nat → Bool
  | [] => true
  | i :: rest => rest.all (almostDisjoint i) && allPairsAD rest

def checkNoFour (mask : Nat) : Bool :=
  (selected mask).length != 4 || !allPairsAD (selected mask)

private theorem sweep_no_four : sweepD checkNoFour 12 0 = true := by decide +kernel

/-- Exact `Z_6^2` full-line cap `= 3`: no 4 full lines are pairwise almost-disjoint,
while the lines of `(0, 1), (1, 0), (1, 1)` attain 3
(crediting Noah Erlwein, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem cap_three :
    (∀ mask < 4096, (selected mask).length = 4 → allPairsAD (selected mask) = false) ∧
    allPairsAD [0, 1, 2] = true := by
  refine ⟨?_, by decide⟩
  intro mask hmask hlen
  have h := sweepD_sound checkNoFour 12 0 sweep_no_four mask (by simpa using hmask)
  simp only [Nat.zero_add, checkNoFour] at h
  rcases Bool.or_eq_true_iff.mp h with hne | hnot
  · exact absurd hlen (by simpa using hne)
  · simpa using hnot

def adTriples : List Nat :=
  [7, 13, 25, 49, 67, 97, 134, 176, 268, 352, 536, 578,
   1154, 1184, 1288, 1312, 1538, 1544, 2180, 2192, 2308, 2368, 2576, 2624]

def checkTriples (mask : Nat) : Bool :=
  ((selected mask).length == 3 && allPairsAD (selected mask)) == adTriples.contains mask

private theorem sweep_triples : sweepD checkTriples 12 0 = true := by decide +kernel

/-- Complete census of the 24 maximal pairwise almost-disjoint full-line triples
(crediting Noah Erlwein, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem maximal_triples_count :
    adTriples.length = 24 ∧
    adTriples.Pairwise (· ≠ ·) ∧
    (adTriples.all fun m => (selected m).length == 3 && allPairsAD (selected m)) ∧
    (∀ mask < 4096, (selected mask).length = 3 →
      allPairsAD (selected mask) = true → adTriples.contains mask = true) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro mask hmask h3 had
  have h := sweepD_sound checkTriples 12 0 sweep_triples mask (by simpa using hmask)
  simp only [Nat.zero_add, checkTriples, beq_iff_eq] at h
  rw [← h, Bool.and_eq_true]
  exact ⟨by simp [h3], had⟩

def projZ2 (m : Nat) : Nat :=
  (List.range 36).foldl
    (fun a p => if Nat.testBit m p
      then a ||| (1 <<< (2 * (px p % 2) + pz p % 2)) else a) 0

def projZ3 (m : Nat) : Nat :=
  (List.range 36).foldl
    (fun a p => if Nat.testBit m p
      then a ||| (1 <<< (3 * (px p % 3) + pz p % 3)) else a) 0

/-- Orbit mask of `g` on the `Z_2^2` board (codes `2*x + z`, `x, z < 2`). -/
def lineMask2 (g : Nat) : Nat :=
  (List.range 2).foldl
    (fun m t => m ||| (1 <<< (2 * ((t * (g / 2)) % 2) + (t * (g % 2)) % 2))) 0

/-- Orbit mask of `g` on the `Z_3^2` board (codes `3*x + z`, `x, z < 3`). -/
def lineMask3 (g : Nat) : Nat :=
  (List.range 3).foldl
    (fun m t => m ||| (1 <<< (3 * ((t * (g / 3)) % 3) + (t * (g % 3)) % 3))) 0

/-- The 3 full lines of `Z_2^2`: `⟨(0,1)⟩`, `⟨(1,0)⟩`, `⟨(1,1)⟩`. -/
def z2Lines : List Nat := [3, 5, 9]

/-- The 4 full lines of `Z_3^2`: `⟨(0,1)⟩`, `⟨(1,0)⟩`, `⟨(1,1)⟩`, `⟨(1,2)⟩`. -/
def z3Lines : List Nat := [7, 73, 273, 161]

/-- Certification that `z2Lines` and `z3Lines` are exactly the complete orbit-mask
line sets of `Z_2^2` and `Z_3^2`
(crediting Noah Erlwein / Invariant Systems, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem z2z3_lines_certified :
    z2Lines = [lineMask2 1, lineMask2 2, lineMask2 3] ∧
    z3Lines = [lineMask3 1, lineMask3 3, lineMask3 4, lineMask3 5] ∧
    ((List.range 4).all fun g => g == 0 || z2Lines.contains (lineMask2 g)) ∧
    ((List.range 9).all fun g => g == 0 || z3Lines.contains (lineMask3 g)) := by
  decide

/-- CRT bijection between the 12 full lines of `Z_6^2` and the `3 × 4` product
of `Z_2^2`-lines and `Z_3^2`-lines, preserving almost-disjointness
(crediting Noah Erlwein / Invariant Systems, `Mub6Lemmas/IChingBoardCap.lean`). -/
theorem lines_crt :
    (lineMasks.all fun m => z2Lines.contains (projZ2 m) && z3Lines.contains (projZ3 m)) ∧
    (lineMasks.map fun m => (projZ2 m, projZ3 m)).Pairwise (· ≠ ·) ∧
    ((List.range 12).all fun i => (List.range 12).all fun j =>
      almostDisjoint i j ==
        (projZ2 (lineMasks.getD i 0) != projZ2 (lineMasks.getD j 0) &&
         projZ3 (lineMasks.getD i 0) != projZ3 (lineMasks.getD j 0))) := by decide

end MUB.WeylHeisenbergD6
