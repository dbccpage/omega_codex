/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/AmplitudeBridge.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# AmplitudeBridge: From integer cochains to two-path amplitudes without Born commitment
Pure Lean 4 core formalization (0 Mathlib, zero placeholders, 0 Classical.choice)
-/

namespace WitnessedDifference.AmplitudeBridge

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]); try omega))

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hp : 1 * 1 ≤ a * b := Int.mul_le_mul ha hb (by decide) (by omega)
  omega

theorem int_eq_of_pos_mul_eq {c x y : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  if hxy : x = y then exact hxy
  else if hgt : y < x then
    have hp : 1 * 1 ≤ (x - y) * c := Int.mul_le_mul (by omega) hc (by decide) (by omega)
    have hd : (x - y) * c = x * c - y * c := by int_ring
    omega
  else
    have hp : 1 * 1 ≤ (y - x) * c := Int.mul_le_mul (by omega) hc (by decide) (by omega)
    have hd : (y - x) * c = y * c - x * c := by int_ring
    omega

/-- Denominator-aware Gaussian rationals `(re + i * im) / den` with `0 < den`. -/
structure GaussRat where
  re : Int
  im : Int
  den : Int := 1
  den_pos : 0 < den := by decide
deriving DecidableEq, Repr

namespace GaussRat

@[ext] theorem ext {z w : GaussRat} (hre : z.re = w.re) (him : z.im = w.im)
    (hden : z.den = w.den := by first | rfl | omega) : z = w := by
  cases z; cases w; cases hre; cases him; cases hden; rfl

def zero : GaussRat := ⟨0, 0, 1, by decide⟩
def one : GaussRat := ⟨1, 0, 1, by decide⟩
def I : GaussRat := ⟨0, 1, 1, by decide⟩

instance : Zero GaussRat := ⟨zero⟩
instance : One GaussRat := ⟨one⟩

def add (z w : GaussRat) : GaussRat :=
  ⟨z.re * w.den + w.re * z.den, z.im * w.den + w.im * z.den,
   z.den * w.den, int_mul_pos z.den_pos w.den_pos⟩

def neg (z : GaussRat) : GaussRat := ⟨-z.re, -z.im, z.den, z.den_pos⟩

def sub (z w : GaussRat) : GaussRat :=
  ⟨z.re * w.den - w.re * z.den, z.im * w.den - w.im * z.den,
   z.den * w.den, int_mul_pos z.den_pos w.den_pos⟩

def mul (z w : GaussRat) : GaussRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re,
   z.den * w.den, int_mul_pos z.den_pos w.den_pos⟩

def conj (z : GaussRat) : GaussRat := ⟨z.re, -z.im, z.den, z.den_pos⟩
def normSq (z : GaussRat) : Int := z.re * z.re + z.im * z.im
def denSq (z : GaussRat) : Int := z.den * z.den

instance : Add GaussRat := ⟨add⟩
instance : Neg GaussRat := ⟨neg⟩
instance : Sub GaussRat := ⟨sub⟩
instance : Mul GaussRat := ⟨mul⟩

def star (z : GaussRat) : GaussRat := conj z

/-- Exact rational equality in `ℚ(i)`. -/
def eqRat (z w : GaussRat) : Prop :=
  z.re * w.den = w.re * z.den ∧ z.im * w.den = w.im * z.den

theorem eqRat_refl (z : GaussRat) : eqRat z z := ⟨rfl, rfl⟩

theorem eqRat_symm {z w : GaussRat} (h : eqRat z w) : eqRat w z := ⟨h.1.symm, h.2.symm⟩

theorem eqRat_trans {x y z : GaussRat} (hxy : eqRat x y) (hyz : eqRat y z) : eqRat x z := by
  rcases hxy with ⟨hre1, him1⟩
  rcases hyz with ⟨hre2, him2⟩
  constructor
  · have h : (x.re * z.den) * y.den = (z.re * x.den) * y.den := by
      calc (x.re * z.den) * y.den = (x.re * y.den) * z.den := by int_ring
        _ = (y.re * x.den) * z.den := by rw [hre1]
        _ = (y.re * z.den) * x.den := by int_ring
        _ = (z.re * y.den) * x.den := by rw [hre2]
        _ = (z.re * x.den) * y.den := by int_ring
    exact int_eq_of_pos_mul_eq y.den_pos h
  · have h : (x.im * z.den) * y.den = (z.im * x.den) * y.den := by
      calc (x.im * z.den) * y.den = (x.im * y.den) * z.den := by int_ring
        _ = (y.im * x.den) * z.den := by rw [him1]
        _ = (y.im * z.den) * x.den := by int_ring
        _ = (z.im * y.den) * x.den := by rw [him2]
        _ = (z.im * x.den) * y.den := by int_ring
    exact int_eq_of_pos_mul_eq y.den_pos h

theorem eqRat_mul {z1 z2 w1 w2 : GaussRat} (hz : eqRat z1 z2) (hw : eqRat w1 w2) :
    eqRat (z1 * w1) (z2 * w2) := by
  rcases hz with ⟨hzr, hzi⟩
  rcases hw with ⟨hwr, hwi⟩
  constructor
  · change (z1.re * w1.re - z1.im * w1.im) * (z2.den * w2.den) =
           (z2.re * w2.re - z2.im * w2.im) * (z1.den * w1.den)
    calc (z1.re * w1.re - z1.im * w1.im) * (z2.den * w2.den)
      _ = (z1.re * z2.den) * (w1.re * w2.den) - (z1.im * z2.den) * (w1.im * w2.den) := by int_ring
      _ = (z2.re * z1.den) * (w2.re * w1.den) - (z2.im * z1.den) * (w2.im * w1.den) := by rw [hzr, hwr, hzi, hwi]
      _ = (z2.re * w2.re - z2.im * w2.im) * (z1.den * w1.den) := by int_ring
  · change (z1.re * w1.im + z1.im * w1.re) * (z2.den * w2.den) =
           (z2.re * w2.im + z2.im * w2.re) * (z1.den * w1.den)
    calc (z1.re * w1.im + z1.im * w1.re) * (z2.den * w2.den)
      _ = (z1.re * z2.den) * (w1.im * w2.den) + (z1.im * z2.den) * (w1.re * w2.den) := by int_ring
      _ = (z2.re * z1.den) * (w2.im * w1.den) + (z2.im * z1.den) * (w2.re * w1.den) := by rw [hzr, hwi, hzi, hwr]
      _ = (z2.re * w2.im + z2.im * w2.re) * (z1.den * w1.den) := by int_ring

theorem eqRat_star {z w : GaussRat} (h : eqRat z w) : eqRat (star z) (star w) := by
  rcases h with ⟨hr, hi⟩
  refine ⟨hr, ?_⟩
  change (-z.im) * w.den = (-w.im) * z.den
  calc (-z.im) * w.den = -(z.im * w.den) := by int_ring
    _ = -(w.im * z.den) := by rw [hi]
    _ = (-w.im) * z.den := by int_ring

theorem normSq_mul (z w : GaussRat) : normSq (z * w) = normSq z * normSq w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  int_ring

theorem denSq_mul (z w : GaussRat) : denSq (z * w) = denSq z * denSq w := by
  change (z.den * w.den) * (z.den * w.den) = (z.den * z.den) * (w.den * w.den)
  int_ring

theorem star_mul_self (z : GaussRat) :
    star z * z = ⟨normSq z, 0, denSq z, int_mul_pos z.den_pos z.den_pos⟩ := by
  ext
  · change z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im
    int_ring
  · change z.re * z.im + (-z.im) * z.re = 0
    int_ring
  · rfl

theorem mul_one (z : GaussRat) : z * 1 = z := by
  ext
  · change z.re * 1 - z.im * 0 = z.re; int_ring
  · change z.re * 0 + z.im * 1 = z.im; int_ring
  · change z.den * 1 = z.den; int_ring

theorem one_mul (z : GaussRat) : 1 * z = z := by
  ext
  · change 1 * z.re - 0 * z.im = z.re; int_ring
  · change 1 * z.im + 0 * z.re = z.im; int_ring
  · change 1 * z.den = z.den; int_ring

theorem mul_assoc (a b c : GaussRat) : (a * b) * c = a * (b * c) := by
  ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    int_ring
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    int_ring
  · change (a.den * b.den) * c.den = a.den * (b.den * c.den)
    int_ring

theorem mul_comm (a b : GaussRat) : a * b = b * a := by
  ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; int_ring
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; int_ring
  · change a.den * b.den = b.den * a.den; int_ring

theorem star_mul (z w : GaussRat) : star (z * w) = star w * star z := by
  ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - (-w.im) * (-z.im); int_ring
  · change -(z.re * w.im + z.im * w.re) = w.re * (-z.im) + (-w.im) * z.re; int_ring
  · change z.den * w.den = w.den * z.den; int_ring

/-- Unit-norm phase in `ℚ(i)`: `|z|² = (re² + im²) / den² = 1`. -/
def isPhase (g : GaussRat) : Prop := normSq g = denSq g

theorem isPhase_one : isPhase 1 := rfl

theorem isPhase_star {g : GaussRat} (hg : isPhase g) : isPhase (star g) := by
  unfold isPhase normSq denSq at *
  change g.re * g.re + (-g.im) * (-g.im) = g.den * g.den
  have h : (-g.im) * (-g.im) = g.im * g.im := by int_ring
  rw [h]
  exact hg

theorem isPhase_mul {z w : GaussRat} (hz : isPhase z) (hw : isPhase w) : isPhase (z * w) := by
  unfold isPhase at *
  rw [normSq_mul, denSq_mul, hz, hw]

theorem isPhase_iff {g : GaussRat} : eqRat (star g * g) 1 ↔ isPhase g := by
  constructor
  · rintro ⟨hre, _⟩
    change (g.re * g.re - (-g.im) * g.im) * 1 = 1 * (g.den * g.den) at hre
    unfold isPhase normSq denSq
    calc g.re * g.re + g.im * g.im = (g.re * g.re - (-g.im) * g.im) * 1 := by int_ring
      _ = 1 * (g.den * g.den) := hre
      _ = g.den * g.den := by int_ring
  · intro h
    unfold isPhase normSq denSq at h
    constructor
    · change (g.re * g.re - (-g.im) * g.im) * 1 = 1 * (g.den * g.den)
      calc (g.re * g.re - (-g.im) * g.im) * 1 = g.re * g.re + g.im * g.im := by int_ring
        _ = g.den * g.den := h
        _ = 1 * (g.den * g.den) := by int_ring
    · change (g.re * g.im + (-g.im) * g.re) * 1 = 0 * (g.den * g.den)
      int_ring

theorem mul_star_self_eqRat_one {g : GaussRat} (hg : isPhase g) : eqRat (g * star g) 1 := by
  rw [mul_comm]
  exact isPhase_iff.mpr hg

def npow (z : GaussRat) : Nat → GaussRat
  | 0 => 1
  | n + 1 => z * npow z n

def zpow (z : GaussRat) : Int → GaussRat
  | Int.ofNat n => npow z n
  | Int.negSucc n => npow (star z) (n + 1)

theorem npow_isPhase {z : GaussRat} (hz : isPhase z) (n : Nat) : isPhase (npow z n) := by
  induction n with
  | zero => exact isPhase_one
  | succ k ih => exact isPhase_mul hz ih

theorem zpow_isPhase {z : GaussRat} (hz : isPhase z) (n : Int) : isPhase (zpow z n) := by
  cases n with
  | ofNat m => exact npow_isPhase hz m
  | negSucc m => exact npow_isPhase (isPhase_star hz) (m + 1)

theorem zpow_step {z : GaussRat} (hz : isPhase z) (n : Int) : eqRat (zpow z (n + 1)) (z * zpow z n) := by
  cases n with
  | ofNat k => exact eqRat_refl _
  | negSucc m =>
    cases m with
    | zero =>
      change eqRat 1 (z * (star z * 1))
      rw [mul_one]
      exact eqRat_symm (mul_star_self_eqRat_one hz)
    | succ k =>
      have hsub : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      rw [hsub]
      change eqRat (npow (star z) (k + 1)) (z * (star z * npow (star z) (k + 1)))
      rw [← mul_assoc]
      have h1 := eqRat_mul (mul_star_self_eqRat_one hz) (eqRat_refl (npow (star z) (k + 1)))
      rw [one_mul] at h1
      exact eqRat_symm h1

theorem zpow_pred {z : GaussRat} (hz : isPhase z) (n : Int) : eqRat (zpow z (n - 1)) (star z * zpow z n) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero =>
      change eqRat (star z * 1) (star z * 1)
      exact eqRat_refl _
    | succ k =>
      have hsub : (Int.ofNat (k + 1) : Int) - 1 = Int.ofNat k := by
        change ((k : Int) + 1) - 1 = (k : Int); omega
      rw [hsub]
      change eqRat (npow z k) (star z * (z * npow z k))
      rw [← mul_assoc]
      have h1 := eqRat_mul (isPhase_iff.mpr hz) (eqRat_refl (npow z k))
      rw [one_mul] at h1
      exact eqRat_symm h1
  | negSucc k => exact eqRat_refl _

theorem zpow_add_ofNat {z : GaussRat} (hz : isPhase z) (m : Nat) (n : Int) :
    eqRat (zpow z (Int.ofNat m + n)) (npow z m * zpow z n) := by
  induction m with
  | zero =>
    have h0 : (Int.ofNat 0 : Int) + n = n := Int.zero_add n
    rw [h0]
    change eqRat (zpow z n) (1 * zpow z n)
    rw [one_mul]
    exact eqRat_refl _
  | succ k ih =>
    have hm : (Int.ofNat (k + 1) : Int) + n = (Int.ofNat k + n) + 1 := by
      change ((k : Int) + 1) + n = ((k : Int) + n) + 1; omega
    rw [hm]
    have hstep := zpow_step hz (Int.ofNat k + n)
    have hih := eqRat_mul (eqRat_refl z) ih
    change eqRat (zpow z (Int.ofNat k + n + 1)) ((z * npow z k) * zpow z n)
    rw [mul_assoc]
    exact eqRat_trans hstep hih

theorem zpow_add_negSucc {z : GaussRat} (hz : isPhase z) (m : Nat) (n : Int) :
    eqRat (zpow z (Int.negSucc m + n)) (npow (star z) (m + 1) * zpow z n) := by
  induction m with
  | zero =>
    have hm : Int.negSucc 0 + n = n - 1 := by omega
    rw [hm]
    change eqRat (zpow z (n - 1)) ((star z * 1) * zpow z n)
    rw [mul_one]
    exact zpow_pred hz n
  | succ k ih =>
    have hm : Int.negSucc (k + 1) + n = (Int.negSucc k + n) - 1 := by omega
    rw [hm]
    have hpred := zpow_pred hz (Int.negSucc k + n)
    have hih := eqRat_mul (eqRat_refl (star z)) ih
    change eqRat (zpow z (Int.negSucc k + n - 1)) ((star z * npow (star z) (k + 1)) * zpow z n)
    rw [mul_assoc]
    exact eqRat_trans hpred hih

theorem zpow_add {z : GaussRat} (hz : isPhase z) (m n : Int) :
    eqRat (zpow z (m + n)) (zpow z m * zpow z n) := by
  cases m with
  | ofNat k => exact zpow_add_ofNat hz k n
  | negSucc k => exact zpow_add_negSucc hz k n

end GaussRat

open GaussRat

abbrev G := GaussRat
abbrev N (z : G) : Int := normSq z

def quadReadout (z1 z2 : G) : G :=
  ⟨normSq (z1 + z2), 0, denSq (z1 + z2), int_mul_pos (z1 + z2).den_pos (z1 + z2).den_pos⟩

def quarticReadout (z1 z2 : G) : G :=
  quadReadout z1 z2 * quadReadout z1 z2

theorem quadReadout_phaseBlind (g z1 z2 : G) (hg : isPhase g) :
    eqRat (quadReadout (g * z1) (g * z2)) (quadReadout z1 z2) := by
  unfold quadReadout
  have hre : (g * z1 + g * z2).re = g.den * (g * (z1 + z2)).re := by
    change (g.re * z1.re - g.im * z1.im) * (g.den * z2.den) +
           (g.re * z2.re - g.im * z2.im) * (g.den * z1.den) =
           g.den * (g.re * (z1.re * z2.den + z2.re * z1.den) -
                    g.im * (z1.im * z2.den + z2.im * z1.den))
    int_ring
  have him : (g * z1 + g * z2).im = g.den * (g * (z1 + z2)).im := by
    change (g.re * z1.im + g.im * z1.re) * (g.den * z2.den) +
           (g.re * z2.im + g.im * z2.re) * (g.den * z1.den) =
           g.den * (g.re * (z1.im * z2.den + z2.im * z1.den) +
                    g.im * (z1.re * z2.den + z2.re * z1.den))
    int_ring
  have hden : (g * z1 + g * z2).den = g.den * (g * (z1 + z2)).den := by
    change (g.den * z1.den) * (g.den * z2.den) = g.den * (g.den * (z1.den * z2.den))
    int_ring
  have hnorm : normSq (g * z1 + g * z2) = denSq g * normSq (g * (z1 + z2)) := by
    unfold normSq denSq
    rw [hre, him]
    int_ring
  have hdenSq : denSq (g * z1 + g * z2) = denSq g * denSq (g * (z1 + z2)) := by
    unfold denSq
    rw [hden]
    int_ring
  have hg' : normSq g = denSq g := hg
  constructor
  · change normSq (g * z1 + g * z2) * denSq (z1 + z2) =
           normSq (z1 + z2) * denSq (g * z1 + g * z2)
    rw [hnorm, hdenSq, normSq_mul, denSq_mul, hg']
    int_ring
  · change 0 * denSq (z1 + z2) = 0 * denSq (g * z1 + g * z2)
    int_ring

theorem quarticReadout_phaseBlind (g z1 z2 : G) (hg : isPhase g) :
    eqRat (quarticReadout (g * z1) (g * z2)) (quarticReadout z1 z2) := by
  have hq := quadReadout_phaseBlind g z1 z2 hg
  exact eqRat_mul hq hq

theorem gauge_invariance_does_not_select_the_readout :
    (∀ g z1 z2, isPhase g → eqRat (quadReadout (g * z1) (g * z2)) (quadReadout z1 z2)) ∧
    (∀ g z1 z2, isPhase g → eqRat (quarticReadout (g * z1) (g * z2)) (quarticReadout z1 z2)) ∧
    ¬ eqRat (quadReadout 1 1) (quarticReadout 1 1) := by
  refine ⟨quadReadout_phaseBlind, quarticReadout_phaseBlind, ?_⟩
  rintro ⟨hre, _⟩
  revert hre
  decide

/-- The fixed unit-norm Gaussian rational phase `u = (3 + 4i)/5`. -/
def phaseU : G := ⟨3, 4, 5, by decide⟩

theorem phaseU_unit_norm : isPhase phaseU := rfl

theorem zpow_phaseU_isPhase (n : Int) : isPhase (zpow phaseU n) :=
  zpow_isPhase phaseU_unit_norm n

theorem zpow_phaseU_add (m n : Int) : eqRat (zpow phaseU (m + n)) (zpow phaseU m * zpow phaseU n) :=
  zpow_add phaseU_unit_norm m n

/-- Loop holonomy gauge invariance: if a gauge transformation multiplies path 1 by g and path 2 by g,
    the relative phase (amp1 * star amp2) is invariant in `ℚ(i)`. -/
theorem holonomy_gauge_invariant (g a1 a2 : G) (hg : isPhase g) :
    eqRat ((g * a1) * star (g * a2)) (a1 * star a2) := by
  have hnorm : g.re * g.re + g.im * g.im = g.den * g.den := hg
  have hre_id :
      ((g.re * a1.re - g.im * a1.im) * (g.re * a2.re - g.im * a2.im) -
       (g.re * a1.im + g.im * a1.re) * (-(g.re * a2.im + g.im * a2.re))) =
      (g.re * g.re + g.im * g.im) * (a1.re * a2.re - a1.im * (-a2.im)) := by
    int_ring
  have him_id :
      ((g.re * a1.re - g.im * a1.im) * (-(g.re * a2.im + g.im * a2.re)) +
       (g.re * a1.im + g.im * a1.re) * (g.re * a2.re - g.im * a2.im)) =
      (g.re * g.re + g.im * g.im) * (a1.re * (-a2.im) + a1.im * a2.re) := by
    int_ring
  constructor
  · change ((g.re * a1.re - g.im * a1.im) * (g.re * a2.re - g.im * a2.im) -
            (g.re * a1.im + g.im * a1.re) * (-(g.re * a2.im + g.im * a2.re))) * (a1.den * a2.den) =
           (a1.re * a2.re - a1.im * (-a2.im)) * ((g.den * a1.den) * (g.den * a2.den))
    rw [hre_id, hnorm]
    int_ring
  · change ((g.re * a1.re - g.im * a1.im) * (-(g.re * a2.im + g.im * a2.re)) +
            (g.re * a1.im + g.im * a1.re) * (g.re * a2.re - g.im * a2.im)) * (a1.den * a2.den) =
           (a1.re * (-a2.im) + a1.im * a2.re) * ((g.den * a1.den) * (g.den * a2.den))
    rw [him_id, hnorm]
    int_ring

def walkLast {V : Type} (v : V) : List V → V
  | [] => v
  | w :: rest => walkLast w rest

def amp {V : Type} (a : V → V → Int) : List V → G
  | [] => 1
  | [_] => 1
  | v :: w :: rest => zpow phaseU (a v w) * amp a (w :: rest)

theorem mul_four_rearrange (A B C D : G) :
    (A * B) * (C * D) = (B * C) * (A * D) := by
  rw [← mul_assoc, mul_assoc A B C, mul_comm A (B * C), ← mul_assoc]

theorem amp_gauge {V : Type} (a : V → V → Int) (f : V → Int) (v : V) (rest : List V) :
    eqRat (amp (fun x y => a x y + (f y - f x)) (v :: rest))
          (zpow phaseU (f (walkLast v rest) - f v) * amp a (v :: rest)) := by
  induction rest generalizing v with
  | nil =>
    have h0 : f v - f v = 0 := Int.sub_self (f v)
    change eqRat 1 (zpow phaseU (f v - f v) * 1)
    rw [h0]
    exact eqRat_refl _
  | cons w tail ih =>
    change eqRat (zpow phaseU (a v w + (f w - f v)) * amp (fun x y => a x y + (f y - f x)) (w :: tail))
                 (zpow phaseU (f (walkLast w tail) - f v) * (zpow phaseU (a v w) * amp a (w :: tail)))
    have h1 := eqRat_mul (zpow_phaseU_add (a v w) (f w - f v)) (ih w)
    have htel : f (walkLast w tail) - f v = (f w - f v) + (f (walkLast w tail) - f w) := by omega
    rw [htel]
    have h2 := eqRat_mul (zpow_phaseU_add (f w - f v) (f (walkLast w tail) - f w))
                         (eqRat_refl (zpow phaseU (a v w) * amp a (w :: tail)))
    rw [mul_four_rearrange] at h1
    exact eqRat_trans h1 (eqRat_symm h2)

theorem walk_holonomy_gauge_invariant {V : Type} (a : V → V → Int) (f : V → Int) (v : V)
    (r1 r2 : List V) (hlast : walkLast v r1 = walkLast v r2) :
    eqRat (amp (fun x y => a x y + (f y - f x)) (v :: r1) *
           star (amp (fun x y => a x y + (f y - f x)) (v :: r2)))
          (amp a (v :: r1) * star (amp a (v :: r2))) := by
  have hg1 := amp_gauge a f v r1
  have hg2 := amp_gauge a f v r2
  rw [hlast] at hg1
  have hmul := eqRat_mul hg1 (eqRat_star hg2)
  have hhol := holonomy_gauge_invariant
    (zpow phaseU (f (walkLast v r2) - f v))
    (amp a (v :: r1))
    (amp a (v :: r2))
    (zpow_phaseU_isPhase _)
  exact eqRat_trans hmul hhol

theorem npow_phaseU_mod5_witness (k : Nat) :
    ∃ q r : Int, (npow phaseU (k + 1)).re = 5 * q + 3 ∧ (npow phaseU (k + 1)).im = 5 * r + 4 := by
  induction k with
  | zero => exact ⟨0, 0, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨q, r, hq, hr⟩
    refine ⟨3 * q - 4 * r - 2, 3 * r + 4 * q + 4, ?_, ?_⟩
    · change 3 * (npow phaseU (m + 1)).re - 4 * (npow phaseU (m + 1)).im = 5 * (3 * q - 4 * r - 2) + 3
      omega
    · change 3 * (npow phaseU (m + 1)).im + 4 * (npow phaseU (m + 1)).re = 5 * (3 * r + 4 * q + 4) + 4
      omega

theorem npow_star_phaseU_mod5_witness (k : Nat) :
    ∃ q r : Int, (npow (star phaseU) (k + 1)).re = 5 * q + 3 ∧ (npow (star phaseU) (k + 1)).im = 5 * r + 1 := by
  induction k with
  | zero => exact ⟨0, -1, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨q, r, hq, hr⟩
    refine ⟨3 * q + 4 * r + 2, 3 * r - 4 * q - 2, ?_, ?_⟩
    · change 3 * (npow (star phaseU) (m + 1)).re - (-4) * (npow (star phaseU) (m + 1)).im = 5 * (3 * q + 4 * r + 2) + 3
      omega
    · change 3 * (npow (star phaseU) (m + 1)).im + (-4) * (npow (star phaseU) (m + 1)).re = 5 * (3 * r - 4 * q - 2) + 1
      omega

theorem phaseU_zpow_ne_one (n : Int) (hn : n ≠ 0) : ¬ eqRat (zpow phaseU n) 1 := by
  intro heq
  have him : (zpow phaseU n).im * 1 = 0 * (zpow phaseU n).den := heq.2
  rw [Int.mul_one, Int.zero_mul] at him
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact hn rfl
    | succ k =>
      rcases npow_phaseU_mod5_witness k with ⟨q, r, _, hr⟩
      change (npow phaseU (k + 1)).im = 0 at him
      omega
  | negSucc k =>
    rcases npow_star_phaseU_mod5_witness k with ⟨q, r, _, hr⟩
    change (npow (star phaseU) (k + 1)).im = 0 at him
    omega

theorem nat_mul_five_sq (q : Nat) : (5 * q) * (5 * q) = 25 * (q * q) := by
  calc (5 * q) * (5 * q) = 5 * (q * (5 * q)) := Nat.mul_assoc 5 q (5 * q)
    _ = 5 * (5 * q * q) := by rw [Nat.mul_comm q (5 * q)]
    _ = 5 * (5 * (q * q)) := by rw [Nat.mul_assoc 5 q q]
    _ = (5 * 5) * (q * q) := (Nat.mul_assoc 5 5 (q * q)).symm
    _ = 25 * (q * q) := rfl

theorem nat_sq_mod_five_decomp (n : Nat) :
    (n = 5 * (n / 5) ∧ n * n = 25 * ((n / 5) * (n / 5))) ∨
    (n * n) % 5 = 1 ∨ (n * n) % 5 = 4 := by
  if h0 : n % 5 = 0 then
    left
    have hn : n = 5 * (n / 5) := by omega
    refine ⟨hn, ?_⟩
    conv => lhs; rw [hn]
    exact nat_mul_five_sq (n / 5)
  else
    right
    let q := n / 5
    let r := n % 5
    have hn : n = 5 * q + r := by omega
    have hsq : n * n = 25 * (q * q) + 5 * (q * r) + 5 * (q * r) + r * r := by
      calc n * n = (5 * q + r) * (5 * q + r) := by rw [← hn]
        _ = (5 * q) * (5 * q) + (5 * q) * r + r * (5 * q) + r * r := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc]
        _ = 25 * (q * q) + (5 * q) * r + (5 * q) * r + r * r := by
          rw [nat_mul_five_sq, Nat.mul_comm r (5 * q)]
        _ = 25 * (q * q) + 5 * (q * r) + 5 * (q * r) + r * r := by
          rw [Nat.mul_assoc 5 q r]
    if h1 : r = 1 then
      left; rw [hsq, h1]; omega
    else if h2 : r = 2 then
      right; rw [hsq, h2]; omega
    else if h3 : r = 3 then
      right; rw [hsq, h3]; omega
    else
      have h4 : r = 4 := by omega
      left; rw [hsq, h4]; omega

theorem nat_sq_ne_five_mul_sq : ∀ (d b : Nat), d > 0 → d * d ≠ 5 * (b * b)
  | d, b, hd, heq => by
    rcases nat_sq_mod_five_decomp d with ⟨hd5, hdsq⟩ | hd1 | hd4
    · rcases nat_sq_mod_five_decomp b with ⟨hb5, hbsq⟩ | hb1 | hb4
      · have hdesc : (d / 5) * (d / 5) = 5 * ((b / 5) * (b / 5)) := by omega
        have hd5_pos : d / 5 > 0 := by omega
        have hd5_lt : d / 5 < d := by omega
        exact nat_sq_ne_five_mul_sq (d / 5) (b / 5) hd5_pos hdesc
      · have hdiv : 5 * (b * b) = 25 * ((d / 5) * (d / 5)) := by omega
        have hbm : (b * b) % 5 = 0 := by omega
        omega
      · have hdiv : 5 * (b * b) = 25 * ((d / 5) * (d / 5)) := by omega
        have hbm : (b * b) % 5 = 0 := by omega
        omega
    · omega
    · omega
termination_by d => d

theorem int_sq_ne_five_mul_sq (d b : Int) (hd : 0 < d) : d * d ≠ 5 * (b * b) := by
  intro heq
  have hnat : d.natAbs * d.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 : (d * d).natAbs = (5 * (b * b)).natAbs := congrArg Int.natAbs heq
    rw [Int.natAbs_mul d d, Int.natAbs_mul 5 (b * b), Int.natAbs_mul b b] at h1
    exact h1
  have hd_pos : d.natAbs > 0 := Int.natAbs_pos.mpr (by omega)
  exact nat_sq_ne_five_mul_sq d.natAbs b.natAbs hd_pos hnat

/-- `phaseU = (3 + 4i)/5` has no square root among the unit-norm Gaussian rationals. -/
theorem phaseU_no_square_root : ¬ ∃ w : G, isPhase w ∧ eqRat (w * w) phaseU := by
  rintro ⟨w, hw_phase, hw_sq⟩
  unfold isPhase normSq denSq at hw_phase
  have hre : (w.re * w.re - w.im * w.im) * 5 = 3 * (w.den * w.den) := hw_sq.1
  have h5 : w.den * w.den = 5 * (w.im * w.im) := by omega
  exact int_sq_ne_five_mul_sq w.den w.im w.den_pos h5

/-- Exact rational carrier `(ℚ, +)` for the exponentiation obstruction. -/
structure RatQ where
  num : Int
  den : Int := 1
  den_pos : 0 < den := by decide
deriving DecidableEq, Repr

namespace RatQ
def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, int_mul_pos a.den_pos b.den_pos⟩
instance : Add RatQ := ⟨add⟩
def eqRatQ (a b : RatQ) : Prop := a.num * b.den = b.num * a.den
def one : RatQ := ⟨1, 1, by decide⟩
def half : RatQ := ⟨1, 2, by decide⟩

instance setoid : Setoid RatQ where
  r := eqRatQ
  iseqv := ⟨
    fun _ => rfl,
    fun h => h.symm,
    fun {a b c} hab hbc => by
      dsimp [eqRatQ] at *
      apply int_eq_of_pos_mul_eq b.den_pos
      calc (a.num * c.den) * b.den
        _ = (a.num * b.den) * c.den := by int_ring
        _ = (b.num * a.den) * c.den := by rw [hab]
        _ = (b.num * c.den) * a.den := by int_ring
        _ = (c.num * b.den) * a.den := by rw [hbc]
        _ = (c.num * a.den) * b.den := by int_ring
  ⟩
end RatQ

abbrev RatQuot := Quotient RatQ.setoid

namespace RatQuot
def mk (q : RatQ) : RatQuot := Quotient.mk RatQ.setoid q
def add (x y : RatQuot) : RatQuot :=
  Quotient.liftOn₂ x y (fun a b => mk (RatQ.add a b)) (fun a₁ b₁ a₂ b₂ ha hb =>
    Quotient.sound (by
      dsimp [RatQ.eqRatQ, RatQ.add] at *
      calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by int_ring
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [ha, hb]
        _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by int_ring))
instance : Add RatQuot := ⟨add⟩
def one : RatQuot := mk RatQ.one
def half : RatQuot := mk RatQ.half
instance : OfNat RatQuot 1 := ⟨one⟩
theorem half_add_half : half + half = (1 : RatQuot) := Quotient.sound rfl
end RatQuot

/-- No homomorphism `φ : (ℚ, +) → unitary ℚ(i)` sends `1` to `phaseU = (3 + 4i)/5`. -/
theorem no_rational_exponentiation :
    ¬ ∃ (φ : RatQuot → G),
      (∀ q1 q2 : RatQuot, eqRat (φ (q1 + q2)) (φ q1 * φ q2)) ∧
      (∀ q : RatQuot, isPhase (φ q)) ∧
      eqRat (φ 1) phaseU := by
  rintro ⟨φ, hhom, hphase, h1⟩
  apply phaseU_no_square_root
  refine ⟨φ RatQuot.half, hphase RatQuot.half, ?_⟩
  have hmul := eqRat_symm (hhom RatQuot.half RatQuot.half)
  rw [RatQuot.half_add_half] at hmul
  exact eqRat_trans hmul h1

theorem exponentiation_obstruction :
    (¬ ∃ w : G, isPhase w ∧ eqRat (w * w) phaseU) ∧
    (¬ ∃ (φ : RatQuot → G),
      (∀ q1 q2 : RatQuot, eqRat (φ (q1 + q2)) (φ q1 * φ q2)) ∧
      (∀ q : RatQuot, isPhase (φ q)) ∧
      eqRat (φ 1) phaseU) ∧
    (∀ m n : Int, eqRat (zpow phaseU (m + n)) (zpow phaseU m * zpow phaseU n)) ∧
    (∀ n : Int, n ≠ 0 → ¬ eqRat (zpow phaseU n) 1) :=
  ⟨phaseU_no_square_root, no_rational_exponentiation, zpow_phaseU_add, phaseU_zpow_ne_one⟩

end WitnessedDifference.AmplitudeBridge

