import FiniteDistinction

open Wd2

#print axioms related_refl
#print axioms related_symm
#print axioms related_trans
#print axioms related_mono
#print axioms related_stable
#print axioms sharp_m5_bound


/-
Finite horizon relations for a deterministic Moore machine.

R_0 is the kernel of the observation. R_{n+1} keeps a pair only when the
observations agree and every one-step update lands in one R_n class.
-/

namespace Wd2

def related (observe : Nat → Nat) (update : Nat → Nat → Nat) (alphabet : List Nat) :
    Nat → Nat → Nat → Bool
  | 0, s, t => observe s == observe t
  | n + 1, s, t =>
      (observe s == observe t) &&
        alphabet.all fun σ => related observe update alphabet n (update s σ) (update t σ)

theorem related_refl (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s : Nat) :
    related observe update alphabet n s s = true := by
  induction n generalizing s with
  | zero => simp [related]
  | succ n ih =>
      simp [related, List.all_eq_true, ih]

theorem related_symm (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s t : Nat)
    (h : related observe update alphabet n s t = true) :
    related observe update alphabet n t s = true := by
  induction n generalizing s t with
  | zero =>
      simp [related] at h
      simpa [related] using h.symm
  | succ n ih =>
      simp [related, List.all_eq_true] at h
      simp [related, List.all_eq_true]
      refine ⟨h.1.symm, ?_⟩
      intro σ hσ
      exact ih (update s σ) (update t σ) (h.2 σ hσ)

theorem related_trans (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s t u : Nat)
    (h1 : related observe update alphabet n s t = true)
    (h2 : related observe update alphabet n t u = true) :
    related observe update alphabet n s u = true := by
  induction n generalizing s t u with
  | zero =>
      simp [related] at h1 h2
      simpa [related] using h1.trans h2
  | succ n ih =>
      simp [related, List.all_eq_true] at h1 h2
      simp [related, List.all_eq_true]
      refine ⟨h1.1.trans h2.1, ?_⟩
      intro σ hσ
      exact ih (update s σ) (update t σ) (update u σ) (h1.2 σ hσ) (h2.2 σ hσ)

theorem related_mono (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s t : Nat)
    (h : related observe update alphabet (n + 1) s t = true) :
    related observe update alphabet n s t = true := by
  induction n generalizing s t with
  | zero =>
      simp [related, List.all_eq_true] at h
      simpa [related] using h.1
  | succ n ih =>
      unfold related at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      unfold related
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, ?_⟩
      intro σ hσ
      exact ih (update s σ) (update t σ) (h.2 σ hσ)

theorem list_all_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ a, a ∈ l → p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
      show (p head && tail.all p) = (q head && tail.all q)
      rw [h head (List.mem_cons_self), ih]
      intro item member
      exact h item (List.mem_cons_of_mem head member)

theorem related_stable (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n : Nat)
    (hfix : ∀ s t, related observe update alphabet (n + 1) s t =
      related observe update alphabet n s t)
    (k s t : Nat) :
    related observe update alphabet (n + k) s t = related observe update alphabet n s t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
      rw [(Nat.add_assoc n k 1).symm]
      have step : related observe update alphabet (n + k + 1) s t =
          related observe update alphabet (n + 1) s t := by
        simp only [related]
        apply congrArg (fun bits => (observe s == observe t) && bits)
        exact list_all_congr _ _ alphabet fun σ _ => ih (update s σ) (update t σ)
      rw [step, hfix]

def sharpUpdate (size : Nat) (state symbol : Nat) : Nat :=
  if symbol = 0 then min (state + 1) (size - 1) else state

def sharpObserve (size state : Nat) : Nat :=
  if size = 0 then 0 else if state + 1 = size then 1 else 0

theorem sharp_m5_bound :
    let observe := sharpObserve 5
    let update := sharpUpdate 5
    let alphabet : List Nat := [0]
    (∀ s, s < 5 → related observe update alphabet 3 s s = true) ∧
      related observe update alphabet 0 0 1 = true ∧
      related observe update alphabet 3 0 1 = false ∧
      related observe update alphabet 3 0 4 = false := by
  decide

end Wd2


import Mathlib
import WitnessedDifference.ClassicalCorner

/-!
# From integer cochains to two-path amplitudes, with the readout left free

`WDP-CH19-O03` asks to relate the real cochain quotient and the declared phase
exponentiation of Chapter 5 to an operational amplitude model without assuming
the Born readout. The bridge of §19.4 has six slots: amplitude carrier,
addition of alternatives, transformation law, effect pairing, probability
readout, empirical interpretation. This module fills the first three from
cochain data over the Gaussian rationals `ℚ(i)` and proves what the
remaining slots can and cannot depend on. It does not fill the readout slot.

* `WDP-CH19-P11` (gauge descent). Two pairs `(z₁, z₂)`, `(w₁, w₂)` of
  amplitudes, with `z₁ ≠ 0`, differ by one common unit-norm phase exactly when
  `N z₁ = N w₁`, `N z₂ = N w₂` and `z₁ z̄₂ = w₁ w̄₂`. So a phase-blind readout of
  a pair of amplitudes is a function of `|z₁|²`, `|z₂|²` and the cross term
  `z₁ z̄₂`. For amplitudes built from an integer cochain `a` by the fixed rational
  phase `u = (3 + 4i)/5`, the cross term of two walks with common endpoints is
  the product of the magnitudes and the ratio of the two walk amplitudes (the
  loop holonomy when `a` is antisymmetric, which the statements do not use), and
  it does not change when `a` changes by a coboundary. The quadratic readout `N (z₁ + z₂)` and the quartic readout
  `N (z₁ + z₂)²` are both gauge invariant and differ, so gauge invariance does
  not select the Born readout.
* `WDP-CH19-P12` (exponentiation obstruction). The phase `u` has no square root
  among the unit-norm Gaussian rationals, so no group homomorphism from `(ℚ, +)`
  to the rational unit circle sends `1` to `u`: the exponentiation `exp(iαa)` of
  §5.4 is not available on rational cochains. Integer cochains do exponentiate,
  `a ↦ u^a`, and the exponentiation sends coboundaries to gauge
  transformations.

No declaration here derives the Born rule, unitarity as dynamics, or the
continuum field. Every statement is finite and exact.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.AmplitudeBridge

/-- The Gaussian rationals `ℚ(i)`. -/
abbrev G := ClassicalCorner.GaussRat

/-- The norm `re² + im²`. -/
abbrev N (z : G) : ℚ := QuadraticAlgebra.norm z

theorem N_def (z : G) : N z = z.re * z.re + z.im * z.im := by
  simp [N, QuadraticAlgebra.norm_def]

theorem N_mul (z w : G) : N (z * w) = N z * N w :=
  map_mul QuadraticAlgebra.norm z w

theorem star_mul_self (z : G) : star z * z = algebraMap ℚ G (N z) := by
  rw [mul_comm]
  exact (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

theorem star_algebraMap (r : ℚ) : star (algebraMap ℚ G r) = algebraMap ℚ G r := by
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero, add_zero]
  · simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_im, neg_zero]

theorem N_eq_zero {z : G} (h : N z = 0) : z = 0 := by
  rw [N_def] at h
  have h1 : z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  ext <;> simp [h1, h2]

/-- A unit-norm phase: `ḡ g = 1`. -/
theorem isPhase_iff {g : G} : star g * g = 1 ↔ N g = 1 := by
  rw [star_mul_self]
  constructor
  · intro h
    have := congrArg QuadraticAlgebra.re h
    simpa only [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_one] using this
  · intro h
    rw [h]
    simp

/-! ## `WDP-CH19-P11`: gauge descent of phase-blind readouts -/

/-- `WDP-CH19-P11`. Two pairs of amplitudes differ by a common unit-norm phase
exactly when their norms agree and their cross terms agree. -/
theorem common_phase_iff (z1 z2 w1 w2 : G) (hz1 : z1 ≠ 0) :
    (∃ g : G, star g * g = 1 ∧ w1 = g * z1 ∧ w2 = g * z2) ↔
      N z1 = N w1 ∧ N z2 = N w2 ∧ z1 * star z2 = w1 * star w2 := by
  constructor
  · rintro ⟨g, hg, rfl, rfl⟩
    have hN : N g = 1 := isPhase_iff.1 hg
    refine ⟨by rw [N_mul, hN, one_mul], by rw [N_mul, hN, one_mul], ?_⟩
    have hg' : g * star g = 1 := by rw [mul_comm]; exact hg
    calc z1 * star z2 = (g * star g) * (z1 * star z2) := by rw [hg', one_mul]
      _ = g * z1 * star (g * z2) := by rw [star_mul]; ring
  · rintro ⟨h1, h2, hc⟩
    have hn : N z1 ≠ 0 := fun h => hz1 (N_eq_zero h)
    set A : ℚ →+* G := algebraMap ℚ G with hAdef
    set n : ℚ := N z1 with hndef
    have hA : A n⁻¹ * A n = 1 := by rw [← map_mul, inv_mul_cancel₀ hn, map_one]
    have hz : star z1 * z1 = A n := star_mul_self z1
    have hw : star w1 * w1 = A n := by rw [star_mul_self, ← h1]
    have hc' : z2 * star z1 = w2 * star w1 := by
      have := congrArg star hc
      simpa [star_mul, star_star] using this
    have hsA : star (A n⁻¹) = A n⁻¹ := star_algebraMap _
    refine ⟨A n⁻¹ * w1 * star z1, ?_, ?_, ?_⟩
    · have hsg : star (A n⁻¹ * w1 * star z1) = z1 * star w1 * A n⁻¹ := by
        rw [star_mul, star_mul, star_star, hsA]
        ring
      rw [hsg]
      linear_combination (A n⁻¹ ^ 2 * (star w1 * w1)) * hz + (A n⁻¹ ^ 2 * A n) * hw +
        (A n⁻¹ * A n + 1) * hA
    · linear_combination (-w1) * hA + (-(A n⁻¹) * w1) * hz
    · linear_combination (-w2) * hA + (-(A n⁻¹) * w2) * hw + (-(A n⁻¹) * w1) * hc'

/-- `WDP-CH19-P11`. A phase-blind readout of two amplitudes, one that a common
unit-norm phase does not change, takes the same value on any two pairs with the
same norms and the same cross term. -/
theorem phaseBlind_readout_factors {α : Type*} (R : G → G → α)
    (hR : ∀ g z1 z2, star g * g = 1 → R (g * z1) (g * z2) = R z1 z2)
    (z1 z2 w1 w2 : G) (hz1 : z1 ≠ 0)
    (h : N z1 = N w1 ∧ N z2 = N w2 ∧ z1 * star z2 = w1 * star w2) :
    R z1 z2 = R w1 w2 := by
  obtain ⟨g, hg, rfl, rfl⟩ := (common_phase_iff z1 z2 w1 w2 hz1).2 h
  exact (hR g z1 z2 hg).symm

/-- The quadratic readout of two alternatives. -/
def quadReadout (z1 z2 : G) : ℚ := N (z1 + z2)

/-- The quartic readout of two alternatives. -/
def quarticReadout (z1 z2 : G) : ℚ := N (z1 + z2) ^ 2

theorem quadReadout_phaseBlind (g z1 z2 : G) (hg : star g * g = 1) :
    quadReadout (g * z1) (g * z2) = quadReadout z1 z2 := by
  unfold quadReadout
  rw [← mul_add, N_mul, isPhase_iff.1 hg, one_mul]

theorem quarticReadout_phaseBlind (g z1 z2 : G) (hg : star g * g = 1) :
    quarticReadout (g * z1) (g * z2) = quarticReadout z1 z2 := by
  unfold quarticReadout
  rw [← mul_add, N_mul, isPhase_iff.1 hg, one_mul]

/-- The cross term of the quadratic readout: `N (z₁ + z₂)` is `N z₁ + N z₂`
plus the real part of `2 z₁ z̄₂`, here written as `z₁ z̄₂ + conj (z₁ z̄₂)`. -/
theorem quadReadout_expansion (z1 z2 : G) :
    algebraMap ℚ G (N (z1 + z2)) =
      algebraMap ℚ G (N z1) + algebraMap ℚ G (N z2) +
        (z1 * star z2 + star (z1 * star z2)) := by
  simp only [N, QuadraticAlgebra.algebraMap_norm_eq_mul_star, star_add, star_mul, star_star]
  ring

/-- `WDP-CH19-P11`. Both readouts are unchanged by a common phase, and they
differ: gauge invariance does not select the quadratic readout. -/
theorem gauge_invariance_does_not_select_the_readout :
    (∀ g z1 z2, star g * g = 1 → quadReadout (g * z1) (g * z2) = quadReadout z1 z2) ∧
      (∀ g z1 z2, star g * g = 1 →
        quarticReadout (g * z1) (g * z2) = quarticReadout z1 z2) ∧
      quadReadout 1 1 ≠ quarticReadout 1 1 := by
  refine ⟨quadReadout_phaseBlind, quarticReadout_phaseBlind, ?_⟩
  have h : N ((1 : G) + 1) = 4 := by
    rw [N_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
    norm_num
  unfold quadReadout quarticReadout
  rw [h]
  norm_num

/-! ## The rational phase and integer cochains -/

/-- The fixed rational phase `u = (3 + 4i)/5`. -/
def phaseU : unitary G :=
  ⟨⟨3 / 5, 4 / 5⟩,
    QuadraticAlgebra.norm_eq_one_iff_mem_unitary.1 (by norm_num [QuadraticAlgebra.norm_def])⟩

section Walks

variable {V : Type*}

/-- The amplitude of a walk given as a list of vertices, for the antisymmetric
integer cochain `a`: the product of `u ^ a(v, w)` over its steps. -/
def amp (a : V → V → ℤ) : List V → unitary G
  | [] => 1
  | [_] => 1
  | v :: w :: rest => phaseU ^ a v w * amp a (w :: rest)

/-- Gauge covariance. If `a` changes by the coboundary of `f`, the amplitude of
a walk changes by the phase `u ^ (f end - f start)`. -/
theorem amp_gauge (a : V → V → ℤ) (f : V → ℤ) :
    ∀ (v : V) (rest : List V),
      amp (fun x y => a x y + (f y - f x)) (v :: rest) =
        phaseU ^ (f ((v :: rest).getLast (List.cons_ne_nil _ _)) - f v) *
          amp a (v :: rest) := by
  intro v rest
  induction rest generalizing v with
  | nil => simp [amp]
  | cons w rest ih =>
    have hlast : (v :: w :: rest).getLast (List.cons_ne_nil _ _) =
        (w :: rest).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_cons_cons]
    simp only [amp, ih w, hlast]
    have e : f ((w :: rest).getLast (List.cons_ne_nil _ _)) - f v =
        (f ((w :: rest).getLast (List.cons_ne_nil _ _)) - f w) + (f w - f v) := by ring
    rw [e, zpow_add, zpow_add]
    ac_rfl

theorem holonomy_key (g x y : unitary G) : (g * x) * (g * y)⁻¹ = x * y⁻¹ := by
  rw [mul_inv_rev]
  calc g * x * (y⁻¹ * g⁻¹) = x * y⁻¹ * (g * g⁻¹) := by ac_rfl
    _ = x * y⁻¹ := by rw [mul_inv_cancel, mul_one]

/-- `WDP-CH19-P11`. The holonomy of two walks with common endpoints, the phase
between their amplitudes, is unchanged when the cochain changes by a
coboundary. It is a function of the cochain class. -/
theorem holonomy_gauge_invariant (a : V → V → ℤ) (f : V → ℤ) (v : V)
    (r1 r2 : List V)
    (hlast : (v :: r1).getLast (List.cons_ne_nil _ _) =
      (v :: r2).getLast (List.cons_ne_nil _ _)) :
    amp (fun x y => a x y + (f y - f x)) (v :: r1) *
        (amp (fun x y => a x y + (f y - f x)) (v :: r2))⁻¹ =
      amp a (v :: r1) * (amp a (v :: r2))⁻¹ := by
  rw [amp_gauge, amp_gauge, hlast]
  exact holonomy_key _ _ _

/-- Path amplitudes with magnitudes `r₁`, `r₂` have the cross term
`r₁ r₂` times the holonomy of the loop. -/
theorem cross_eq_holonomy (a : V → V → ℤ) (p q : List V) (r1 r2 : ℚ) :
    (algebraMap ℚ G r1 * ((amp a p : unitary G) : G)) *
        star (algebraMap ℚ G r2 * ((amp a q : unitary G) : G)) =
      algebraMap ℚ G (r1 * r2) * (((amp a p * (amp a q)⁻¹ : unitary G)) : G) := by
  have hinv : ((amp a q)⁻¹ : unitary G) = star (amp a q) := (Unitary.star_eq_inv _).symm
  rw [hinv, star_mul, star_algebraMap]
  simp only [Submonoid.coe_mul, Unitary.coe_star, map_mul]
  ring

/-- `WDP-CH19-P11`. A phase-blind readout of the two path amplitudes of an
integer cochain takes the same value on `a` and on `a + d₀f`: it depends on
the cochain only through its class modulo coboundaries. -/
theorem readout_depends_on_cochain_class {α : Type*} (R : G → G → α)
    (hR : ∀ g z1 z2, star g * g = 1 → R (g * z1) (g * z2) = R z1 z2)
    (a : V → V → ℤ) (f : V → ℤ) (v : V) (r1 r2 : List V) (m1 m2 : ℚ)
    (hlast : (v :: r1).getLast (List.cons_ne_nil _ _) =
      (v :: r2).getLast (List.cons_ne_nil _ _)) :
    R (algebraMap ℚ G m1 * ((amp (fun x y => a x y + (f y - f x)) (v :: r1) :
          unitary G) : G))
      (algebraMap ℚ G m2 * ((amp (fun x y => a x y + (f y - f x)) (v :: r2) :
          unitary G) : G)) =
      R (algebraMap ℚ G m1 * ((amp a (v :: r1) : unitary G) : G))
        (algebraMap ℚ G m2 * ((amp a (v :: r2) : unitary G) : G)) := by
  rw [amp_gauge, amp_gauge, ← hlast]
  simp only [Submonoid.coe_mul]
  have h1 : ∀ (x : ℚ) (y : G) (P : G), algebraMap ℚ G x * (P * y) =
      P * (algebraMap ℚ G x * y) := fun x y P => by ring
  rw [h1, h1]
  exact hR _ _ _ (Unitary.star_mul_self_of_mem (SetLike.coe_mem _))

end Walks

/-! ## `WDP-CH19-P12`: the exponentiation obstruction -/

theorem no_rational_with_square_four_fifths : ¬ ∃ x : ℚ, x * x = 4 / 5 := by
  rintro ⟨x, hx⟩
  have h5 : (5 * x) * (5 * x) = (20 : ℚ) := by linear_combination 25 * hx
  have hsq : IsSquare (((20 : ℤ)) : ℚ) := ⟨5 * x, by push_cast; linarith⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  obtain ⟨r, hr⟩ := hsq
  have hle : r ≤ 5 := by nlinarith
  have hge : -5 ≤ r := by nlinarith
  interval_cases r <;> omega

/-- `WDP-CH19-P12`. The phase `u = (3 + 4i)/5` has no square root among the
unit-norm Gaussian rationals. -/
theorem phaseU_no_square_root : ¬ ∃ w : unitary G, w * w = phaseU := by
  rintro ⟨w, hw⟩
  have hN : N (w : G) = 1 := isPhase_iff.1 (Unitary.star_mul_self_of_mem w.2)
  have hmul : (w : G) * (w : G) = ⟨3 / 5, 4 / 5⟩ := by
    have := congrArg Subtype.val hw
    simpa [phaseU] using this
  have hre := congrArg QuadraticAlgebra.re hmul
  rw [N_def] at hN
  simp only [QuadraticAlgebra.re_mul] at hre
  apply no_rational_with_square_four_fifths
  refine ⟨(w : G).re, ?_⟩
  linarith

/-- `WDP-CH19-P12`. No group homomorphism from `(ℚ, +)` to the unit-norm
Gaussian rationals sends `1` to `u`. -/
theorem no_rational_exponentiation :
    ¬ ∃ φ : Multiplicative ℚ →* unitary G, φ (Multiplicative.ofAdd 1) = phaseU := by
  rintro ⟨φ, h1⟩
  apply phaseU_no_square_root
  refine ⟨φ (Multiplicative.ofAdd (1 / 2)), ?_⟩
  rw [← map_mul, ← h1]
  congr 1
  rw [← ofAdd_add]
  norm_num

/-- The Gaussian integer `2 + i` inside `ℚ(i)`. Its ratio to its conjugate is
the phase `u`. -/
def w2 : G := ⟨2, 1⟩

theorem phaseU_mul_star : (phaseU : G) * star w2 = w2 := by
  have h : (phaseU : G) = ⟨3 / 5, 4 / 5⟩ := rfl
  rw [h]
  ext <;> simp [w2, QuadraticAlgebra.star_mk] <;> norm_num

/-- The components of `(2 + i)ⁿ`. -/
def wc : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (wc n).1 - (wc n).2, (wc n).1 + 2 * (wc n).2)

theorem w2_pow (n : ℕ) : w2 ^ n = ⟨((wc n).1 : ℚ), ((wc n).2 : ℚ)⟩ := by
  induction n with
  | zero =>
    ext <;> simp [wc, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [wc, w2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

theorem wc_dvd_one (n : ℕ) : (5 : ℤ) ∣ (wc (n + 1)).1 + 3 * (wc (n + 1)).2 := by
  simp only [wc]
  exact ⟨(wc n).1 + (wc n).2, by ring⟩

theorem wc_dvd_two (n : ℕ) : (5 : ℤ) ∣ (wc n).1 - 3 * (wc n).2 - (-1) ^ n := by
  induction n with
  | zero => simp [wc]
  | succ n ih =>
    have hp : ((-1 : ℤ) ^ (n + 1)) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
    rw [hp]
    simp only [wc]
    generalize ((-1 : ℤ) ^ n) = t at ih ⊢
    omega

/-- `WDP-CH19-P12`. No positive power of `u` is `1`: the phase `u` has infinite
order, so `n ↦ uⁿ` is injective on the integer cochains' exponents. -/
theorem phaseU_pow_ne_one (n : ℕ) (hn : 0 < n) : phaseU ^ n ≠ 1 := by
  intro h
  have h1 : ((phaseU : G)) ^ n = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  have h2 : w2 ^ n = (star w2) ^ n := by
    calc w2 ^ n = ((phaseU : G) * star w2) ^ n := by rw [phaseU_mul_star]
      _ = (phaseU : G) ^ n * (star w2) ^ n := mul_pow _ _ _
      _ = (star w2) ^ n := by rw [h1, one_mul]
  have h3 : (w2 ^ n).im = 0 := by
    have := congrArg QuadraticAlgebra.im h2
    rw [← star_pow, QuadraticAlgebra.im_star] at this
    linarith
  rw [w2_pow] at h3
  have hb : (wc n).2 = 0 := by
    have : (((wc n).2 : ℤ) : ℚ) = 0 := h3
    exact_mod_cast this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have d1 := wc_dvd_one m
  have d2 := wc_dvd_two (m + 1)
  rw [hb] at d1 d2
  have hpm : ((-1 : ℤ) ^ (m + 1)) = 1 ∨ ((-1 : ℤ) ^ (m + 1)) = -1 := neg_one_pow_eq_or ℤ _
  generalize ((-1 : ℤ) ^ (m + 1)) = t at hpm d2
  omega

/-- `WDP-CH19-P12`. `u ^ n = 1` only for `n = 0`. -/
theorem phaseU_zpow_ne_one (n : ℤ) (hn : n ≠ 0) : phaseU ^ n ≠ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact phaseU_pow_ne_one m (by omega)
  · rw [zpow_neg, zpow_natCast, Ne, inv_eq_one]
    exact phaseU_pow_ne_one m (by omega)

/-- `WDP-CH19-P12`, bundled. There is no exponentiation on rational cochains
with scale `u`, while integer exponents compose and send coboundaries to gauge
transformations. -/
theorem exponentiation_obstruction :
    (¬ ∃ w : unitary G, w * w = phaseU) ∧
      (¬ ∃ φ : Multiplicative ℚ →* unitary G, φ (Multiplicative.ofAdd 1) = phaseU) ∧
      (∀ m n : ℤ, phaseU ^ (m + n) = phaseU ^ m * phaseU ^ n) ∧
      (∀ n : ℤ, n ≠ 0 → phaseU ^ n ≠ 1) :=
  ⟨phaseU_no_square_root, no_rational_exponentiation, fun m n => zpow_add _ m n,
    phaseU_zpow_ne_one⟩

end WitnessedDifference.AmplitudeBridge


import Mathlib

/-!
# The classical corner of the §18.1 axiom package

This is the first `WitnessedDifference` module built on Mathlib. It imports
nothing from the core-only modules, so their notations (`ℚ`, `∅`, `∑`, `≃`)
never meet Mathlib's in one file.

It proves outcome (a) of `WDP-CH18-O01` for two strengthened readings of the
candidate package W1–W6 of §18.1 (W3 with pointwise nonnegativity; dynamics that
preserve the form of W5 over `ℤ[i]`), and it locates the point where the package
stops being classical.

* `WDP-CH18-P02` (positive form). Over a finite report carrier, a linear update
  that sends pointwise nonnegative rational weights of total mass `W > 0` to
  weights of the same kind is column-stochastic. If it also has an inverse of
  the same kind, it is a permutation matrix, and conversely. With pointwise
  nonnegativity added to W3, the content of W4 ("reversible updates are
  bijections of the carrier") is a theorem for linear updates that are
  reversible within the states. The preservation clauses of the permutation
  isometry of `QuantumImports` hold for every finite carrier, not only `Bool`.
* `WDP-CH18-P03` (signed countermodel). Without pointwise nonnegativity the
  conclusion fails: `!![2, 1; -1, 0]` preserves total mass, has a
  mass-preserving inverse, is not a permutation matrix, and sends `(1, 0)` to
  the signed weight `(2, -1)` of the §18.2 remark.
* `WDP-CH18-P04` (form-preserving form). Over the Gaussian integers every
  matrix with `Uᴴ * U = 1` is monomial: one nonzero entry per column, a unit
  `±1` or `±i`, in rows given by a permutation. The phase-blind readout
  `π(v)_q = N(v_q)` of W6 then moves by that same permutation, so no such `U`
  separates two vectors with equal readout. Every finite run of such updates
  has its readout fixed by the initial readout and one permutation
  (`gaussian_run_readout`, not bound to a ledger row).
* `WDP-CH18-P05` (where the corner ends). The unnormalized Hadamard matrix of
  `H010` satisfies `Hᴴ * H = 2`, so it is not a unitary over `ℤ[i]`, and
  `WDP-CH18-P04` alone shows that no unitary over `ℤ[i]` can do what it does.
  Unitaries that do separate readout fibres exist once the scalar ring is
  enlarged by a finite localization: the rotation `!![3/5, -4/5; 4/5, 3/5]`
  with entries in `ℤ[1/5]`, and `½ !![1+i, 1-i; 1-i, 1+i]` with entries in
  `ℤ[i][1/2]`. Their readouts are rational rather than integral. Neither needs
  the continuum field.

No declaration here derives quantum theory, the Born rule, a Hilbert space,
or the continuum field. Every statement is finite and exact.
-/

namespace WitnessedDifference.ClassicalCorner

open Matrix Finset

/-! ## `WDP-CH18-P02`: nonnegative weights force permutations -/

section Positive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A weight of total mass `W`: pointwise nonnegative rationals summing to `W`
(Axiom W3 with pointwise nonnegativity added). -/
def IsState (W : ℚ) (w : ι → ℚ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = W

/-- A linear update, given by its matrix, that sends every state of mass `W` to
a state of mass `W`. -/
def PreservesStates (W : ℚ) (T : Matrix ι ι ℚ) : Prop :=
  ∀ w, IsState W w → IsState W (T *ᵥ w)

/-- Column-stochastic: nonnegative entries and every column summing to one. -/
def IsStochastic (T : Matrix ι ι ℚ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ j, ∑ i, T i j = 1

theorem mulVec_single_apply (T : Matrix ι ι ℚ) (j : ι) (W : ℚ) (i : ι) :
    (T *ᵥ Pi.single j W) i = T i j * W := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem stochastic_of_preservesStates {W : ℚ} (hW : 0 < W) {T : Matrix ι ι ℚ}
    (hT : PreservesStates W T) : IsStochastic T := by
  have key : ∀ j, IsState W (T *ᵥ Pi.single j W) := by
    intro j
    refine hT _ ⟨fun i => ?_, by simp⟩
    by_cases h : i = j
    · subst h
      simp [hW.le]
    · simp [h]
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · have h := (key j).1 i
    rw [mulVec_single_apply] at h
    exact (mul_nonneg_iff_of_pos_right hW).mp h
  · have h := (key j).2
    simp only [mulVec_single_apply] at h
    rw [← Finset.sum_mul] at h
    have h2 : (∑ i, T i j - 1) * W = 0 := by rw [sub_mul]; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hW.ne'

omit [DecidableEq ι] in
theorem preservesStates_of_stochastic {W : ℚ} {T : Matrix ι ι ℚ}
    (hT : IsStochastic T) : PreservesStates W T := by
  rintro w ⟨hw0, hwW⟩
  refine ⟨fun i => ?_, ?_⟩
  · simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hT.1 i j) (hw0 j)
  · simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hT.2, one_mul]
    exact hwW

/-- For `W > 0`, preserving states of mass `W` is the same as being
column-stochastic. -/
theorem preservesStates_iff_stochastic {W : ℚ} (hW : 0 < W) (T : Matrix ι ι ℚ) :
    PreservesStates W T ↔ IsStochastic T :=
  ⟨stochastic_of_preservesStates hW, preservesStates_of_stochastic⟩

/-- If `S * T = 1` with both stochastic and `T k j > 0`, then column `k` of `S`
is the basis vector `e_j`. -/
theorem column_eq_single_of_pos {S T : Matrix ι ι ℚ} (hS : IsStochastic S)
    (hT : IsStochastic T) (hST : S * T = 1) {j k : ι} (hkj : 0 < T k j) :
    ∀ i, S i k = if i = j then 1 else 0 := by
  have hzero : ∀ i, i ≠ j → S i k = 0 := by
    intro i hij
    have h := congrFun (congrFun hST i) j
    rw [mul_apply, one_apply_ne hij] at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (hS.1 i l) (hT.1 l j))).mp h k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hall with h1 | h1
    · exact h1
    · exact absurd h1 hkj.ne'
  intro i
  split_ifs with hij
  · subst hij
    have hsum := hS.2 k
    rwa [Finset.sum_eq_single i (fun b _ hb => hzero b hb) (by simp)] at hsum
  · exact hzero i hij

/-- A column-stochastic matrix with a column-stochastic inverse is a
permutation matrix. -/
theorem perm_of_stochastic_inverse {S T : Matrix ι ι ℚ} (hS : IsStochastic S)
    (hT : IsStochastic T) (hST : S * T = 1) :
    ∃ σ : Equiv.Perm ι, T = σ.permMatrix ℚ := by
  have hTS : T * S = 1 := mul_eq_one_comm.mp hST
  have hpos : ∀ j, ∃ k, 0 < T k j := by
    intro j
    by_contra h
    push Not at h
    have : ∑ i, T i j ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith [hT.2 j]
  choose f hf using hpos
  have hcol : ∀ i j, T i j = if i = f j then 1 else 0 := by
    intro i j
    have hSk := column_eq_single_of_pos hS hT hST (hf j)
    have h := congrFun (congrFun hTS i) (f j)
    rw [mul_apply, Finset.sum_eq_single j
      (fun b _ hb => by rw [hSk b, if_neg hb, mul_zero]) (by simp),
      hSk j, if_pos rfl, mul_one, one_apply] at h
    exact h
  have hinj : Function.Injective f := by
    intro j j' hjj'
    have h1 := column_eq_single_of_pos hS hT hST (hf j) j
    have h2 := column_eq_single_of_pos hS hT hST (hf j') j
    rw [hjj', h2] at h1
    by_contra hne
    rw [if_neg hne, if_pos rfl] at h1
    exact zero_ne_one h1
  let e := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨e.symm, ?_⟩
  ext i j
  rw [hcol]
  simp [PEquiv.toMatrix_apply, Equiv.symm_apply_eq, e]

theorem permMatrix_isStochastic (σ : Equiv.Perm ι) :
    IsStochastic (σ.permMatrix ℚ) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · simp only [PEquiv.toMatrix_apply]
    split_ifs <;> norm_num
  · simp [PEquiv.toMatrix_apply, ← Equiv.eq_symm_apply]

/-- `WDP-CH18-P02`. For `W > 0`, an update is reversible within the states of
mass `W` exactly when it is a permutation matrix. -/
theorem reversible_iff_permutation {W : ℚ} (hW : 0 < W) (T : Matrix ι ι ℚ) :
    (PreservesStates W T ∧ ∃ S, PreservesStates W S ∧ S * T = 1) ↔
      ∃ σ : Equiv.Perm ι, T = σ.permMatrix ℚ := by
  constructor
  · rintro ⟨hT, S, hS, hST⟩
    exact perm_of_stochastic_inverse ((preservesStates_iff_stochastic hW S).mp hS)
      ((preservesStates_iff_stochastic hW T).mp hT) hST
  · rintro ⟨σ, rfl⟩
    refine ⟨preservesStates_of_stochastic (permMatrix_isStochastic σ),
      σ⁻¹.permMatrix ℚ, preservesStates_of_stochastic (permMatrix_isStochastic _), ?_⟩
    rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- `WDP-CH18-P02`, bundled: for `W > 0`, preserving states of mass `W` is
column-stochasticity, and reversibility within those states is being a
permutation matrix. -/
theorem nonnegative_weights_force_permutations {W : ℚ} (hW : 0 < W) (T : Matrix ι ι ℚ) :
    (PreservesStates W T ↔ IsStochastic T) ∧
      ((PreservesStates W T ∧ ∃ S, PreservesStates W S ∧ S * T = 1) ↔
        ∃ σ : Equiv.Perm ι, T = σ.permMatrix ℚ) :=
  ⟨preservesStates_iff_stochastic hW T, reversible_iff_permutation hW T⟩

/-- A permutation update relabels the weight: `(σ.permMatrix w)_q = w (σ q)`.
Mathlib's `σ.permMatrix` sends `e_q` to `e_{σ⁻¹ q}`, so it is the prose's
`P_{σ⁻¹}`. -/
theorem permutation_update_relabels (σ : Equiv.Perm ι) (w : ι → ℚ) :
    σ.permMatrix ℚ *ᵥ w = w ∘ σ :=
  permMatrix_mulVec σ

/-- The preservation clauses of the permutation isometry of `QuantumImports`,
on every finite carrier: a permutation matrix over `ℤ` preserves the standard
form, the total mass and the `ℓ¹` norm. -/
theorem permutation_isometry_int (σ : Equiv.Perm ι) (u v : ι → ℤ) :
    (σ.permMatrix ℤ *ᵥ u) ⬝ᵥ (σ.permMatrix ℤ *ᵥ v) = u ⬝ᵥ v ∧
      ∑ i, (σ.permMatrix ℤ *ᵥ u) i = ∑ i, u i ∧
      ∑ i, ((σ.permMatrix ℤ *ᵥ u) i).natAbs = ∑ i, (u i).natAbs := by
  simp only [permMatrix_mulVec, dotProduct, Function.comp]
  exact ⟨Equiv.sum_comp σ (fun i => u i * v i), Equiv.sum_comp σ u,
    Equiv.sum_comp σ (fun i => (u i).natAbs)⟩

end Positive

/-! ## `WDP-CH18-P03`: signed weights break the corner -/

section Signed

/-- A mass-preserving shear over `ℚ`. -/
def signedShear : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; -1, 0]

/-- Its inverse, also mass-preserving. -/
def signedShearInv : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 2]

/-- `WDP-CH18-P03`. With signed weights, total mass and invertibility do not
force a permutation: the shear and its inverse both preserve total mass, the
shear is not a permutation matrix, and it sends the basis weight `(1, 0)` to
the signed weight `(2, -1)`. -/
theorem signed_weights_break_the_corner :
    (∀ w : Fin 2 → ℚ, ∑ i, (signedShear *ᵥ w) i = ∑ i, w i) ∧
      (∀ w : Fin 2 → ℚ, ∑ i, (signedShearInv *ᵥ w) i = ∑ i, w i) ∧
      signedShearInv * signedShear = 1 ∧
      (∀ σ : Equiv.Perm (Fin 2), signedShear ≠ σ.permMatrix ℚ) ∧
      signedShear *ᵥ ![1, 0] = ![2, -1] := by
  refine ⟨fun w => ?_, fun w => ?_, ?_, fun σ h => ?_, ?_⟩
  · simp [signedShear, Fin.sum_univ_two, mulVec, dotProduct]
    ring
  · simp [signedShearInv, Fin.sum_univ_two, mulVec, dotProduct]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signedShear, signedShearInv, mul_apply, Fin.sum_univ_two]
  · have h00 := congrFun (congrFun h 0) 0
    simp only [signedShear, PEquiv.toMatrix_apply] at h00
    split_ifs at h00 <;> norm_num at h00
  · ext i
    fin_cases i <;> simp [signedShear, mulVec, dotProduct, Fin.sum_univ_two]

end Signed

/-! ## `WDP-CH18-P04`: unitaries over `ℤ[i]` are monomial -/

section Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase-blind quadratic readout of Axiom W6 over `ℤ[i]`:
`π(v)_q = N(v_q) = |v_q|²`. -/
def readout (v : ι → GaussianInt) : ι → ℤ :=
  fun q => (v q).norm

theorem star_mul_self_eq_norm (z : GaussianInt) : star z * z = (z.norm : GaussianInt) := by
  rw [Zsqrtd.norm_eq_mul_conj, mul_comm]

theorem gaussian_norm_nonneg (z : GaussianInt) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by norm_num) z

/-- The units of `ℤ[i]` are exactly `1`, `-1`, `i` and `-i`. -/
theorem gaussian_unit_cases {z : GaussianInt} (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  have hn : z.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mpr hz
  rw [Zsqrtd.norm_def] at hn
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg z.im]
  have him : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg z.re]
  obtain ⟨re, im⟩ := z
  simp only at hn hre him ⊢
  obtain ⟨hre1, hre2⟩ := hre
  obtain ⟨him1, him2⟩ := him
  interval_cases re <;> interval_cases im <;> simp_all <;> decide

/-- Each column of a unitary over `ℤ[i]` has exactly one nonzero entry, and
that entry is a unit. -/
theorem unitary_column {U : Matrix ι ι GaussianInt} (hU : Uᴴ * U = 1) (j : ι) :
    ∃ k, IsUnit (U k j) ∧ ∀ i, i ≠ k → U i j = 0 := by
  have h := congrFun (congrFun hU j) j
  rw [mul_apply, one_apply_eq] at h
  simp only [conjTranspose_apply, star_mul_self_eq_norm] at h
  rw [← Int.cast_sum] at h
  have hsum : ∑ k, (U k j).norm = 1 := by exact_mod_cast h
  obtain ⟨k, hk⟩ : ∃ k, (U k j).norm ≠ 0 := by
    by_contra hne
    push Not at hne
    simp [hne] at hsum
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => (U i j).norm) (Finset.mem_univ k)
  rw [hsum] at hsplit
  have hkpos : 0 < (U k j).norm := lt_of_le_of_ne (gaussian_norm_nonneg _) (Ne.symm hk)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase k, (U i j).norm :=
    Finset.sum_nonneg fun i _ => gaussian_norm_nonneg _
  have hzero : ∑ i ∈ Finset.univ.erase k, (U i j).norm = 0 := by omega
  have hone : (U k j).norm = 1 := by omega
  refine ⟨k, (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mp hone, fun i hik => ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gaussian_norm_nonneg (U i j))).mp
    hzero i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
  exact (Zsqrtd.norm_eq_zero_iff (by norm_num) _).mp hi

/-- `WDP-CH18-P04`. Every unitary over `ℤ[i]` is monomial: a permutation of
rows with a unit (`±1` or `±i`) in each column. -/
theorem gaussian_unitary_is_monomial {U : Matrix ι ι GaussianInt} (hU : Uᴴ * U = 1) :
    ∃ (σ : Equiv.Perm ι) (u : ι → GaussianInt), (∀ j, IsUnit (u j)) ∧
      ∀ i j, U i j = if i = σ j then u j else 0 := by
  choose f hunit hzero using unitary_column hU
  have hinj : Function.Injective f := by
    intro j j' hjj'
    by_contra hne
    have h := congrFun (congrFun hU j) j'
    rw [mul_apply, one_apply_ne hne,
      Finset.sum_eq_single (f j)
        (fun b _ hb => by simp [conjTranspose_apply, hzero j b hb]) (by simp)] at h
    simp only [conjTranspose_apply] at h
    have hunit' : IsUnit (U (f j) j') := hjj' ▸ hunit j'
    exact ((hunit j).star.mul hunit').ne_zero h
  let σ := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨σ, fun j => U (f j) j, hunit, fun i j => ?_⟩
  simp only [σ, Equiv.ofBijective_apply]
  split_ifs with h
  · rw [h]
  · exact hzero j i h

/-- A monomial matrix with unit entries moves the readout by its permutation. -/
theorem readout_of_monomial {U : Matrix ι ι GaussianInt} {σ : Equiv.Perm ι}
    {u : ι → GaussianInt} (hu : ∀ j, IsUnit (u j))
    (hU' : ∀ i j, U i j = if i = σ j then u j else 0) (v : ι → GaussianInt) :
    readout (U *ᵥ v) = readout v ∘ σ.symm := by
  funext i
  have hentry : (U *ᵥ v) i = u (σ.symm i) * v (σ.symm i) := by
    simp only [mulVec, dotProduct, hU']
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro b _ hb
      rw [if_neg, zero_mul]
      intro h
      exact hb (by rw [h, Equiv.symm_apply_apply])
    · simp
  have hnorm : (u (σ.symm i)).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr (hu _)
  simp only [readout, Function.comp, hentry, Zsqrtd.norm_mul, hnorm, one_mul]

/-- A unitary over `ℤ[i]` moves the readout by a permutation. -/
theorem gaussian_unitary_readout {U : Matrix ι ι GaussianInt} (hU : Uᴴ * U = 1) :
    ∃ σ : Equiv.Perm ι, ∀ v, readout (U *ᵥ v) = readout v ∘ σ.symm := by
  obtain ⟨σ, u, hu, hU'⟩ := gaussian_unitary_is_monomial hU
  exact ⟨σ, readout_of_monomial hu hU'⟩

/-- No unitary over `ℤ[i]` separates two vectors with the same readout. -/
theorem gaussian_unitary_preserves_readout_fibres {U : Matrix ι ι GaussianInt}
    (hU : Uᴴ * U = 1) {v v' : ι → GaussianInt} (h : readout v = readout v') :
    readout (U *ᵥ v) = readout (U *ᵥ v') := by
  obtain ⟨σ, hσ⟩ := gaussian_unitary_readout hU
  rw [hσ, hσ, h]

/-- `WDP-CH18-P04`, bundled: a unitary over `ℤ[i]` is monomial with entries
`±1` or `±i` in the rows of one permutation `σ`, it moves the readout by that
same `σ`, and it separates no readout fibre. -/
theorem unitary_package_is_classical {U : Matrix ι ι GaussianInt} (hU : Uᴴ * U = 1) :
    ∃ (σ : Equiv.Perm ι) (u : ι → GaussianInt),
      (∀ j, u j = 1 ∨ u j = -1 ∨ u j = ⟨0, 1⟩ ∨ u j = ⟨0, -1⟩) ∧
      (∀ i j, U i j = if i = σ j then u j else 0) ∧
      (∀ v, readout (U *ᵥ v) = readout v ∘ σ.symm) ∧
      ∀ v v', readout v = readout v' → readout (U *ᵥ v) = readout (U *ᵥ v') := by
  obtain ⟨σ, u, hu, hU'⟩ := gaussian_unitary_is_monomial hU
  refine ⟨σ, u, fun j => gaussian_unit_cases (hu j), hU', readout_of_monomial hu hU',
    fun v v' h => ?_⟩
  rw [readout_of_monomial hu hU', readout_of_monomial hu hU', h]

/-- Along any finite run of unitary updates over `ℤ[i]`, the readout is the
initial readout relabelled by one permutation: the run is a deterministic
reversible classical model on the carrier. -/
theorem gaussian_run_readout (Us : List (Matrix ι ι GaussianInt))
    (hUs : ∀ U ∈ Us, Uᴴ * U = 1) :
    ∃ τ : Equiv.Perm ι, ∀ v, readout (Us.foldr (fun U w => U *ᵥ w) v) = readout v ∘ τ.symm := by
  induction Us with
  | nil => exact ⟨1, fun v => rfl⟩
  | cons U Us ih =>
    obtain ⟨τ, hτ⟩ := ih fun V hV => hUs V (List.mem_cons_of_mem U hV)
    obtain ⟨σ, hσ⟩ := gaussian_unitary_readout (hUs U List.mem_cons_self)
    refine ⟨σ * τ, fun v => ?_⟩
    rw [List.foldr_cons, hσ, hτ]
    rfl

end Gaussian

/-! ## `WDP-CH18-P05`: where the corner ends -/

section Boundary

/-- The unnormalized Hadamard matrix of `H010`, over `ℤ[i]`. -/
def hadamard : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 1, -1]

theorem hadamard_similitude : hadamardᴴ * hadamard = !![2, 0; 0, 2] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> decide

theorem hadamard_separates_fibre :
    readout ![(1 : GaussianInt), 1] = readout ![1, -1] ∧
      readout (hadamard *ᵥ ![1, 1]) ≠ readout (hadamard *ᵥ ![1, -1]) := by
  refine ⟨?_, fun h => ?_⟩
  · ext i
    fin_cases i <;> simp [readout]
  · have h0 := congrFun h 0
    simp [readout, hadamard, mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- The Hadamard mixer is not a unitary over `ℤ[i]`: by `WDP-CH18-P04` no
unitary separates a readout fibre, and `hadamard` does. -/
theorem hadamard_not_unitary : hadamardᴴ * hadamard ≠ 1 := fun h =>
  hadamard_separates_fibre.2
    (gaussian_unitary_preserves_readout_fibres h hadamard_separates_fibre.1)

/-- A rational rotation with entries in `ℤ[1/5]`. -/
def pythagoreanRotation : Matrix (Fin 2) (Fin 2) ℚ := !![3/5, -4/5; 4/5, 3/5]

/-- The squared readout over `ℚ`. -/
def squareReadout (v : Fin 2 → ℚ) : Fin 2 → ℚ := fun q => v q ^ 2

/-- Over `ℤ[1/5]` a genuine isometry separates the sign fibre that the
Hadamard similitude separates over `ℤ`. -/
theorem pythagorean_rotation_separates_fibre :
    pythagoreanRotationᵀ * pythagoreanRotation = 1 ∧
      (∀ i j, ∃ a : ℤ, pythagoreanRotation i j = a / 5) ∧
      squareReadout ![1, 1] = squareReadout ![1, -1] ∧
      squareReadout (pythagoreanRotation *ᵥ ![1, 1]) = ![1/25, 49/25] ∧
      squareReadout (pythagoreanRotation *ᵥ ![1, -1]) = ![49/25, 1/25] := by
  refine ⟨?_, fun i j => ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pythagoreanRotation, mul_apply, Fin.sum_univ_two] <;> norm_num
  · fin_cases i <;> fin_cases j
    · exact ⟨3, by simp [pythagoreanRotation]⟩
    · exact ⟨-4, by simp [pythagoreanRotation]⟩
    · exact ⟨4, by simp [pythagoreanRotation]⟩
    · exact ⟨3, by simp [pythagoreanRotation]⟩
  · ext i
    fin_cases i <;> simp [squareReadout]
  · ext i
    fin_cases i <;>
      simp [squareReadout, pythagoreanRotation, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i
    fin_cases i <;>
      simp [squareReadout, pythagoreanRotation, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The Gaussian rationals `ℚ(i)`, as `ℚ[ω]` with `ω² = -1`. -/
abbrev GaussRat := QuadraticAlgebra ℚ (-1) 0

/-- The readout `|z|² = re² + im²` over `ℚ(i)`. -/
def gaussRatReadout (v : Fin 2 → GaussRat) : Fin 2 → ℚ :=
  fun q => (v q).re ^ 2 + (v q).im ^ 2

/-- `½ !![1+i, 1-i; 1-i, 1+i]`. -/
def halfMixer : Matrix (Fin 2) (Fin 2) GaussRat :=
  !![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩; ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩]

/-- Over `ℤ[i][1/2]` a unitary separates the phase fibre of `(1, 1)` and
`(1, i)`. It is also a unitary square root of the toggle `!![0, 1; 1, 0]`,
which has no square root among report permutations (`import7_unforced`). -/
theorem half_mixer_separates_fibre :
    halfMixerᴴ * halfMixer = 1 ∧
      halfMixer * halfMixer = !![0, 1; 1, 0] ∧
      (∀ i j, ∃ a b : ℤ, halfMixer i j = ⟨a / 2, b / 2⟩) ∧
      gaussRatReadout ![1, 1] = gaussRatReadout ![1, ⟨0, 1⟩] ∧
      gaussRatReadout (halfMixer *ᵥ ![1, 1]) = ![1, 1] ∧
      gaussRatReadout (halfMixer *ᵥ ![1, ⟨0, 1⟩]) = ![2, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      ext <;> simp [halfMixer, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> norm_num
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      ext <;> simp [halfMixer, mul_apply, Fin.sum_univ_two,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, 1, by simp [halfMixer]⟩
    · exact ⟨1, -1, by simp [halfMixer]⟩
    · exact ⟨1, -1, by simp [halfMixer]⟩
    · exact ⟨1, 1, by simp [halfMixer]⟩
  · ext i
    fin_cases i <;> simp [gaussRatReadout, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · ext i
    fin_cases i <;>
      simp [gaussRatReadout, halfMixer, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i
    fin_cases i <;>
      simp [gaussRatReadout, halfMixer, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- `WDP-CH18-P05`, bundled: the Hadamard mixer is a similitude that separates a
readout fibre and is not a unitary over `ℤ[i]`, while unitaries over
`ℤ[1/5]` and `ℤ[i][1/2]` separate readout fibres; the second is also a unitary
square root of the toggle. -/
theorem classical_corner_ends :
    hadamardᴴ * hadamard = !![2, 0; 0, 2] ∧
      (readout ![(1 : GaussianInt), 1] = readout ![1, -1] ∧
        readout (hadamard *ᵥ ![1, 1]) ≠ readout (hadamard *ᵥ ![1, -1])) ∧
      hadamardᴴ * hadamard ≠ 1 ∧
      (pythagoreanRotationᵀ * pythagoreanRotation = 1 ∧
        (∀ i j, ∃ a : ℤ, pythagoreanRotation i j = a / 5) ∧
        squareReadout ![1, 1] = squareReadout ![1, -1] ∧
        squareReadout (pythagoreanRotation *ᵥ ![1, 1]) = ![1/25, 49/25] ∧
        squareReadout (pythagoreanRotation *ᵥ ![1, -1]) = ![49/25, 1/25]) ∧
      (halfMixerᴴ * halfMixer = 1 ∧
        halfMixer * halfMixer = !![0, 1; 1, 0] ∧
        (∀ i j, ∃ a b : ℤ, halfMixer i j = ⟨a / 2, b / 2⟩) ∧
        gaussRatReadout ![1, 1] = gaussRatReadout ![1, ⟨0, 1⟩] ∧
        gaussRatReadout (halfMixer *ᵥ ![1, 1]) = ![1, 1] ∧
        gaussRatReadout (halfMixer *ᵥ ![1, ⟨0, 1⟩]) = ![2, 0]) :=
  ⟨hadamard_similitude, hadamard_separates_fibre, hadamard_not_unitary,
    pythagorean_rotation_separates_fibre, half_mixer_separates_fibre⟩

end Boundary

end WitnessedDifference.ClassicalCorner


import Mathlib
import WitnessedDifference.ClassicalCorner
import WitnessedDifference.EmpiricalModel

/-!
# The strengthened package S: stochastic updates and classical instruments

`ClassicalCorner` proves outcome (a) of `WDP-CH18-O01` for updates that are
reversible within the states. This module removes the reversibility and adds
the measurement layer. The package S consists of W1, W2, W3⁺ (pointwise
nonnegative weights), W4′ (linear updates that send states to states, with no
reversibility required), W6′ (classical instruments) and W7 (joint runs: the
empirical model has a nonnegative global section). S is not a strengthening of
W1–W6: it omits W5, replaces W6 by W6′ and drops the reversibility of W4.

* `WDP-CH18-P07`. State-preserving updates are the column-stochastic
  matrices; they are closed under composition and contain the identity. The
  deterministic ones, whose entries are `0` or `1`, are exactly the updates
  `funMatrix f` induced by a function `f`, and every presentation map is one.
  Every stochastic update is a mixture of function updates with weights
  `∏ j, T (f j) j`, which are nonnegative and sum to one. The units are the
  permutations (`ClassicalCorner`).
* `WDP-CH18-P08`. For a classical instrument, a family of nonnegative matrices
  whose sum is column-stochastic, the law of an outcome word is nonnegative,
  sums to the mass over all words of a given length, and is consistent under
  dropping the last outcome. On a cover, W7 gives the classical bound
  `CHSH ≤ 2`; without W7 a compatible model with `CHSH = 4` exists, and
  without W3⁺ the signed shear is mass-preserving and invertible but not a
  permutation.

No declaration here derives quantum theory. Every statement is finite and
exact over `ℚ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.ClassicalPackage

open Matrix Finset

/-! ## `WDP-CH18-P07`: stochastic updates -/

section Kernels

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A stochastic update from carrier `α` to carrier `β`: nonnegative entries,
every column summing to one. On a square carrier this is
`ClassicalCorner.IsStochastic`. -/
def IsKernel (T : Matrix β α ℚ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ j, ∑ i, T i j = 1

theorem isKernel_iff_isStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℚ) : IsKernel T ↔ ClassicalCorner.IsStochastic T :=
  Iff.rfl

theorem isKernel_one : IsKernel (1 : Matrix α α ℚ) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · by_cases h : i = j <;> simp [one_apply, h]
  · simp [one_apply]

theorem isKernel_mul {S : Matrix γ β ℚ} {T : Matrix β α ℚ} (hS : IsKernel S)
    (hT : IsKernel T) : IsKernel (S * T) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hS.1 i k) (hT.1 k j)
  · simp only [mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hS.2, one_mul]
    exact hT.2 j

/-- The update induced by a function `f`: the column of `j` is the basis vector
of `f j`. -/
def funMatrix (f : α → β) : Matrix β α ℚ :=
  fun i j => if i = f j then 1 else 0

theorem funMatrix_isKernel (f : α → β) : IsKernel (funMatrix f) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · simp only [funMatrix]
    split_ifs <;> norm_num
  · simp [funMatrix]

theorem funMatrix_mul (g : β → γ) (f : α → β) :
    funMatrix g * funMatrix f = funMatrix (g ∘ f) := by
  ext i j
  simp only [mul_apply, funMatrix, Function.comp]
  rw [Finset.sum_eq_single (f j)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem funMatrix_id : funMatrix (id : α → α) = 1 := by
  ext i j
  simp [funMatrix, one_apply, eq_comm]

/-- A function update pushes a weight forward along the function: presentation
maps act this way on weights. -/
theorem funMatrix_mulVec (f : α → β) (p : α → ℚ) (i : β) :
    (funMatrix f *ᵥ p) i = ∑ j ∈ univ.filter (fun j => f j = i), p j := by
  simp only [mulVec, dotProduct, funMatrix]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f j = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem funMatrix_preserves_mass (f : α → β) (p : α → ℚ) :
    ∑ i, (funMatrix f *ᵥ p) i = ∑ j, p j := by
  simp only [funMatrix_mulVec]
  rw [← Finset.sum_fiberwise (s := univ) (g := f) (f := p)]

/-- The deterministic updates are exactly the function updates: a stochastic
update whose entries are all `0` or `1`. -/
theorem deterministic_iff (T : Matrix β α ℚ) :
    (IsKernel T ∧ ∀ i j, T i j = 0 ∨ T i j = 1) ↔ ∃ f : α → β, T = funMatrix f := by
  constructor
  · rintro ⟨⟨_, hcol⟩, h01⟩
    have hex : ∀ j, ∃ a, ∀ i, T i j = if i = a then 1 else 0 := by
      intro j
      have hcard : (univ.filter (fun i => T i j = 1)).card = 1 := by
        have h1 : ∑ i, T i j = ((univ.filter (fun i => T i j = 1)).card : ℚ) := by
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases h01 i j with h | h <;> simp [h]
        have := hcol j
        rw [h1] at this
        exact_mod_cast this
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      refine ⟨a, fun i => ?_⟩
      have hmem : ∀ i, T i j = 1 ↔ i = a := by
        intro i
        have := congrArg (i ∈ ·) ha
        simpa using this
      by_cases hia : i = a
      · rw [if_pos hia]; exact (hmem i).mpr hia
      · rcases h01 i j with h | h
        · simp [hia, h]
        · exact absurd ((hmem i).mp h) hia
    choose f hf using hex
    exact ⟨f, by ext i j; exact hf j i⟩
  · rintro ⟨f, rfl⟩
    refine ⟨funMatrix_isKernel f, fun i j => ?_⟩
    simp only [funMatrix]
    split_ifs <;> simp

/-- The weight of the function `f` in the mixture decomposition of `T`. -/
def funWeight (T : Matrix β α ℚ) (f : α → β) : ℚ :=
  ∏ j, T (f j) j

theorem funWeight_nonneg {T : Matrix β α ℚ} (hT : IsKernel T) (f : α → β) :
    0 ≤ funWeight T f :=
  Finset.prod_nonneg fun j _ => hT.1 (f j) j

theorem sum_funWeight {T : Matrix β α ℚ} (hT : IsKernel T) :
    ∑ f : α → β, funWeight T f = 1 := by
  have h := Finset.prod_univ_sum (fun _ : α => (univ : Finset β)) (fun j i => T i j)
  rw [Fintype.piFinset_univ] at h
  have h2 : ∏ j, ∑ i, T i j = 1 := by simp [hT.2]
  rw [← h2, h]
  rfl

/-- `WDP-CH18-P07`. Every stochastic update is a mixture of function updates,
with weights `∏ j, T (f j) j`. -/
theorem mixture_of_functions {T : Matrix β α ℚ} (hT : IsKernel T) :
    T = ∑ f : α → β, funWeight T f • funMatrix f := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, funMatrix, funWeight]
  have hterm : ∀ f : α → β,
      (∏ j, T (f j) j) * (if i = f k then (1 : ℚ) else 0) =
        ∏ j, (T (f j) j * (if j = k then (if i = f j then (1 : ℚ) else 0) else 1)) := by
    intro f
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' ]
    simp
  simp_rw [hterm]
  have h := Finset.prod_univ_sum (fun _ : α => (univ : Finset β))
    (fun j i' => T i' j * (if j = k then (if i = i' then (1 : ℚ) else 0) else 1))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  rw [Finset.prod_eq_single k]
  · simp
  · intro j _ hj
    simp only [hj, if_false, mul_one]
    exact hT.2 j
  · simp

/-- `WDP-CH18-P07`, bundled. State-preserving updates of a square carrier are
closed under composition and contain the identity; the deterministic ones are
the function updates; and every stochastic update is a mixture of function
updates whose weights are nonnegative and sum to one. -/
theorem stochastic_updates_are_mixtures_of_functions :
    (IsKernel (1 : Matrix α α ℚ)) ∧
      (∀ (S T : Matrix α α ℚ), IsKernel S → IsKernel T → IsKernel (S * T)) ∧
      (∀ T : Matrix β α ℚ, (IsKernel T ∧ ∀ i j, T i j = 0 ∨ T i j = 1) ↔
        ∃ f : α → β, T = funMatrix f) ∧
      (∀ T : Matrix β α ℚ, IsKernel T →
        T = ∑ f : α → β, funWeight T f • funMatrix f ∧
          (∀ f, 0 ≤ funWeight T f) ∧ ∑ f : α → β, funWeight T f = 1) :=
  ⟨isKernel_one, fun _ _ hS hT => isKernel_mul hS hT, deterministic_iff,
    fun _ hT => ⟨mixture_of_functions hT, funWeight_nonneg hT, sum_funWeight hT⟩⟩

end Kernels

/-! ## `WDP-CH18-P08`: classical instruments -/

section Instruments

variable {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]

/-- A classical instrument (W6′): one nonnegative update per outcome, whose sum
is column-stochastic. -/
structure Instrument (ι O : Type*) [Fintype ι] [DecidableEq ι] [Fintype O] where
  T : O → Matrix ι ι ℚ
  nonneg : ∀ o i j, 0 ≤ T o i j
  complete : IsKernel (∑ o, T o)

/-- The unnormalized state after the outcome word, applied first outcome first. -/
def Instrument.run (I : Instrument ι O) : List O → (ι → ℚ) → (ι → ℚ)
  | [], p => p
  | o :: l, p => I.run l (I.T o *ᵥ p)

/-- The law of an outcome word on the state `p`: the mass left after the run. -/
def Instrument.law (I : Instrument ι O) (l : List O) (p : ι → ℚ) : ℚ :=
  ∑ i, I.run l p i

theorem Instrument.run_nonneg (I : Instrument ι O) (l : List O) :
    ∀ p : ι → ℚ, (∀ i, 0 ≤ p i) → ∀ i, 0 ≤ I.run l p i := by
  induction l with
  | nil => intro p hp; exact hp
  | cons o l ih =>
    intro p hp
    refine ih _ (fun i => ?_)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (I.nonneg o i j) (hp j)

theorem Instrument.law_nonneg (I : Instrument ι O) (l : List O) {p : ι → ℚ}
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ I.law l p :=
  Finset.sum_nonneg fun i _ => I.run_nonneg l p hp i

theorem Instrument.run_append (I : Instrument ι O) (l : List O) (o : O) :
    ∀ p : ι → ℚ, I.run (l ++ [o]) p = I.T o *ᵥ I.run l p := by
  induction l with
  | nil => intro p; rfl
  | cons o' l ih => intro p; exact ih _

/-- The outcomes of one step exhaust the mass: `∑ o, mass (T o p) = mass p`. -/
theorem Instrument.sum_step (I : Instrument ι O) (q : ι → ℚ) :
    ∑ o, ∑ i, (I.T o *ᵥ q) i = ∑ i, q i := by
  have h : ∀ j, ∑ o, ∑ i, I.T o i j = 1 := by
    intro j
    rw [Finset.sum_comm]
    simpa [Matrix.sum_apply] using I.complete.2 j
  calc ∑ o, ∑ i, (I.T o *ᵥ q) i
      = ∑ o, ∑ i, ∑ j, I.T o i j * q j := by
        simp [mulVec, dotProduct]
    _ = ∑ j, (∑ o, ∑ i, I.T o i j) * q j := by
        simp_rw [Finset.sum_mul]
        calc _ = ∑ o, ∑ j, ∑ i, I.T o i j * q j :=
              Finset.sum_congr rfl fun o _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ j, q j := by simp [h]

/-- Consistency: dropping the last outcome recovers the law of the prefix. -/
theorem Instrument.law_consistent (I : Instrument ι O) (l : List O) (p : ι → ℚ) :
    ∑ o, I.law (l ++ [o]) p = I.law l p := by
  simp only [Instrument.law, I.run_append]
  exact I.sum_step _

/-- Normalization: over all outcome words of length `n` the laws add up to the
mass of the initial state. -/
theorem Instrument.law_total (I : Instrument ι O) (n : ℕ) :
    ∀ p : ι → ℚ, ∑ w : Fin n → O, I.law (List.ofFn w) p = ∑ i, p i := by
  induction n with
  | zero =>
    intro p
    simp [Instrument.law, Instrument.run]
  | succ n ih =>
    intro p
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => O)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ (o : O) (w : Fin n → O),
        I.law (o :: List.ofFn w) p = I.law (List.ofFn w) (I.T o *ᵥ p) := fun _ _ => rfl
    simp_rw [this]
    simp_rw [ih]
    exact I.sum_step p

end Instruments

/-! ## `WDP-CH18-P08`: the package and its sharpness -/

open WitnessedDifference.Empirical in
/-- `WDP-CH18-P08`. Under the strengthened package S the observer and
measurement layers are classical: the outcome law of every classical instrument
is a probability law (nonnegative, consistent, normalized), and every
noncontextual model on the CHSH cover has `CHSH ≤ 2`. The hypotheses are
needed. Without W7 the PR box is a compatible model with `CHSH = 4` and no
nonnegative global section; without W3⁺ the signed shear preserves mass, has a
mass-preserving inverse, and is not a permutation. -/
theorem classical_package_and_sharpness :
    (∀ {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O] (I : Instrument ι O)
        (p : ι → ℚ), (∀ i, 0 ≤ p i) →
        (∀ l, 0 ≤ I.law l p) ∧ (∀ l, ∑ o, I.law (l ++ [o]) p = I.law l p) ∧
          ∀ n, ∑ w : Fin n → O, I.law (List.ofFn w) p = ∑ i, p i) ∧
      (∀ weight : ∀ xy, (chshContext xy → Bool) → ℚ,
        IsNoncontextual chshContext weight → chsh weight ≤ 2) ∧
      (IsGlobalSection chshContext prWeight prSigned ∧
        ¬ IsNoncontextual chshContext prWeight ∧ chsh prWeight = 4) ∧
      ((∀ w : Fin 2 → ℚ, ∑ i, (ClassicalCorner.signedShear *ᵥ w) i = ∑ i, w i) ∧
        ClassicalCorner.signedShearInv * ClassicalCorner.signedShear = 1 ∧
        (∀ σ : Equiv.Perm (Fin 2), ClassicalCorner.signedShear ≠ σ.permMatrix ℚ)) := by
  refine ⟨fun I p hp => ⟨fun l => I.law_nonneg l hp, fun l => I.law_consistent l p,
      fun n => I.law_total n p⟩, fun _ h => chsh_le_two_of_noncontextual h, ?_, ?_⟩
  · exact ⟨prBox_signed_not_nonneg.1, prBox_signed_not_nonneg.2.2, chsh_prBox⟩
  · obtain ⟨h1, _, h3, h4, _⟩ := ClassicalCorner.signed_weights_break_the_corner
    exact ⟨h1, h3, h4⟩

end WitnessedDifference.ClassicalPackage


import Mathlib
import WitnessedDifference.ClassicalPackage
import WitnessedDifference.EmpiricalModel

/-!
# A composition principle for two finite systems

`WDP-CH19-O02` asks for a composition principle for two systems, its
consistency with the observer architecture, and the countermodels it excludes.
Primitive difference does not choose among Cartesian, tensor and constrained
composites. This module states a composition principle that needs no import
and proves what its clauses do and do not decide.

The composition principle CP has three clauses:

* (T) injective tagging: the composite report determines both local reports;
* (NS) no-signalling: a complete local instrument, summed over its outcomes,
  preserves the other side's marginal, and on the CHSH product cover this is compatibility on
  overlaps;
* (B) bilinear positivity: a composite state is a bilinear form on product
  effects that is nonnegative and normalized. It is formulated here for
  classical carriers only.

* `WDP-CH19-P08`. A composite tagging has local decoders for both factors
  exactly when it is injective. The degenerate map `dumpRight`, which forgets
  the left report, has none.
* `WDP-CH19-P09`. For the Cartesian composite, summing a complete local
  instrument `1 ⊗ K_o` over all outcomes preserves the other factor's marginal.
  A selected outcome need not preserve it. A presentation map on one
  factor lifts to the composite and commutes with marginalization.
* `WDP-CH19-P10`. For classical carriers, clause (B) forces the composite
  state to be a joint distribution on the Cartesian product, uniquely. On the
  CHSH product cover the PR box satisfies (NS), is compatible, and is not
  noncontextual: clauses (T) and (NS) alone do not exclude it. Clause (B) is not
  formulated for its nonclassical factors, so its status under CP is undecided.

Nothing here excludes the PR box or derives the Hilbert tensor product
(import 5). This file declares no synthetic axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.Composition

open Matrix Finset

/-! ## `WDP-CH19-P08`: injective tagging -/

section Tagging

variable {A B C : Type*}

/-- The tagging that forgets the left report. -/
def dumpRight : A × B → B := Prod.snd

/-- A composite tagging has local decoders for both factors. -/
def LocallyRecoverable (c : A × B → C) : Prop :=
  ∃ (dA : C → A) (dB : C → B), ∀ a b, dA (c (a, b)) = a ∧ dB (c (a, b)) = b

theorem injective_of_locallyRecoverable {c : A × B → C} (h : LocallyRecoverable c) :
    Function.Injective c := by
  obtain ⟨dA, dB, hd⟩ := h
  rintro ⟨a, b⟩ ⟨a', b'⟩ hc
  have h1 := (hd a b).1
  have h2 := (hd a b).2
  have h3 := (hd a' b').1
  have h4 := (hd a' b').2
  rw [hc] at h1 h2
  exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)

theorem locallyRecoverable_of_injective [Nonempty A] [Nonempty B] {c : A × B → C}
    (h : Function.Injective c) : LocallyRecoverable c := by
  classical
  refine ⟨fun x => (Function.invFun c x).1, fun x => (Function.invFun c x).2,
    fun a b => ?_⟩
  have := Function.leftInverse_invFun h (a, b)
  simp [this]

/-- `WDP-CH19-P08`. A composite tagging has local decoders for both factors
exactly when it is injective. -/
theorem locallyRecoverable_iff_injective [Nonempty A] [Nonempty B] (c : A × B → C) :
    LocallyRecoverable c ↔ Function.Injective c :=
  ⟨injective_of_locallyRecoverable, locallyRecoverable_of_injective⟩

/-- `WDP-CH19-P08`. The tagging `dumpRight` forgets the left report: with two
distinct left reports it is not injective, so it has no local decoders. -/
theorem dumpRight_not_recoverable [Nontrivial A] [Nonempty B] :
    ¬ LocallyRecoverable (dumpRight : A × B → B) := by
  intro h
  have hi := injective_of_locallyRecoverable h
  obtain ⟨a, a', hne⟩ := exists_pair_ne A
  obtain ⟨b⟩ := ‹Nonempty B›
  exact hne (congrArg Prod.fst (hi (a₁ := (a, b)) (a₂ := (a', b)) rfl))

end Tagging

/-! ## `WDP-CH19-P09`: no-signalling and observer compatibility -/

section NoSignalling

variable {A B O : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype O]

/-- The local update `1 ⊗ K` on the second factor of `A × B`. -/
def localRight (K : Matrix B B ℚ) : Matrix (A × B) (A × B) ℚ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℚ) K

/-- The local update `K ⊗ 1` on the first factor of `A × B`. -/
def localLeft (K : Matrix A A ℚ) : Matrix (A × B) (A × B) ℚ :=
  Matrix.kroneckerMap (· * ·) K (1 : Matrix B B ℚ)

theorem localRight_mulVec (K : Matrix B B ℚ) (p : A × B → ℚ) (a : A) (b' : B) :
    (localRight K *ᵥ p) (a, b') = (K *ᵥ fun b => p (a, b)) b' := by
  simp [localRight, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

theorem localLeft_mulVec (K : Matrix A A ℚ) (p : A × B → ℚ) (a' : A) (b : B) :
    (localLeft K *ᵥ p) (a', b) = (K *ᵥ fun a => p (a, b)) a' := by
  simp [localLeft, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-- `WDP-CH19-P09`. A local classical instrument on the second factor does not
change the marginal of the first: summed over outcomes and post-states, the
weight over `a` is the weight over `a` before. -/
theorem noSignalling_right (I : ClassicalPackage.Instrument B O) (p : A × B → ℚ)
    (a : A) :
    ∑ o, ∑ b', (localRight (A := A) (I.T o) *ᵥ p) (a, b') = ∑ b, p (a, b) := by
  simp_rw [localRight_mulVec]
  exact I.sum_step fun b => p (a, b)

/-- `WDP-CH19-P09`, the symmetric statement for the first factor. -/
theorem noSignalling_left (I : ClassicalPackage.Instrument A O) (p : A × B → ℚ)
    (b : B) :
    ∑ o, ∑ a', (localLeft (B := B) (I.T o) *ᵥ p) (a', b) = ∑ a, p (a, b) := by
  simp_rw [localLeft_mulVec]
  exact I.sum_step fun a => p (a, b)

/-- Two different local instruments on the second factor leave the marginal of
the first factor equal: what the second party does cannot be seen locally. -/
theorem marginal_independent_of_choice (I J : ClassicalPackage.Instrument B O)
    (p : A × B → ℚ) (a : A) :
    ∑ o, ∑ b', (localRight (A := A) (I.T o) *ᵥ p) (a, b') =
      ∑ o, ∑ b', (localRight (A := A) (J.T o) *ᵥ p) (a, b') := by
  rw [noSignalling_right, noSignalling_right]

/-- A presentation map on the first factor lifts to the composite as
`pres ∘ fst`, and pushing forward the first marginal is the first marginal of
the pushforward: the observer of one side commutes with marginalization. -/
theorem presentation_commutes_with_marginal {Q : Type*} [DecidableEq Q]
    (pres : A → Q) (p : A × B → ℚ) (r : Q) :
    ∑ a ∈ univ.filter (fun a => pres a = r), ∑ b, p (a, b) =
      ∑ x ∈ univ.filter (fun x : A × B => pres x.1 = r), p x := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : pres a = r <;> simp [h]

end NoSignalling

/-! ## `WDP-CH19-P10`: classical composites are Cartesian -/

section Classical

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A bilinear form on effect vectors of `A` and `B`. -/
abbrev Bil (A B : Type*) := (A → ℚ) →ₗ[ℚ] (B → ℚ) →ₗ[ℚ] ℚ

/-- The bilinear form of a joint weight. -/
def ofJoint (p : A → B → ℚ) : Bil A B :=
  LinearMap.mk₂ ℚ (fun e f => ∑ a, ∑ b, e a * f b * p a b)
    (fun e e' f => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c e f => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun e f f' => by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c e f => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring)

/-- The weight a bilinear form gives to a pair of indicator effects. -/
def jointOf (ω : Bil A B) (a : A) (b : B) : ℚ :=
  ω (Pi.single a 1) (Pi.single b 1)

theorem ofJoint_apply (p : A → B → ℚ) (e : A → ℚ) (f : B → ℚ) :
    ofJoint p e f = ∑ a, ∑ b, e a * f b * p a b := rfl

theorem jointOf_ofJoint (p : A → B → ℚ) (a : A) (b : B) :
    jointOf (ofJoint p) a b = p a b := by
  simp [jointOf, ofJoint_apply, Pi.single_apply]

/-- A bilinear form is its joint weight on indicator effects. -/
theorem bil_eq_ofJoint (ω : Bil A B) : ω = ofJoint (jointOf ω) := by
  apply LinearMap.ext₂
  intro e f
  have he : e = ∑ a, e a • (Pi.single a (1 : ℚ) : A → ℚ) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  have hf : f = ∑ b, f b • (Pi.single b (1 : ℚ) : B → ℚ) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  rw [ofJoint_apply]
  have h2 : ω e f = ω (∑ a, e a • (Pi.single a (1 : ℚ) : A → ℚ))
      (∑ b, f b • (Pi.single b (1 : ℚ) : B → ℚ)) := by
    rw [← he, ← hf]
  rw [h2]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    jointOf]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- An effect: every value lies in `[0, 1]`. -/
def IsEffect {Q : Type*} (e : Q → ℚ) : Prop := ∀ q, 0 ≤ e q ∧ e q ≤ 1

/-- Clause (B): a composite state is nonnegative on product effects and
normalized on the unit effects. -/
def IsCompositeState (ω : Bil A B) : Prop :=
  (∀ e f, IsEffect e → IsEffect f → 0 ≤ ω e f) ∧ ω (fun _ => 1) (fun _ => 1) = 1

theorem isEffect_single {Q : Type*} [DecidableEq Q] (q : Q) :
    IsEffect (Pi.single q (1 : ℚ) : Q → ℚ) := by
  intro x
  by_cases h : x = q <;> simp [Pi.single_apply, h]

/-- `WDP-CH19-P10`. For classical carriers a composite state is exactly a joint
distribution on `A × B`, and the joint distribution is unique: a bilinear form
that is nonnegative on product effects and normalized is `ofJoint p` for a
unique nonnegative normalized `p`, and conversely. -/
theorem composite_state_iff_joint_distribution (ω : Bil A B) :
    IsCompositeState ω ↔
      ∃ p : A → B → ℚ, (∀ a b, 0 ≤ p a b) ∧ ∑ a, ∑ b, p a b = 1 ∧ ω = ofJoint p := by
  constructor
  · rintro ⟨hpos, hnorm⟩
    refine ⟨jointOf ω, fun a b => hpos _ _ (isEffect_single a) (isEffect_single b),
      ?_, bil_eq_ofJoint ω⟩
    have h := hnorm
    rw [bil_eq_ofJoint ω, ofJoint_apply] at h
    simpa using h
  · rintro ⟨p, hp, hsum, rfl⟩
    refine ⟨fun e f he hf => ?_, by simpa [ofJoint_apply] using hsum⟩
    rw [ofJoint_apply]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (he a).1 (hf b).1) (hp a b)

theorem joint_unique {p q : A → B → ℚ} (h : ofJoint p = ofJoint q) : p = q := by
  funext a b
  rw [← jointOf_ofJoint p a b, ← jointOf_ofJoint q a b, h]

end Classical

/-! ## The PR box on the CHSH product cover -/

open WitnessedDifference.Empirical in
/-- `WDP-CH19-P10`. On the CHSH cover, the contexts `{(0,x), (1,y)}` are the
product cover of two two-setting scenarios. The PR box is compatible, so it
satisfies (NS) on every overlap; it is not noncontextual and has
`CHSH = 4`. So (T) and (NS) alone do not choose the Cartesian composite for
nonclassical factors. -/
theorem no_signalling_does_not_force_the_local_composite :
    Compatible chshContext prWeight ∧ ¬ IsNoncontextual chshContext prWeight ∧
      chsh prWeight = 4 :=
  ⟨prBox.compatible, prBox_signed_not_nonneg.2.2, chsh_prBox⟩

end WitnessedDifference.Composition


import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# A compact-open zero neighborhood on the actual dyadic circle subgroup

We use AddCircle 1 with its quotient norm in turns, not Circle's chordal metric.
The final discreteness statement explicitly assumes the integer classification.
-/

noncomputable section

namespace WitnessedDifference.DyadicCompactOpen

open Topology Filter
open ContinuousMonoidHom

abbrev Turns := AddCircle (1 : ℝ)

def dyadicCircle : AddSubgroup Turns where
  carrier := {x | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have hx : (2 ^ (n + m) : ℕ) • x = 0 := by
      rw [Nat.add_comm, pow_add, mul_smul, hn, smul_zero]
    have hy : (2 ^ (n + m) : ℕ) • y = 0 := by
      rw [pow_add, mul_smul, hm, smul_zero]
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

theorem mem_dyadicCircle_iff (x : Turns) :
    x ∈ dyadicCircle ↔ ∃ n k : ℕ, k < 2 ^ n ∧
      (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : Turns) = x := by
  change (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) ↔ _
  simp_rw [AddCircle.nsmul_eq_zero_iff (pow_pos (by norm_num : 0 < (2 : ℕ)) _)]
  simp

def dyadicPoint (n : ℕ) : dyadicCircle :=
  ⟨((1 / (2 : ℝ) ^ (n + 1) : ℝ) : Turns), by
    refine ⟨n + 1, ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [Nat.cast_pow, mul_one_div_cancel (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]⟩

theorem dyadicPoint_tendsto : Tendsto dyadicPoint atTop (nhds 0) := by
  apply tendsto_subtype_rng.mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).mul_const (1 / 2)
  have hc := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp h
  simpa [dyadicPoint, pow_succ, one_div, inv_pow, mul_comm, Function.comp_def] using hc

def compactTest : Set dyadicCircle := insert 0 (Set.range dyadicPoint)

theorem compactTest_isCompact : IsCompact compactTest :=
  dyadicPoint_tendsto.isCompact_insert_range

abbrev DyadicCharacter := ContinuousAddMonoidHom dyadicCircle Turns

def integerCharacter (j : ℤ) : DyadicCharacter where
  toFun x := j • (x : Turns)
  map_zero' := by simp
  map_add' x y := by simp [smul_add]
  continuous_toFun := continuous_subtype_val.zsmul j

@[simp] theorem integerCharacter_zero : integerCharacter 0 = 0 := by
  apply ContinuousAddMonoidHom.ext
  intro x
  change (0 : ℤ) • (x : Turns) = 0
  exact zero_zsmul _

theorem natural_character_hits_half {j : ℕ} (hj : j ≠ 0) :
    ∃ n : ℕ, dist (integerCharacter j (dyadicPoint n)) 0 = (1 : ℝ) / 2 := by
  obtain ⟨v, m, hm, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd hj
  obtain ⟨k, hk⟩ := hm
  refine ⟨v, ?_⟩
  have hreal : (j : ℝ) * (1 / (2 : ℝ) ^ (v + 1)) = (k : ℝ) + 1 / 2 := by
    rw [hfactor, hk]
    push_cast
    rw [pow_succ]
    field_simp
  rw [dist_zero_right]
  change ‖(j : ℤ) • (((1 / (2 : ℝ) ^ (v + 1)) : ℝ) : Turns)‖ = (1 : ℝ) / 2
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, hreal, AddCircle.coe_add]
  have hkzero : (((k : ℝ) : ℝ) : Turns) = 0 := by
    calc
      (((k : ℝ) : ℝ) : Turns) = k • ((1 : ℝ) : Turns) := by
        simpa only [nsmul_eq_mul, mul_one] using
          (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := k) (x := (1 : ℝ)))
      _ = 0 := by rw [AddCircle.coe_period, smul_zero]
  rw [hkzero, zero_add]
  simpa using AddCircle.norm_half_period_eq (1 : ℝ)

theorem integer_character_hits_half {j : ℤ} (hj : j ≠ 0) :
    ∃ n : ℕ, dist (integerCharacter j (dyadicPoint n)) 0 = (1 : ℝ) / 2 := by
  cases j with
  | ofNat m =>
      exact natural_character_hits_half (fun hm => hj (by simp [hm]))
  | negSucc m =>
      obtain ⟨n, hn⟩ := natural_character_hits_half (Nat.succ_ne_zero m)
      refine ⟨n, ?_⟩
      rw [dist_zero_right] at hn ⊢
      change ‖(Int.negSucc m) • ((dyadicPoint n) : Turns)‖ = (1 : ℝ) / 2
      have heq : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
      rw [heq, neg_smul, norm_neg]
      exact hn

def zeroNeighborhood : Set DyadicCharacter :=
  {χ | Set.MapsTo χ compactTest (Metric.ball 0 (1 / 4))}

theorem zeroNeighborhood_isOpen : IsOpen zeroNeighborhood := by
  exact isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo
    compactTest_isCompact Metric.isOpen_ball)

theorem zero_mem_zeroNeighborhood : (0 : DyadicCharacter) ∈ zeroNeighborhood := by
  intro x _
  norm_num

theorem nonzero_integer_not_mem {j : ℤ} (hj : j ≠ 0) :
    integerCharacter j ∉ zeroNeighborhood := by
  intro h
  obtain ⟨n, hn⟩ := integer_character_hits_half hj
  have hm := h (Set.mem_insert_of_mem 0 (Set.mem_range_self n))
  change dist (integerCharacter j (dyadicPoint n)) 0 < (1 : ℝ) / 4 at hm
  rw [hn] at hm
  norm_num at hm

theorem zeroNeighborhood_eq_singleton
    (classification : ∀ χ : DyadicCharacter, ∃ j : ℤ, χ = integerCharacter j) :
    zeroNeighborhood = {0} := by
  ext χ
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := classification χ
    have hj : j = 0 := by
      by_contra hj
      exact nonzero_integer_not_mem hj h
    simp [hj]
  · intro h
    rcases Set.mem_singleton_iff.mp h with rfl
    exact zero_mem_zeroNeighborhood

theorem dual_discrete_of_integer_classification
    (classification : ∀ χ : DyadicCharacter, ∃ j : ℤ, χ = integerCharacter j) :
    DiscreteTopology DyadicCharacter := by
  apply discreteTopology_of_isOpen_singleton_zero
  rw [← zeroNeighborhood_eq_singleton classification]
  exact zeroNeighborhood_isOpen

end WitnessedDifference.DyadicCompactOpen


import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Empirical models from finite run tables

`WDP-CH19-O01` asks for a typed map from finite measurement packets to an
empirical model on a declared measurement cover, with a proof of which observer
and evaluator fields survive the map. This module is the part of that map that
does not depend on the packet type; `PacketAdapter` instantiates it with the
measurement packets of Chapter 13.

A declared cover is a family `ctx : ι → Finset X` of contexts. A run in a
context holds one packet for each measurement of the context. Each packet must
be admissible for its measurement, and a declared readout turns it into an
outcome. A table lists the runs recorded in each context. The adapter
normalizes outcome counts into frequencies. It refuses a table with an empty
context, and it refuses a table whose frequencies disagree on the overlap of
two contexts, naming the overlap section where they differ. Otherwise it returns an
empirical model in the sense of Abramsky and Brandenburger: one distribution
per context, compatible on overlaps.

What survives the map: the support of each context distribution is exactly the
set of recorded outcomes, and two tables have the same image exactly when their
outcome counts in each context are proportional. A packet field reaches the
image only through the outcome it reports; fields the readout never reads, the
order of runs, and absolute counts do not affect it.

Weights are rational throughout. When every outcome of every measurement is
reported by some admissible packet, the image of the adapter is every empirical
model on the cover, so packets neither force nor exclude contextuality, and a
model is noncontextual exactly when one table of global runs, each measuring
every measurement at once, restricts to a table with that image. On the CHSH
cover every global table obeys `CHSH ≤ 2`, while a table whose image is the PR
box reaches `4`; the PR box has a signed global section but no nonnegative
one.
-/

namespace WitnessedDifference.Empirical

open Finset

universe u v w z

/-! ## Sections, marginals and empirical models -/

section Sections

variable {X : Type u} {O : Type v}

/-- Restrict a section over `C` to a subset `D`. -/
def restrict {C D : Finset X} (h : D ⊆ C) (s : C → O) : D → O :=
  fun x => s ⟨x.1, h x.2⟩

/-- Restrict a global assignment to a finite set of measurements. -/
def restrictGlobal (C : Finset X) (g : X → O) : C → O :=
  fun x => g x.1

@[simp] theorem restrict_restrictGlobal {C D : Finset X} (h : D ⊆ C)
    (g : X → O) : restrict h (restrictGlobal C g) = restrictGlobal D g :=
  rfl

end Sections

/-- Push weights on the sections of `C` down to the sections of `D ⊆ C`. -/
def marginal {X : Type u} [DecidableEq X] {O : Type v} [Fintype O]
    [DecidableEq O] {C D : Finset X} (h : D ⊆ C) (p : (C → O) → ℚ)
    (t : D → O) : ℚ :=
  ∑ s ∈ univ.filter (fun s => restrict h s = t), p s

/-- Weights on the contexts of a cover agree on the overlap of every two
contexts. -/
def Compatible {X : Type u} [DecidableEq X] {O : Type v} [Fintype O]
    [DecidableEq O] {ι : Type w} (ctx : ι → Finset X)
    (weight : ∀ i, (ctx i → O) → ℚ) : Prop :=
  ∀ i j (t : ↥(ctx i ∩ ctx j) → O),
    marginal inter_subset_left (weight i) t =
      marginal inter_subset_right (weight j) t

/-- An empirical model on the declared cover `ctx`: a probability distribution
on the sections of each context, compatible on overlaps. -/
@[ext]
structure EmpiricalModel {X : Type u} [DecidableEq X] {ι : Type w}
    (ctx : ι → Finset X) (O : Type v) [Fintype O] [DecidableEq O] where
  weight : ∀ i, (ctx i → O) → ℚ
  nonneg : ∀ i s, 0 ≤ weight i s
  normalized : ∀ i, ∑ s, weight i s = 1
  compatible : Compatible ctx weight

section Global

variable {X : Type u} [DecidableEq X] [Fintype X] {O : Type v} [Fintype O]
  [DecidableEq O] {ι : Type w}

/-- `d` is a global section of `weight`: weights on global assignments, of
total one, whose restriction to each context is `weight`. The weights may be
negative. -/
def IsGlobalSection (ctx : ι → Finset X) (weight : ∀ i, (ctx i → O) → ℚ)
    (d : (X → O) → ℚ) : Prop :=
  ∑ g, d g = 1 ∧
    ∀ i s, weight i s =
      ∑ g ∈ univ.filter (fun g => restrictGlobal (ctx i) g = s), d g

/-- Noncontextual: some nonnegative global section exists. -/
def IsNoncontextual (ctx : ι → Finset X) (weight : ∀ i, (ctx i → O) → ℚ) :
    Prop :=
  ∃ d : (X → O) → ℚ, (∀ g, 0 ≤ d g) ∧ IsGlobalSection ctx weight d

/-- Strongly contextual: no global assignment restricts, in every context, to
a section of positive weight. -/
def IsStronglyContextual (ctx : ι → Finset X)
    (weight : ∀ i, (ctx i → O) → ℚ) : Prop :=
  ¬ ∃ g : X → O, ∀ i, 0 < weight i (restrictGlobal (ctx i) g)

theorem marginal_global {C D : Finset X} (h : D ⊆ C) (d : (X → O) → ℚ)
    (t : D → O) :
    marginal h
        (fun s => ∑ g ∈ univ.filter (fun g => restrictGlobal C g = s), d g) t =
      ∑ g ∈ univ.filter (fun g => restrictGlobal D g = t), d g := by
  unfold marginal
  rw [Finset.sum_comm' (t' := univ.filter (fun g => restrictGlobal D g = t))
    (s' := fun g => {restrictGlobal C g})]
  · simp
  · intro s g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hs, rfl⟩
      exact ⟨rfl, hs⟩
    · rintro ⟨rfl, hg⟩
      exact ⟨hg, rfl⟩

/-- Any weights obtained by restricting one global function, signed or not,
agree on overlaps. -/
theorem compatible_of_global (ctx : ι → Finset X) (d : (X → O) → ℚ) :
    Compatible ctx
      (fun i s => ∑ g ∈ univ.filter (fun g => restrictGlobal (ctx i) g = s),
        d g) := by
  intro i j t
  simp only
  rw [marginal_global, marginal_global]

theorem sum_global (C : Finset X) (d : (X → O) → ℚ) :
    ∑ s : C → O, ∑ g ∈ univ.filter (fun g => restrictGlobal C g = s), d g =
      ∑ g, d g :=
  Finset.sum_fiberwise univ (restrictGlobal C) d

theorem sum_global_mul (C : Finset X) (d : (X → O) → ℚ) (f : (C → O) → ℚ) :
    ∑ s : C → O,
        (∑ g ∈ univ.filter (fun g => restrictGlobal C g = s), d g) * f s =
      ∑ g, d g * f (restrictGlobal C g) := by
  simp_rw [sum_mul]
  rw [← Finset.sum_fiberwise univ (restrictGlobal C)
    (fun g => d g * f (restrictGlobal C g))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun g hg => ?_
  rw [(mem_filter.1 hg).2]

/-- A global section is determined by its values, so the weights it restricts
to are compatible and normalized. -/
theorem isGlobalSection_iff {ctx : ι → Finset X}
    {weight : ∀ i, (ctx i → O) → ℚ} {d : (X → O) → ℚ} :
    IsGlobalSection ctx weight d ↔
      ∑ g, d g = 1 ∧ weight = fun i s =>
        ∑ g ∈ univ.filter (fun g => restrictGlobal (ctx i) g = s), d g := by
  unfold IsGlobalSection
  constructor
  · rintro ⟨h1, h⟩
    exact ⟨h1, funext fun i => funext fun s => h i s⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, fun _ _ => rfl⟩

/-- Weights with a nonnegative global section form an empirical model. -/
def EmpiricalModel.ofGlobal (ctx : ι → Finset X) (d : (X → O) → ℚ)
    (h0 : ∀ g, 0 ≤ d g) (h1 : ∑ g, d g = 1) : EmpiricalModel ctx O where
  weight i s := ∑ g ∈ univ.filter (fun g => restrictGlobal (ctx i) g = s), d g
  nonneg _ _ := sum_nonneg fun g _ => h0 g
  normalized i := (sum_global (ctx i) d).trans h1
  compatible := compatible_of_global ctx d

/-- Strong contextuality rules out every nonnegative global section. -/
theorem not_noncontextual_of_strongly {ctx : ι → Finset X}
    {weight : ∀ i, (ctx i → O) → ℚ}
    (hstrong : IsStronglyContextual ctx weight) :
    ¬ IsNoncontextual ctx weight := by
  rintro ⟨d, h0, h1, hd⟩
  apply hstrong
  have hpos : ∃ g, 0 < d g := by
    by_contra hcon
    have hle : ∀ g, d g ≤ 0 := fun g => not_lt.1 fun hg => hcon ⟨g, hg⟩
    have : ∑ g, d g ≤ 0 := sum_nonpos fun g _ => hle g
    linarith
  obtain ⟨g, hg⟩ := hpos
  refine ⟨g, fun i => ?_⟩
  rw [hd]
  exact lt_of_lt_of_le hg
    (single_le_sum (f := d) (fun g' _ => h0 g') (by simp))

end Global

/-! ## Runs, tables and frequencies -/

/-- A run in context `C`: one admissible packet for each measurement of `C`. -/
structure Run {X : Type u} (P : Type z) (admissible : X → P → Prop)
    (C : Finset X) where
  packet : C → P
  admissible_packet : ∀ x : C, admissible x.1 (packet x)

/-- A global run: one admissible packet for every measurement. -/
structure GlobalRun {X : Type u} (P : Type z) (admissible : X → P → Prop) where
  packet : X → P
  admissible_packet : ∀ x, admissible x (packet x)

section Lists

/-- Counting a list by the fibres of a map to a finite type. -/
theorem sum_countP_smul {α : Type*} {β : Type*} {M : Type*} [Fintype β]
    [DecidableEq β] [AddCommMonoid M] (l : List α) (o : α → β) (f : β → M) :
    ∑ b, (l.countP fun a => o a = b) • f b = (l.map fun a => f (o a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, add_nsmul, sum_add_distrib, ih, List.map_cons,
      List.sum_cons]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single (o a)]
    · simp only [decide_true, if_true, one_nsmul]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

theorem countP_comp_eq_sum {α : Type*} {β : Type*} [Fintype β]
    [DecidableEq β] (l : List α) (o : α → β) (p : β → Prop)
    [DecidablePred p] :
    l.countP (fun a => p (o a)) =
      ∑ b ∈ univ.filter p, l.countP fun a => o a = b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih, sum_add_distrib]
    congr 1
    simp only [decide_eq_true_eq]
    rw [Finset.sum_ite_eq]
    simp

theorem exists_nat_eq_mul {q : ℚ} (hq : 0 ≤ q) {N : ℕ} (hN : q.den ∣ N) :
    ∃ k : ℕ, (k : ℚ) = q * N := by
  obtain ⟨c, rfl⟩ := hN
  refine ⟨q.num.toNat * c, ?_⟩
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [Nat.cast_mul, hnum, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]

/-- Every rational distribution on a finite type is the frequency table of some
nonempty finite list. -/
theorem exists_list_of_distribution {β : Type*} [Fintype β] [DecidableEq β]
    (w : β → ℚ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b, w b = 1) :
    ∃ l : List β, l ≠ [] ∧
      ∀ b, ((l.countP fun c => c = b : ℕ) : ℚ) / l.length = w b := by
  set N : ℕ := ∏ b, (w b).den with hN
  have hNpos : 0 < N := Finset.prod_pos fun b _ => (w b).den_pos
  have hk : ∀ b, ∃ k : ℕ, (k : ℚ) = w b * N := fun b =>
    exists_nat_eq_mul (h0 b) (Finset.dvd_prod_of_mem _ (mem_univ b))
  choose k hk using hk
  set l : List β := univ.toList.flatMap fun b => List.replicate (k b) b
  have hcount : ∀ b, (l.countP fun c => c = b) = k b := by
    intro b
    simp only [l, List.countP_flatMap, List.countP_replicate,
      Function.comp_def, Finset.sum_map_toList]
    simp
  have hlen : (l.length : ℚ) = N := by
    have hsum : ∑ b, (l.countP fun c => c = b) = l.length := by
      simpa using sum_countP_smul l id (fun _ => (1 : ℕ))
    rw [← hsum]
    push_cast
    simp_rw [hcount, hk, ← sum_mul, h1, one_mul]
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  refine ⟨l, ?_, fun b => ?_⟩
  · intro hl
    rw [hl] at hlen
    simp at hlen
    exact hNq hlen.symm
  · rw [hcount, hlen, hk, mul_div_cancel_right₀ _ hNq]

end Lists

section Tables

variable {X : Type u} [DecidableEq X] {O : Type v} [Fintype O] [DecidableEq O]
  {ι : Type w} {P : Type z} {admissible : X → P → Prop}
  (readout : X → P → O)

/-- The outcome a run reports: the readout of each of its packets. -/
def Run.outcome {C : Finset X} (r : Run P admissible C) : C → O :=
  fun x => readout x.1 (r.packet x)

/-- How many runs of a table report the section `s`. -/
def count {C : Finset X} (T : List (Run P admissible C)) (s : C → O) : ℕ :=
  T.countP fun r => r.outcome readout = s

/-- The normalized multiplicity of `s` in a table (Chapter 8). -/
def freq {C : Finset X} (T : List (Run P admissible C)) (s : C → O) : ℚ :=
  (count readout T s : ℚ) / T.length

/-- The frequencies of a table on a declared cover. -/
def freqs (ctx : ι → Finset X) (T : ∀ i, List (Run P admissible (ctx i))) :
    ∀ i, (ctx i → O) → ℚ :=
  fun i => freq readout (T i)

theorem sum_count_mul {C : Finset X} (T : List (Run P admissible C))
    (f : (C → O) → ℚ) :
    ∑ s, (count readout T s : ℚ) * f s =
      (T.map fun r => f (r.outcome readout)).sum := by
  simpa [count, nsmul_eq_mul] using sum_countP_smul T (Run.outcome readout) f

theorem sum_count {C : Finset X} (T : List (Run P admissible C)) :
    ∑ s, count readout T s = T.length := by
  simpa [count] using sum_countP_smul T (Run.outcome readout)
    (fun _ => (1 : ℕ))

omit [DecidableEq X] [Fintype O] in
theorem freq_nonneg {C : Finset X} (T : List (Run P admissible C))
    (s : C → O) : 0 ≤ freq readout T s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_freq {C : Finset X} (T : List (Run P admissible C)) (hT : T ≠ []) :
    ∑ s, freq readout T s = 1 := by
  have hlen : (T.length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.2 hT).ne'
  simp only [freq, ← sum_div]
  rw [← Nat.cast_sum, sum_count, div_self hlen]

/-- Expectation under the frequencies is the average over runs. -/
theorem sum_freq_mul {C : Finset X} (T : List (Run P admissible C))
    (f : (C → O) → ℚ) :
    ∑ s, freq readout T s * f s =
      (T.map fun r => f (r.outcome readout)).sum / T.length := by
  simp only [freq, div_mul_eq_mul_div, ← sum_div, sum_count_mul]

omit [DecidableEq X] [Fintype O] in
/-- A section has positive frequency exactly when some recorded run reports
it. -/
theorem freq_pos_iff {C : Finset X} (T : List (Run P admissible C))
    (s : C → O) :
    0 < freq readout T s ↔ ∃ r ∈ T, r.outcome readout = s := by
  have hcount : 0 < count readout T s ↔ ∃ r ∈ T, r.outcome readout = s := by
    simp [count]
  rw [← hcount]
  constructor
  · intro h
    by_contra h0
    have : count readout T s = 0 := by omega
    simp [freq, this] at h
  · intro h
    have hl : 0 < T.length := by
      obtain ⟨r, hr, -⟩ := hcount.1 h
      exact List.length_pos_of_mem hr
    exact div_pos (by exact_mod_cast h) (by exact_mod_cast hl)

omit [DecidableEq X] [Fintype O] in
/-- The frequencies ignore the order of runs. -/
theorem freq_perm {C : Finset X} {T T' : List (Run P admissible C)}
    (h : T.Perm T') : freq readout T = freq readout T' := by
  funext s
  simp only [freq, count, h.countP_eq, h.length_eq]

omit [DecidableEq X] [Fintype O] in
/-- Two nonempty tables have the same frequencies exactly when their outcome
counts are proportional. -/
theorem freq_eq_freq_iff {C : Finset X} {P' : Type*}
    {admissible' : X → P' → Prop} (readout' : X → P' → O)
    {T : List (Run P admissible C)} {T' : List (Run P' admissible' C)}
    (hT : T ≠ []) (hT' : T' ≠ []) :
    freq readout T = freq readout' T' ↔
      ∀ s, count readout T s * T'.length = count readout' T' s * T.length := by
  have h1 : (T.length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.2 hT).ne'
  have h2 : (T'.length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.2 hT').ne'
  rw [funext_iff]
  refine forall_congr' fun s => ?_
  rw [freq, freq, div_eq_div_iff h1 h2]
  norm_cast

omit [DecidableEq X] [Fintype O] in
/-- The frequencies of a table depend only on its list of outcomes. -/
theorem freq_eq_of_outcomes {C : Finset X} {P' : Type*}
    {admissible' : X → P' → Prop} (readout' : X → P' → O)
    {T : List (Run P admissible C)} {T' : List (Run P' admissible' C)}
    (h : T.map (Run.outcome readout) = T'.map (Run.outcome readout')) :
    freq readout T = freq readout' T' := by
  funext s
  have hc : count readout T s = count readout' T' s := by
    have := congrArg (List.countP fun o => decide (o = s)) h
    simpa [count, List.countP_map, Function.comp_def] using this
  have hl : T.length = T'.length := by
    simpa using congrArg List.length h
  simp only [freq, hc, hl]

omit [DecidableEq X] [Fintype O] in
/-- Mapping runs without changing their outcomes leaves the frequencies
unchanged. -/
theorem freq_map {C : Finset X} {P' : Type*} {admissible' : X → P' → Prop}
    (readout' : X → P' → O)
    (f : Run P admissible C → Run P' admissible' C)
    (hf : ∀ r, (f r).outcome readout' = r.outcome readout)
    (T : List (Run P admissible C)) :
    freq readout' (T.map f) = freq readout T := by
  funext s
  simp only [freq, count, List.countP_map, List.length_map, Function.comp_def,
    hf]

/-- Replace every packet of a run. -/
def Run.mapPacket {C : Finset X} {P' : Type*} {admissible' : X → P' → Prop}
    (φ : P → P') (hφ : ∀ x p, admissible x p → admissible' x (φ p))
    (r : Run P admissible C) : Run P' admissible' C :=
  ⟨fun x => φ (r.packet x), fun x => hφ x.1 _ (r.admissible_packet x)⟩

omit [DecidableEq X] [Fintype O] in
/-- Replacing packets by packets with the same readout leaves the frequencies
unchanged: every packet field that does not reach the readout is lost. -/
theorem freq_mapPacket {C : Finset X} {P' : Type*}
    {admissible' : X → P' → Prop} (readout' : X → P' → O) (φ : P → P')
    (hφ : ∀ x p, admissible x p → admissible' x (φ p))
    (hread : ∀ x p, admissible x p → readout' x (φ p) = readout x p)
    (T : List (Run P admissible C)) :
    freq readout' (T.map (Run.mapPacket φ hφ)) = freq readout T :=
  freq_map readout readout' (Run.mapPacket φ hφ)
    (fun r => funext fun x => hread x.1 _ (r.admissible_packet x)) T

/-! ## The typed adapter -/

/-- Why the adapter declines a table, with the evidence. -/
inductive Refusal (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) : Type (max u v w)
  /-- Context `i` has no runs, so it has no frequencies. -/
  | emptyContext (i : ι) (empty : T i = [])
  /-- The frequencies of contexts `i` and `j` disagree on their overlap. -/
  | signalling (i j : ι) (t : ↥(ctx i ∩ ctx j) → O)
      (differ : marginal inter_subset_left (freq readout (T i)) t ≠
        marginal inter_subset_right (freq readout (T j)) t)

/-- The signalling refusal extracted from a failed compatibility check. -/
noncomputable def Refusal.ofIncompatible (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i)))
    (hc : ¬ Compatible ctx (freqs readout ctx T)) : Refusal readout ctx T :=
  have h : ∃ i j, ∃ t : ↥(ctx i ∩ ctx j) → O,
      marginal inter_subset_left (freq readout (T i)) t ≠
        marginal inter_subset_right (freq readout (T j)) t := by
    simpa [Compatible, freqs] using hc
  .signalling h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec

open Classical in
/-- The typed map from run tables on a declared cover to empirical models. -/
noncomputable def adapt (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) :
    Refusal readout ctx T ⊕ EmpiricalModel ctx O :=
  if h : ∃ i, T i = [] then .inl (.emptyContext h.choose h.choose_spec)
  else if hc : Compatible ctx (freqs readout ctx T) then
    .inr
      { weight := freqs readout ctx T
        nonneg := fun i s => freq_nonneg readout (T i) s
        normalized := fun i => sum_freq readout (T i) fun he => h ⟨i, he⟩
        compatible := hc }
  else .inl (Refusal.ofIncompatible readout ctx T hc)

/-- The adapter returns `m` exactly when no context is empty and `m` is the
table of frequencies. -/
theorem adapt_eq_inr_iff (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) (m : EmpiricalModel ctx O) :
    adapt readout ctx T = .inr m ↔
      (∀ i, T i ≠ []) ∧ m.weight = freqs readout ctx T := by
  unfold adapt
  split_ifs with h hc
  · simp only [false_iff, not_and]
    obtain ⟨i, hi⟩ := h
    exact fun hne => absurd hi (hne i)
  · simp only [Sum.inr.injEq]
    constructor
    · rintro rfl
      exact ⟨fun i hi => h ⟨i, hi⟩, rfl⟩
    · rintro ⟨-, hw⟩
      ext1
      exact hw.symm
  · simp only [false_iff, not_and]
    intro _ hw
    exact hc (hw ▸ m.compatible)

/-- The adapter succeeds exactly on tables with no empty context whose
frequencies agree on every overlap. -/
theorem adapt_succeeds_iff (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) :
    (∃ m, adapt readout ctx T = .inr m) ↔
      (∀ i, T i ≠ []) ∧ Compatible ctx (freqs readout ctx T) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hne, hw⟩ := (adapt_eq_inr_iff readout ctx T m).1 hm
    exact ⟨hne, hw ▸ m.compatible⟩
  · rintro ⟨hne, hc⟩
    exact ⟨⟨freqs readout ctx T, fun i s => freq_nonneg readout (T i) s,
      fun i => sum_freq readout (T i) (hne i), hc⟩,
      (adapt_eq_inr_iff readout ctx T _).2 ⟨hne, rfl⟩⟩

/-- The support of the image is exactly the set of recorded outcomes. -/
theorem adapt_support (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) {m : EmpiricalModel ctx O}
    (hm : adapt readout ctx T = .inr m) (i : ι) (s : ctx i → O) :
    0 < m.weight i s ↔ ∃ r ∈ T i, r.outcome readout = s := by
  obtain ⟨-, hw⟩ := (adapt_eq_inr_iff readout ctx T m).1 hm
  rw [hw]
  exact freq_pos_iff readout (T i) s

/-! ## The image is every rational empirical model -/

/-- If every outcome of every measurement can be reported by an admissible
packet, every empirical model on the cover is the image of some table. -/
theorem exists_table (ctx : ι → Finset X)
    (realize : ∀ x o, ∃ p, admissible x p ∧ readout x p = o)
    (m : EmpiricalModel ctx O) :
    ∃ T : ∀ i, List (Run P admissible (ctx i)), adapt readout ctx T = .inr m := by
  choose pk hpk using realize
  let mk : ∀ i, (ctx i → O) → Run P admissible (ctx i) := fun _ s =>
    ⟨fun x => pk x.1 (s x), fun x => (hpk x.1 (s x)).1⟩
  have hmk : ∀ i s, (mk i s).outcome readout = s := fun _ s =>
    funext fun x => (hpk x.1 (s x)).2
  have hl : ∀ i, ∃ l : List (ctx i → O), l ≠ [] ∧
      ∀ s, ((l.countP fun c => c = s : ℕ) : ℚ) / l.length = m.weight i s :=
    fun i => exists_list_of_distribution (m.weight i) (m.nonneg i)
      (m.normalized i)
  choose l hne hfreq using hl
  refine ⟨fun i => (l i).map (mk i), ?_⟩
  rw [adapt_eq_inr_iff]
  refine ⟨fun i => by simpa using hne i, ?_⟩
  funext i s
  simp only [freqs, freq, count, List.countP_map, List.length_map,
    Function.comp_def, hmk]
  exact (hfreq i s).symm

/-! ## Global runs and noncontextuality -/

/-- The outcome a global run reports for every measurement. -/
def GlobalRun.outcome (g : GlobalRun P admissible) : X → O :=
  fun x => readout x (g.packet x)

/-- Read a global run in one context only. -/
def GlobalRun.restrictTo (g : GlobalRun P admissible) (C : Finset X) :
    Run P admissible C :=
  ⟨fun x => g.packet x.1, fun x => g.admissible_packet x.1⟩

omit [DecidableEq X] [Fintype O] [DecidableEq O] in
@[simp] theorem GlobalRun.outcome_restrictTo (g : GlobalRun P admissible)
    (C : Finset X) :
    (g.restrictTo C).outcome readout = restrictGlobal C (g.outcome readout) :=
  rfl

/-- The table in which every context reads the same global runs. -/
def restrictTable (ctx : ι → Finset X) (G : List (GlobalRun P admissible)) :
    ∀ i, List (Run P admissible (ctx i)) :=
  fun i => G.map fun g => g.restrictTo (ctx i)

variable [Fintype X]

/-- The normalized multiplicity of a global assignment in a global table. -/
def globalFreq (G : List (GlobalRun P admissible)) (a : X → O) : ℚ :=
  ((G.countP fun g => g.outcome readout = a : ℕ) : ℚ) / G.length

theorem freq_restrictTable (ctx : ι → Finset X)
    (G : List (GlobalRun P admissible)) (i : ι) (s : ctx i → O) :
    freq readout (restrictTable ctx G i) s =
      ∑ a ∈ univ.filter (fun a => restrictGlobal (ctx i) a = s),
        globalFreq readout G a := by
  simp only [freq, count, restrictTable, List.countP_map, List.length_map,
    globalFreq, ← sum_div, Function.comp_def, GlobalRun.outcome_restrictTo]
  congr 1
  exact_mod_cast countP_comp_eq_sum G (GlobalRun.outcome readout)
    (fun a => restrictGlobal (ctx i) a = s)

/-- The frequencies of a restricted global table have a nonnegative global
section, namely the global frequencies. -/
theorem noncontextual_of_global_table (ctx : ι → Finset X)
    (G : List (GlobalRun P admissible)) (hG : G ≠ []) :
    IsNoncontextual ctx (freqs readout ctx (restrictTable ctx G)) := by
  refine ⟨globalFreq readout G, fun a => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), ?_, fun i s => freq_restrictTable readout ctx G i s⟩
  have hlen : (G.length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.2 hG).ne'
  have htot : ∑ a, (G.countP fun g => g.outcome readout = a) = G.length := by
    simpa using sum_countP_smul G (GlobalRun.outcome readout)
      (fun _ => (1 : ℕ))
  simp only [globalFreq, ← sum_div]
  rw [← Nat.cast_sum, htot, div_self hlen]

/-- A global table restricts to a table the adapter accepts. -/
theorem adapt_restrictTable (ctx : ι → Finset X)
    (G : List (GlobalRun P admissible)) (hG : G ≠ []) :
    ∃ m, adapt readout ctx (restrictTable ctx G) = .inr m := by
  obtain ⟨d, h0, h1, hd⟩ := noncontextual_of_global_table readout ctx G hG
  refine (adapt_succeeds_iff readout ctx _).2 ⟨fun i => ?_, ?_⟩
  · simpa [restrictTable] using hG
  · have hw : freqs readout ctx (restrictTable ctx G) =
        fun i s => ∑ g ∈ univ.filter (fun g => restrictGlobal (ctx i) g = s),
          d g := funext fun i => funext fun s => hd i s
    rw [hw]
    exact compatible_of_global ctx d

/-- An empirical model is noncontextual exactly when a table of global runs,
each reading every measurement at once, restricts to a table with that
image. -/
theorem noncontextual_iff_global_table (ctx : ι → Finset X)
    (realize : ∀ x o, ∃ p, admissible x p ∧ readout x p = o)
    (m : EmpiricalModel ctx O) :
    IsNoncontextual ctx m.weight ↔
      ∃ G : List (GlobalRun P admissible), G ≠ [] ∧
        adapt readout ctx (restrictTable ctx G) = .inr m := by
  constructor
  · rintro ⟨d, h0, h1, hd⟩
    choose pk hpk using realize
    let mk : (X → O) → GlobalRun P admissible := fun a =>
      ⟨fun x => pk x (a x), fun x => (hpk x (a x)).1⟩
    have hmk : ∀ a, (mk a).outcome readout = a := fun a =>
      funext fun x => (hpk x (a x)).2
    obtain ⟨l, hne, hl⟩ := exists_list_of_distribution d h0 h1
    refine ⟨l.map mk, by simpa using hne, ?_⟩
    rw [adapt_eq_inr_iff]
    refine ⟨fun i => by simpa [restrictTable] using hne, ?_⟩
    funext i s
    rw [hd i s, freqs, freq_restrictTable]
    refine sum_congr rfl fun a _ => ?_
    simp only [globalFreq, List.countP_map, List.length_map, Function.comp_def,
      hmk]
    exact (hl a).symm
  · rintro ⟨G, hG, h⟩
    obtain ⟨-, hw⟩ := (adapt_eq_inr_iff readout ctx _ m).1 h
    rw [hw]
    exact noncontextual_of_global_table readout ctx G hG

end Tables

/-! ## The CHSH cover, the Bell bound and the PR box -/

section Chsh

/-- Measurements of the CHSH scenario: `(false, x)` is Alice's setting `x` and
`(true, y)` is Bob's setting `y`. -/
abbrev ChshMeasurement := Bool × Bool

/-- The CHSH cover: context `(x, y)` holds Alice's setting `x` and Bob's
setting `y`. -/
def chshContext (xy : Bool × Bool) : Finset ChshMeasurement :=
  {(false, xy.1), (true, xy.2)}

/-- Alice's measurement in context `xy`. -/
def alice (xy : Bool × Bool) : chshContext xy :=
  ⟨(false, xy.1), by simp [chshContext]⟩

/-- Bob's measurement in context `xy`. -/
def bob (xy : Bool × Bool) : chshContext xy :=
  ⟨(true, xy.2), by simp [chshContext]⟩

/-- A section of a CHSH context is a pair of outcomes. -/
def sectionEquiv (xy : Bool × Bool) : (chshContext xy → Bool) ≃ Bool × Bool where
  toFun s := (s (alice xy), s (bob xy))
  invFun p m := if m.1.1 then p.2 else p.1
  left_inv s := by
    funext m
    obtain ⟨m, hm⟩ := m
    simp only [chshContext, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> rfl
  right_inv _ := rfl

@[simp] theorem sectionEquiv_symm_alice (xy : Bool × Bool) (p : Bool × Bool) :
    (sectionEquiv xy).symm p (alice xy) = p.1 :=
  rfl

@[simp] theorem sectionEquiv_symm_bob (xy : Bool × Bool) (p : Bool × Bool) :
    (sectionEquiv xy).symm p (bob xy) = p.2 :=
  rfl

theorem sum_sections (xy : Bool × Bool) (f : (chshContext xy → Bool) → ℚ) :
    ∑ s, f s = ∑ p : Bool × Bool, f ((sectionEquiv xy).symm p) :=
  (Equiv.sum_comp (sectionEquiv xy).symm f).symm

@[simp] theorem restrictGlobal_alice (xy : Bool × Bool)
    (g : ChshMeasurement → Bool) :
    restrictGlobal (chshContext xy) g (alice xy) = g (false, xy.1) :=
  rfl

@[simp] theorem restrictGlobal_bob (xy : Bool × Bool)
    (g : ChshMeasurement → Bool) :
    restrictGlobal (chshContext xy) g (bob xy) = g (true, xy.2) :=
  rfl

theorem restrictGlobal_eq_iff (xy : Bool × Bool) (g : ChshMeasurement → Bool)
    (s : chshContext xy → Bool) :
    restrictGlobal (chshContext xy) g = s ↔
      g (false, xy.1) = s (alice xy) ∧ g (true, xy.2) = s (bob xy) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext m
    obtain ⟨m, hm⟩ := m
    simp only [chshContext, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact h1
    · exact h2

/-- A global assignment is four outcomes `(a₀, a₁, b₀, b₁)`. -/
def globalEquiv : (ChshMeasurement → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun g := (g (false, false), g (false, true), g (true, false), g (true, true))
  invFun q m :=
    match m with
    | (false, false) => q.1
    | (false, true) => q.2.1
    | (true, false) => q.2.2.1
    | (true, true) => q.2.2.2
  left_inv g := by
    funext m
    rcases m with ⟨_ | _, _ | _⟩ <;> rfl
  right_inv _ := rfl

/-- `+1` when Alice's and Bob's outcomes agree, `-1` otherwise. -/
def correlation (xy : Bool × Bool) (s : chshContext xy → Bool) : ℚ :=
  if s (alice xy) = s (bob xy) then 1 else -1

/-- The sign of context `xy` in `E₀₀ + E₀₁ + E₁₀ - E₁₁`. -/
def chshSign (xy : Bool × Bool) : ℚ :=
  if xy.1 && xy.2 then -1 else 1

/-- The CHSH value `E₀₀ + E₀₁ + E₁₀ - E₁₁` of weights on the CHSH cover, where
`E` is the expected correlation in a context. -/
def chsh (weight : ∀ xy, (chshContext xy → Bool) → ℚ) : ℚ :=
  ∑ xy : Bool × Bool, chshSign xy * ∑ s, weight xy s * correlation xy s

/-- One global assignment has CHSH value at most two. -/
theorem chsh_deterministic_le (g : ChshMeasurement → Bool) :
    ∑ xy : Bool × Bool,
        chshSign xy * correlation xy (restrictGlobal (chshContext xy) g) ≤ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, chshSign, correlation,
    restrictGlobal_alice, restrictGlobal_bob]
  rcases Bool.eq_false_or_eq_true (g (false, false)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (g (false, true)) with h2 | h2 <;>
    rcases Bool.eq_false_or_eq_true (g (true, false)) with h3 | h3 <;>
    rcases Bool.eq_false_or_eq_true (g (true, true)) with h4 | h4 <;>
    simp only [h1, h2, h3, h4] <;> norm_num

/-- The Bell bound: every noncontextual model on the CHSH cover has CHSH value
at most two. -/
theorem chsh_le_two_of_noncontextual
    {weight : ∀ xy, (chshContext xy → Bool) → ℚ}
    (h : IsNoncontextual chshContext weight) : chsh weight ≤ 2 := by
  obtain ⟨d, h0, h1, hd⟩ := h
  have hE : ∀ xy, ∑ s, weight xy s * correlation xy s =
      ∑ g, d g * correlation xy (restrictGlobal (chshContext xy) g) := by
    intro xy
    simp_rw [hd xy]
    exact sum_global_mul (chshContext xy) d (correlation xy)
  unfold chsh
  simp_rw [hE, mul_sum]
  rw [Finset.sum_comm]
  calc ∑ g, ∑ xy : Bool × Bool,
          chshSign xy * (d g * correlation xy (restrictGlobal (chshContext xy) g))
      = ∑ g, d g * ∑ xy : Bool × Bool,
          chshSign xy * correlation xy (restrictGlobal (chshContext xy) g) := by
        refine sum_congr rfl fun g _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun xy _ => by ring
    _ ≤ ∑ g, d g * 2 :=
        sum_le_sum fun g _ =>
          mul_le_mul_of_nonneg_left (chsh_deterministic_le g) (h0 g)
    _ = 2 := by rw [← sum_mul, h1, one_mul]

/-- The PR box: in contexts `(0,0)`, `(0,1)` and `(1,0)` the two outcomes agree,
in `(1,1)` they differ, and each allowed pair has probability one half. -/
def prWeight (xy : Bool × Bool) (s : chshContext xy → Bool) : ℚ :=
  if xor (s (alice xy)) (s (bob xy)) = (xy.1 && xy.2) then 1 / 2 else 0

/-- The signed weights `½(δ₀₀₀₀ - δ₀₀₁₀ + δ₀₁₁₀ + δ₁₀₁₁)` on the assignments
`(a₀, a₁, b₀, b₁)`. -/
def prSigned4 : Bool × Bool × Bool × Bool → ℚ
  | (false, false, false, false) => 1 / 2
  | (false, false, true, false) => -1 / 2
  | (false, true, true, false) => 1 / 2
  | (true, false, true, true) => 1 / 2
  | _ => 0

/-- The signed global section of the PR box. -/
def prSigned (g : ChshMeasurement → Bool) : ℚ :=
  prSigned4 (globalEquiv g)

theorem prWeight_nonneg (xy : Bool × Bool) (s : chshContext xy → Bool) :
    0 ≤ prWeight xy s := by
  unfold prWeight
  split_ifs <;> norm_num

theorem sum_prWeight (xy : Bool × Bool) : ∑ s, prWeight xy s = 1 := by
  rw [sum_sections]
  obtain ⟨x, y⟩ := xy
  cases x <;> cases y <;>
    norm_num [prWeight, Fintype.sum_prod_type]

theorem prWeight_eq_global (xy : Bool × Bool) (s : chshContext xy → Bool) :
    prWeight xy s =
      ∑ g ∈ univ.filter (fun g => restrictGlobal (chshContext xy) g = s),
        prSigned g := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (sectionEquiv xy).symm.surjective s
  rw [Finset.sum_filter, ← Equiv.sum_comp globalEquiv.symm]
  simp only [restrictGlobal_eq_iff, prSigned, Equiv.apply_symm_apply,
    sectionEquiv_symm_alice, sectionEquiv_symm_bob, prWeight]
  obtain ⟨x, y⟩ := xy
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [Fintype.sum_prod_type, prSigned4, globalEquiv] <;> norm_num

theorem sum_prSigned : ∑ g, prSigned g = 1 := by
  rw [← Equiv.sum_comp globalEquiv.symm]
  simp [prSigned, prSigned4, Fintype.sum_prod_type]
  norm_num

/-- The PR box as an empirical model on the CHSH cover. -/
def prBox : EmpiricalModel chshContext Bool where
  weight := prWeight
  nonneg := prWeight_nonneg
  normalized := sum_prWeight
  compatible := by
    have h : prWeight = fun xy s =>
        ∑ g ∈ univ.filter (fun g => restrictGlobal (chshContext xy) g = s),
          prSigned g :=
      funext fun xy => funext fun s => prWeight_eq_global xy s
    rw [h]
    exact compatible_of_global chshContext prSigned

/-- No global assignment is allowed in all four contexts of the PR box. -/
theorem prBox_stronglyContextual :
    IsStronglyContextual chshContext prWeight := by
  rintro ⟨g, hg⟩
  have h00 := hg (false, false)
  have h01 := hg (false, true)
  have h10 := hg (true, false)
  have h11 := hg (true, true)
  simp only [prWeight, restrictGlobal_alice, restrictGlobal_bob] at h00 h01 h10 h11
  revert h00 h01 h10 h11
  rcases Bool.eq_false_or_eq_true (g (false, false)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (g (false, true)) with h2 | h2 <;>
    rcases Bool.eq_false_or_eq_true (g (true, false)) with h3 | h3 <;>
    rcases Bool.eq_false_or_eq_true (g (true, true)) with h4 | h4 <;>
    simp only [h1, h2, h3, h4] <;> norm_num

theorem chsh_prBox : chsh prWeight = 4 := by
  unfold chsh
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sum_sections, Fintype.sum_prod_type, Fintype.sum_bool, prWeight,
    correlation, chshSign, sectionEquiv_symm_alice, sectionEquiv_symm_bob]
  norm_num

/-- The PR box has a signed global section with a negative weight, and no
nonnegative one. -/
theorem prBox_signed_not_nonneg :
    IsGlobalSection chshContext prWeight prSigned ∧
      prSigned (globalEquiv.symm (false, false, true, false)) < 0 ∧
      ¬ IsNoncontextual chshContext prWeight := by
  refine ⟨⟨sum_prSigned, prWeight_eq_global⟩, ?_,
    not_noncontextual_of_strongly prBox_stronglyContextual⟩
  norm_num [prSigned, prSigned4]

section ChshTables

variable {P : Type z} {admissible : ChshMeasurement → P → Prop}
  (readout : ChshMeasurement → P → Bool)

/-- Every table of global runs obeys the Bell bound. -/
theorem chsh_le_two_of_global_table (G : List (GlobalRun P admissible))
    (hG : G ≠ []) :
    chsh (freqs readout chshContext (restrictTable chshContext G)) ≤ 2 :=
  chsh_le_two_of_noncontextual
    (noncontextual_of_global_table readout chshContext G hG)

/-- If packets can report every outcome, some table has the PR box as its
image. Its CHSH value is four, it is strongly contextual, and no table of
global runs has the same image. -/
theorem pr_box_packet_table
    (realize : ∀ x o, ∃ p, admissible x p ∧ readout x p = o) :
    ∃ T : ∀ xy, List (Run P admissible (chshContext xy)),
      adapt readout chshContext T = .inr prBox ∧
      chsh (freqs readout chshContext T) = 4 ∧
      IsStronglyContextual chshContext (freqs readout chshContext T) ∧
      ¬ ∃ G : List (GlobalRun P admissible), G ≠ [] ∧
        adapt readout chshContext (restrictTable chshContext G) = .inr prBox := by
  obtain ⟨T, hT⟩ := exists_table readout chshContext realize prBox
  obtain ⟨-, hw⟩ := (adapt_eq_inr_iff readout chshContext T prBox).1 hT
  have hfreq : freqs readout chshContext T = prWeight := hw.symm
  refine ⟨T, hT, by rw [hfreq, chsh_prBox], by
    rw [hfreq]; exact prBox_stronglyContextual, ?_⟩
  rintro ⟨G, hG, hGT⟩
  have hnc := (noncontextual_iff_global_table readout chshContext realize
    prBox).2 ⟨G, hG, hGT⟩
  exact not_noncontextual_of_strongly prBox_stronglyContextual hnc

end ChshTables

end Chsh

end WitnessedDifference.Empirical


import Mathlib
import WitnessedDifference.AmplitudeBridge
import WitnessedDifference.EmpiricalModel

/-!
# One finite quantum-instrument adapter

`WDP-CH19-O04` asks for one finite quantum-instrument adapter whose
probabilities, state changes and receipts match a declared operational model,
without weakening the measurement nonclaims. This module gives it for a qubit
over the Gaussian rationals `ℚ(i)`, in the Kraus form, with the least
machinery that states the adapter.

A state is a finite rational mixture `ρ = Σⱼ wⱼ |vⱼ⟩⟨vⱼ|` with `wⱼ ≥ 0` and
`Σⱼ wⱼ ⟨vⱼ, vⱼ⟩ = 1`. No spectral theorem is used: positivity is built into
the declaration. An instrument is a family of `2 × 2` matrices `K_o` over `ℚ(i)`
with `Σ_o K_oᴴ K_o = 1`. Completeness is the trace-preserving condition. No
Stinespring dilation and no Choi matrix is used, so the finite adapter does not
need import 6 beyond its Kraus form.

* `WDP-CH19-P13`. For every state and instrument: the outcome probabilities are
  the adapter declares `p_o := Σⱼ wⱼ ⟨K_o vⱼ, K_o vⱼ⟩`, and then
  `p_o = Σⱼ wⱼ ⟨vⱼ, E_o vⱼ⟩`, the mixture trace of the POVM effect
  `E_o = K_oᴴ K_o`; they are nonnegative and add to one; for `p_o ≠ 0` the
  post-measurement state `K_o ρ K_oᴴ / p_o` is again a state of the same form,
  of trace one. The probabilities form an empirical model on the one-measurement
  cover, so `WDP-CH19-P04` applies to them: the table of declared probabilities is
  the image of a table of accepted measurement packets. Replaying the receipts
  through the measurement packet is not mechanized here.
* `WDP-CH19-P14`. The POVM does not determine the instrument. The Lüders
  instrument `K_o = |o⟩⟨o|` and the measure-and-prepare instrument
  `M_o = |w⟩⟨o|` with `w = (3/5, 4/5)` have the same effects, so the same
  outcome probabilities on every state, but the post-measurement vector of the
  first outcome on the input `(1, 0)` is `(1, 0)` for one and `(3/5, 4/5)` for
  the other, and these are not parallel.

Nothing here derives the measurement postulate, repeatability, calibration or
the uncertainty budget of an instrument, or Hilbert space itself.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.InstrumentAdapter

open Matrix WitnessedDifference.AmplitudeBridge

attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one
  QuadraticAlgebra.re_mul QuadraticAlgebra.im_mul QuadraticAlgebra.re_add
  QuadraticAlgebra.im_add QuadraticAlgebra.re_star QuadraticAlgebra.im_star
  QuadraticAlgebra.re_zero QuadraticAlgebra.im_zero

theorem algebraMap_inj (a b : ℚ) (h : algebraMap ℚ G a = algebraMap ℚ G b) : a = b := by
  simpa only [QuadraticAlgebra.algebraMap_re] using congrArg QuadraticAlgebra.re h

/-- A vector of the qubit over `ℚ(i)`. -/
abbrev V2 := Fin 2 → G

/-- The squared length `⟨v, v⟩`, a rational number. -/
def vnorm (v : V2) : ℚ := N (v 0) + N (v 1)

theorem vnorm_nonneg (v : V2) : 0 ≤ vnorm v := by
  unfold vnorm
  rw [N_def, N_def]
  nlinarith [mul_self_nonneg (v 0).re, mul_self_nonneg (v 0).im,
    mul_self_nonneg (v 1).re, mul_self_nonneg (v 1).im]

theorem algebraMap_vnorm (v : V2) : algebraMap ℚ G (vnorm v) = star v ⬝ᵥ v := by
  simp [vnorm, dotProduct, Fin.sum_univ_two, star_mul_self, map_add]

/-- The Gram identity behind the POVM formula: `⟨K v, K v⟩ = ⟨v, Kᴴ K v⟩`. -/
theorem gram (K : Matrix (Fin 2) (Fin 2) G) (v : V2) :
    star (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = star v ⬝ᵥ ((Kᴴ * K) *ᵥ v) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_add, star_mul']
  ring

/-! ## `WDP-CH19-P13`: probabilities and state change -/

section Adapter

variable {O : Type*} [Fintype O]

/-- The completeness (trace-preserving) condition `Σ_o K_oᴴ K_o = 1`. -/
def IsComplete (K : O → Matrix (Fin 2) (Fin 2) G) : Prop :=
  ∑ o, (K o)ᴴ * K o = 1

theorem sum_vnorm {K : O → Matrix (Fin 2) (Fin 2) G} (hK : IsComplete K) (v : V2) :
    ∑ o, vnorm (K o *ᵥ v) = vnorm v := by
  have h : algebraMap ℚ G (∑ o, vnorm (K o *ᵥ v)) = algebraMap ℚ G (vnorm v) := by
    rw [map_sum]
    simp_rw [algebraMap_vnorm, gram]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  exact algebraMap_inj _ _ h

/-- A state: a finite list of weights and vectors, with nonnegative weights and
total mass one. -/
structure State where
  parts : List (ℚ × V2)
  weight_nonneg : ∀ x ∈ parts, 0 ≤ x.1
  mass : (parts.map fun x => x.1 * vnorm x.2).sum = 1

/-- The probability of the outcome `o`: `Σⱼ wⱼ ⟨K_o vⱼ, K_o vⱼ⟩`. -/
def prob (K : O → Matrix (Fin 2) (Fin 2) G) (s : State) (o : O) : ℚ :=
  (s.parts.map fun x => x.1 * vnorm (K o *ᵥ x.2)).sum

/-- The POVM effect `E_o = K_oᴴ K_o`. -/
def effect (K : O → Matrix (Fin 2) (Fin 2) G) (o : O) : Matrix (Fin 2) (Fin 2) G :=
  (K o)ᴴ * K o

/-- The same probability read through the POVM effect: `Σⱼ wⱼ ⟨vⱼ, E_o vⱼ⟩`. -/
def probViaEffect (E : O → Matrix (Fin 2) (Fin 2) G) (s : State) (o : O) : G :=
  (s.parts.map fun x => algebraMap ℚ G x.1 * (star x.2 ⬝ᵥ (E o *ᵥ x.2))).sum

theorem prob_nonneg (K : O → Matrix (Fin 2) (Fin 2) G) (s : State) (o : O) :
    0 ≤ prob K s o := by
  unfold prob
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (s.weight_nonneg x hx) (vnorm_nonneg _)

theorem sum_map_sum {ι α : Type*} [Fintype ι] (l : List α) (f : α → ι → ℚ) :
    ∑ i, (l.map fun x => f x i).sum = (l.map fun x => ∑ i, f x i).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

/-- `WDP-CH19-P13`. The outcome probabilities add up to one. -/
theorem sum_prob {K : O → Matrix (Fin 2) (Fin 2) G} (hK : IsComplete K) (s : State) :
    ∑ o, prob K s o = 1 := by
  unfold prob
  rw [sum_map_sum]
  simp_rw [← Finset.mul_sum, sum_vnorm hK]
  exact s.mass

/-- `WDP-CH19-P13`. The probability is the trace formula `tr(E_o ρ)`: the
Gaussian-rational image of `p_o` is `Σⱼ wⱼ ⟨vⱼ, E_o vⱼ⟩`. -/
theorem prob_eq_effect (K : O → Matrix (Fin 2) (Fin 2) G) (s : State) (o : O) :
    algebraMap ℚ G (prob K s o) = probViaEffect (effect K) s o := by
  unfold prob probViaEffect effect
  induction s.parts with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, algebraMap_vnorm, gram] at ih ⊢
    rw [ih]

theorem list_sum_map_div {α : Type*} (l : List α) (f : α → ℚ) (p : ℚ) :
    (l.map fun x => f x / p).sum = (l.map f).sum / p := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_div]

/-- The post-measurement state for an outcome of positive probability. -/
noncomputable def post (K : O → Matrix (Fin 2) (Fin 2) G) (s : State) (o : O)
    (hp : prob K s o ≠ 0) : State where
  parts := s.parts.map fun x => (x.1 / prob K s o, K o *ᵥ x.2)
  weight_nonneg := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact div_nonneg (s.weight_nonneg x hx) (prob_nonneg K s o)
  mass := by
    have h1 : (s.parts.map fun x => (x.1 / prob K s o, K o *ᵥ x.2)).map
        (fun y => y.1 * vnorm y.2) =
        s.parts.map (fun x => (x.1 * vnorm (K o *ᵥ x.2)) / prob K s o) := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => by
        simp [div_mul_eq_mul_div]
    rw [h1, list_sum_map_div]
    exact div_self hp

/-- Sections over the one-measurement context are the outcomes. -/
def secEquiv (O : Type*) : (↥(Finset.univ : Finset Unit) → O) ≃ O where
  toFun t := t ⟨(), Finset.mem_univ _⟩
  invFun o := fun _ => o
  left_inv t := by
    funext x
    obtain ⟨u, hx⟩ := x
    cases u
    rfl
  right_inv _ := rfl

/-- `WDP-CH19-P13`. The probabilities `p_o` form an empirical model on the
one-measurement cover: the model that `WDP-CH19-P04` shows to be the image of a
finite table of accepted measurement packets. -/
noncomputable def instrumentModel [DecidableEq O] {K : O → Matrix (Fin 2) (Fin 2) G}
    (hK : IsComplete K) (s : State) :
    Empirical.EmpiricalModel (fun _ : Unit => (Finset.univ : Finset Unit)) O where
  weight := fun _ t => prob K s (secEquiv O t)
  nonneg := fun _ t => prob_nonneg K s _
  normalized := fun _ =>
    (Equiv.sum_comp (secEquiv O) (fun o => prob K s o)).trans (sum_prob hK s)
  compatible := fun _ _ _ => rfl

end Adapter

/-! ## `WDP-CH19-P14`: the POVM does not determine the instrument -/

/-- The Lüders instrument in the standard basis. -/
def ludersK : Bool → Matrix (Fin 2) (Fin 2) G
  | false => !![1, 0; 0, 0]
  | true => !![0, 0; 0, 1]

/-- The measure-and-prepare instrument that prepares `w = (3/5, 4/5)` whatever
the outcome. -/
def prepareK : Bool → Matrix (Fin 2) (Fin 2) G
  | false => !![⟨3 / 5, 0⟩, 0; ⟨4 / 5, 0⟩, 0]
  | true => !![0, ⟨3 / 5, 0⟩; 0, ⟨4 / 5, 0⟩]

theorem ludersK_complete : IsComplete ludersK := by
  unfold IsComplete
  rw [Fintype.sum_bool]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ludersK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem prepareK_complete : IsComplete prepareK := by
  unfold IsComplete
  rw [Fintype.sum_bool]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [prepareK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    norm_num

theorem same_effects : ∀ o, effect ludersK o = effect prepareK o := by
  intro o
  cases o <;>
    (ext i j <;> fin_cases i <;> fin_cases j <;>
       simp [effect, ludersK, prepareK, Matrix.mul_apply, Matrix.conjTranspose_apply,
         Fin.sum_univ_two] <;> norm_num)

/-- The outcome `false` on the input `(1, 0)` leaves `(1, 0)` under the Lüders
instrument and `(3/5, 4/5)` under measure-and-prepare. -/
theorem post_vectors_differ :
    (ludersK false *ᵥ ![1, 0] : V2) = ![1, 0] ∧
      (prepareK false *ᵥ ![1, 0] : V2) = ![⟨3 / 5, 0⟩, ⟨4 / 5, 0⟩] ∧
      ∀ c : G, (ludersK false *ᵥ ![1, 0] : V2) ≠ c • (prepareK false *ᵥ ![1, 0] : V2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i <;> fin_cases i <;> simp [ludersK, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i <;> fin_cases i <;> simp [prepareK, mulVec, dotProduct, Fin.sum_univ_two]
  · intro c h
    have h1 := congrFun h 1
    have h0 := congrFun h 0
    simp [ludersK, prepareK, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have h0r := congrArg QuadraticAlgebra.re h0
    have h1r := congrArg QuadraticAlgebra.re h1
    simp at h0r h1r
    linarith

/-- `WDP-CH19-P14`. The two instruments are complete, have the same POVM, hence
the same outcome probabilities on every state, and different post-measurement
vectors. -/
theorem povm_does_not_determine_the_instrument :
    IsComplete ludersK ∧ IsComplete prepareK ∧ (∀ o, effect ludersK o = effect prepareK o) ∧
      (∀ (s : State) (o : Bool), algebraMap ℚ G (prob ludersK s o) =
        algebraMap ℚ G (prob prepareK s o)) ∧
      ((ludersK false *ᵥ ![1, 0] : V2) = ![1, 0] ∧
        (prepareK false *ᵥ ![1, 0] : V2) = ![⟨3 / 5, 0⟩, ⟨4 / 5, 0⟩] ∧
        ∀ c : G, (ludersK false *ᵥ ![1, 0] : V2) ≠ c • (prepareK false *ᵥ ![1, 0] : V2)) := by
  refine ⟨ludersK_complete, prepareK_complete, same_effects, fun s o => ?_, post_vectors_differ⟩
  rw [prob_eq_effect, prob_eq_effect, funext same_effects]

end WitnessedDifference.InstrumentAdapter


import WitnessedDifference.EmpiricalModel
import Aleph.«1.1.0.0.117.Measurement»

/-!
# Measurement packets into empirical models

This module instantiates the adapter of `EmpiricalModel` with the measurement
packets of Chapter 13 (`WDP-CH13-D01`) and states which observer and evaluator
fields survive the map (`WDP-CH19-O01`).

A packet profile declares the measurand that each measurement reads, and a
partition of calibrated results into outcomes (the value and partition
structure of CH13-D01). A packet may fill slot `x` of a run only when its
measurand is the one declared for `x`. It reports the bin of its calibrated
value.

This file imports both Mathlib and the package's core declarations. Their
notations for the rationals and the empty set collide, so it writes `Rat` and
uses neither.
-/

namespace WitnessedDifference.PacketAdapter

open WitnessedDifference.Empirical

/-- A declared packet profile: the measurand read by each measurement, and the
outcome bin of each calibrated result. -/
structure PacketProfile (X Measurand Result O : Type*) where
  measurandOf : X → Measurand
  bin : X → Result → O

section Profile

variable {World Report Trace Measurand Indication Result Unit Reference
    Procedure : Type*} {X O : Type*}
  (prof : PacketProfile X Measurand Result O)

/-- Slot `x` accepts a packet whose measurand is the one declared for `x`. -/
def admissible (x : X)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit
      Reference Procedure) : Prop :=
  M.measurand = prof.measurandOf x

/-- The outcome a packet reports for measurement `x`: the bin of its
calibrated value. -/
def readout (x : X)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit
      Reference Procedure) : O :=
  prof.bin x (M.calibratedValue (M.indication M.acceptedObservation.receipt.report))

/-- The evidence a packet carries for outcome `o` of measurement `x`: the
declared measurand, an accepted evaluator status, a report retrievable from
the observer's memory, a replayable provenance record, and the outcome
itself. -/
def Backs
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit
      Reference Procedure) (x : X) (o : O) : Prop :=
  M.measurand = prof.measurandOf x ∧
    M.acceptedObservation.receipt.status = EvaluationStatus.accept ∧
    M.acceptedObservation.receipt.observer.memory.retrieve
        M.acceptedObservation.receipt.trace =
      some M.acceptedObservation.receipt.report ∧
    M.provenance M.acceptedObservation.receipt.trace =
      some (M.indication M.acceptedObservation.receipt.report,
        M.calibratedValue (M.indication M.acceptedObservation.receipt.report)) ∧
    readout prof x M = o

theorem backs_iff
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit
      Reference Procedure) (x : X) (o : O) :
    Backs prof M x o ↔ admissible prof x M ∧ readout prof x M = o := by
  constructor
  · rintro ⟨hm, -, -, -, ho⟩
    exact ⟨hm, ho⟩
  · rintro ⟨hm, ho⟩
    exact ⟨hm, M.acceptedObservation.accepted,
      (MeasurementPacket.report_and_result_reaccessible M).1,
      (MeasurementPacket.report_and_result_reaccessible M).2, ho⟩

variable [DecidableEq X] [_root_.Fintype O] [DecidableEq O] {ι : Type*}
  (ctx : ι → Finset X)

/-- The typed map on packet tables: it returns `m` exactly when no context is
empty and `m` is the table of frequencies, and it returns a model exactly when,
in addition, the frequencies agree on every overlap. -/
theorem measurement_packet_adapter
    (T : ∀ i, List (Run (MeasurementPacket World Report Trace Measurand
      Indication Result Unit Reference Procedure) (admissible prof) (ctx i))) :
    (∀ m, adapt (readout prof) ctx T = .inr m ↔
        (∀ i, T i ≠ []) ∧ m.weight = freqs (readout prof) ctx T) ∧
      ((∃ m, adapt (readout prof) ctx T = .inr m) ↔
        (∀ i, T i ≠ []) ∧ Compatible ctx (freqs (readout prof) ctx T)) :=
  ⟨adapt_eq_inr_iff (readout prof) ctx T, adapt_succeeds_iff (readout prof) ctx T⟩

/-- What survives: a section has positive weight in the image exactly when a
recorded run backs it with accepted, re-accessible packets that carry the
declared measurands. -/
theorem support_is_backed_by_accepted_packets
    (T : ∀ i, List (Run (MeasurementPacket World Report Trace Measurand
      Indication Result Unit Reference Procedure) (admissible prof) (ctx i)))
    {m : EmpiricalModel ctx O} (hm : adapt (readout prof) ctx T = .inr m)
    (i : ι) (s : ctx i → O) :
    0 < m.weight i s ↔ ∃ r ∈ T i, ∀ x : ctx i, Backs prof (r.packet x) x.1 (s x) := by
  rw [adapt_support (readout prof) ctx T hm i s]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, fun x => (backs_iff prof _ _ _).2 ⟨r.admissible_packet x, rfl⟩⟩
  · rintro ⟨r, hr, hb⟩
    exact ⟨r, hr, funext fun x => ((backs_iff prof _ _ _).1 (hb x)).2⟩

/-- Replace the calibration chain of a packet. -/
def recalibrate (c : CalibrationChain Reference Procedure)
    (M : MeasurementPacket World Report Trace Measurand Indication Result Unit
      Reference Procedure) :
    MeasurementPacket World Report Trace Measurand Indication Result Unit
      Reference Procedure :=
  { M with calibrationChain := c }

omit [DecidableEq X] [_root_.Fintype O] in
/-- Replacing the calibration chain of every packet changes the documented
traceability but not the image. -/
theorem recalibration_is_invisible {C : Finset X}
    (c : CalibrationChain Reference Procedure)
    (T : List (Run (MeasurementPacket World Report Trace Measurand Indication
      Result Unit Reference Procedure) (admissible prof) C)) :
    freq (readout prof)
        (T.map (Run.mapPacket (admissible := admissible prof)
          (admissible' := admissible prof) (recalibrate c) fun _ _ h => h)) =
      freq (readout prof) T :=
  freq_mapPacket (admissible := admissible prof) (admissible' := admissible prof)
    (readout prof) (readout prof) (recalibrate c) (fun _ _ h => h)
    (fun _ _ _ => rfl) T

/-- What is lost: the image depends only on the list of reported outcomes, so
every packet field that does not reach the readout is forgotten, whatever the
packet types; and two nonempty tables have the same image in a context
exactly when their outcome counts there are proportional. -/
theorem what_survives_the_adapter
    (T : ∀ i, List (Run (MeasurementPacket World Report Trace Measurand
      Indication Result Unit Reference Procedure) (admissible prof) (ctx i))) :
    (∀ (m : EmpiricalModel ctx O), adapt (readout prof) ctx T = .inr m →
        ∀ i s, 0 < m.weight i s ↔
          ∃ r ∈ T i, ∀ x : ctx i, Backs prof (r.packet x) x.1 (s x)) ∧
      (∀ {World' Report' Trace' Measurand' Indication' Result' Unit'
          Reference' Procedure' : Type*}
          (prof' : PacketProfile X Measurand' Result' O)
          (T' : ∀ i, List (Run (MeasurementPacket World' Report' Trace'
            Measurand' Indication' Result' Unit' Reference' Procedure')
            (admissible prof') (ctx i))),
          (∀ i, (T i).map (Run.outcome (readout prof)) =
            (T' i).map (Run.outcome (readout prof'))) →
          freqs (readout prof) ctx T = freqs (readout prof') ctx T') ∧
      (∀ i, T i ≠ [] → ∀ T'' : List (Run (MeasurementPacket World Report
          Trace Measurand Indication Result Unit Reference Procedure)
          (admissible prof) (ctx i)), T'' ≠ [] →
        (freq (readout prof) (T i) = freq (readout prof) T'' ↔
          ∀ s, count (readout prof) (T i) s * T''.length =
            count (readout prof) T'' s * (T i).length)) := by
  refine ⟨fun m hm i s => support_is_backed_by_accepted_packets prof ctx T hm i s,
    fun prof' T' h => funext fun i => freq_eq_of_outcomes _ _ (h i),
    fun i hT T'' hT'' => freq_eq_freq_iff _ _ hT hT''⟩

/-- If the profile can report every outcome of every measurement, every
empirical model on the cover is the image of some table of accepted
measurement packets. -/
theorem every_model_is_a_packet_image
    (realize : ∀ x o, ∃ M : MeasurementPacket World Report Trace Measurand
      Indication Result Unit Reference Procedure,
        admissible prof x M ∧ readout prof x M = o)
    (m : EmpiricalModel ctx O) :
    ∃ T : ∀ i, List (Run (MeasurementPacket World Report Trace Measurand
        Indication Result Unit Reference Procedure) (admissible prof) (ctx i)),
      adapt (readout prof) ctx T = .inr m :=
  exists_table (readout prof) ctx realize m

end Profile

/-! ## A concrete profile

One observer presents the world as its report, stores the report as its own
trace, and accepts every report. Each packet carries a one-step calibration
chain. Every outcome of every CHSH measurement is reported by some such packet,
so the results above are not vacuous for measurement packets.
-/

section Toy

/-- An observer that presents the world as its report, stores the report as
its trace, and accepts every report. -/
def toyObserver : ObserverPacket Bool Bool Bool EvaluationStatus where
  presentation := { present := id }
  memory := { store := id, retrieve := some, retrieve_store := fun _ => rfl }
  evaluator := { evaluate := fun _ => .accept, accepts := fun _ => true }

/-- The same observer with an evaluator that refuses the report `false`. -/
def pickyObserver : ObserverPacket Bool Bool Bool EvaluationStatus :=
  { toyObserver with
    evaluator :=
      { evaluate := fun r => if r then .accept else .refuse
        accepts := fun v => v == .accept } }

/-- The accepted observation of world `o` by an observer that presents the
world and stores the report. -/
def toyObservation (obs : ObserverPacket Bool Bool Bool EvaluationStatus)
    (hpresent : ∀ o, obs.presentation.present o = o)
    (hstore : ∀ o, obs.memory.store o = o) (o : Bool)
    (haccept : obs.evaluator.evaluate o = .accept) :
    AcceptedObservation Bool Bool Bool :=
  ⟨{ observer := obs, world := o, report := o, trace := o, status := .accept,
     report_eq := (hpresent o).symm, trace_eq := (hstore o).symm,
     status_eq := haccept.symm }, rfl⟩

/-- A one-step calibration chain with zero uncertainty. -/
def toyChain : CalibrationChain Unit Unit where
  length := 1
  nonempty := Nat.one_pos
  reference := fun _ => ()
  procedure := fun _ => ()
  calibrates := fun _ _ _ => True
  step_valid := fun _ => trivial
  uncertaintyContribution := fun _ => 0
  uncertainty_nonnegative := fun _ => le_refl _

/-- A packet reading measurement `x` from an accepted observation whose trace
is its report. -/
def toyPacket (x : ChshMeasurement) (obs : AcceptedObservation Bool Bool Bool)
    (htrace : obs.receipt.trace = obs.receipt.report) :
    MeasurementPacket Bool Bool Bool ChshMeasurement Bool Bool Unit Unit
      Unit where
  acceptedObservation := obs
  measurand := x
  indication := id
  calibratedValue := id
  scale := fun b => if b then 1 else 0
  unit := ()
  calibrationChain := toyChain
  resultUncertainty := fun _ => 0
  resultUncertainty_nonnegative := fun _ => le_refl _
  provenance := fun t => some (t, t)
  provenance_replay := by
    rw [htrace]
    rfl

/-- The CHSH profile: measurement `x` reads measurand `x`, and a calibrated
result is its own outcome. -/
def toyProfile : PacketProfile ChshMeasurement ChshMeasurement Bool Bool :=
  ⟨id, fun _ r => r⟩

theorem toy_realizes (x : ChshMeasurement) (o : Bool) :
    ∃ M : MeasurementPacket Bool Bool Bool ChshMeasurement Bool Bool Unit Unit
        Unit,
      admissible toyProfile x M ∧ readout toyProfile x M = o :=
  ⟨toyPacket x (toyObservation toyObserver (fun _ => rfl) (fun _ => rfl) o rfl)
    rfl, rfl, rfl⟩

/-- The evaluator is lost apart from its verdict on the recorded report: two
packets whose evaluators disagree on the report `false` have the same measurand
and the same readout, so any two tables built from them in the same pattern
have the same image. -/
theorem evaluator_is_lost :
    ∃ M M' : MeasurementPacket Bool Bool Bool ChshMeasurement Bool Bool Unit
        Unit Unit,
      M.acceptedObservation.receipt.observer.evaluator.evaluate false ≠
        M'.acceptedObservation.receipt.observer.evaluator.evaluate false ∧
      M.measurand = M'.measurand ∧
      ∀ x, readout toyProfile x M = readout toyProfile x M' := by
  refine ⟨toyPacket (false, false)
      (toyObservation toyObserver (fun _ => rfl) (fun _ => rfl) true rfl) rfl,
    toyPacket (false, false)
      (toyObservation pickyObserver (fun _ => rfl) (fun _ => rfl) true rfl) rfl,
    ?_, rfl, fun _ => rfl⟩
  decide

/-- Contextuality is the absence of a global table. For any cover and any
profile whose packets can report every outcome, a model with rational weights
is noncontextual exactly when some table of global packet runs has it as its
image. On the CHSH cover every global table obeys `CHSH ≤ 2`, whatever the
profile. The PR box has a signed global section with a negative weight and no
nonnegative one, and for the concrete profile above a finite table of accepted
measurement packets has it as its image, with CHSH value four, strong
contextuality, and no global table with the same image. -/
theorem contextuality_is_a_missing_global_table :
    (∀ {World Report Trace Measurand Indication Result Unit Reference
        Procedure X O ι : Type*} [DecidableEq X] [_root_.Fintype X]
        [_root_.Fintype O] [DecidableEq O]
        (prof : PacketProfile X Measurand Result O) (ctx : ι → Finset X),
        (∀ x o, ∃ M : MeasurementPacket World Report Trace Measurand
            Indication Result Unit Reference Procedure,
          admissible prof x M ∧ readout prof x M = o) →
        ∀ m : EmpiricalModel ctx O, IsNoncontextual ctx m.weight ↔
          ∃ G : List (GlobalRun (MeasurementPacket World Report Trace
              Measurand Indication Result Unit Reference Procedure)
              (admissible prof)),
            G ≠ [] ∧ adapt (readout prof) ctx (restrictTable ctx G) = .inr m) ∧
      (∀ {World Report Trace Measurand Indication Result Unit Reference
          Procedure : Type*} (prof : PacketProfile ChshMeasurement Measurand
            Result Bool)
          (G : List (GlobalRun (MeasurementPacket World Report Trace Measurand
            Indication Result Unit Reference Procedure) (admissible prof))),
          G ≠ [] →
          chsh (freqs (readout prof) chshContext
            (restrictTable chshContext G)) ≤ 2) ∧
      (IsGlobalSection chshContext prWeight prSigned ∧
        prSigned (globalEquiv.symm (false, false, true, false)) < 0 ∧
        ¬ IsNoncontextual chshContext prWeight) ∧
      ∃ T : ∀ xy, List (Run (MeasurementPacket Bool Bool Bool ChshMeasurement
          Bool Bool Unit Unit Unit) (admissible toyProfile) (chshContext xy)),
        adapt (readout toyProfile) chshContext T = .inr prBox ∧
        chsh (freqs (readout toyProfile) chshContext T) = 4 ∧
        IsStronglyContextual chshContext
          (freqs (readout toyProfile) chshContext T) ∧
        ¬ ∃ G : List (GlobalRun (MeasurementPacket Bool Bool Bool ChshMeasurement
            Bool Bool Unit Unit Unit) (admissible toyProfile)),
          G ≠ [] ∧ adapt (readout toyProfile) chshContext
            (restrictTable chshContext G) = .inr prBox :=
  ⟨fun prof ctx realize m =>
      noncontextual_iff_global_table (readout prof) ctx realize m,
    fun prof G hG => chsh_le_two_of_global_table (readout prof) G hG,
    prBox_signed_not_nonneg,
    pr_box_packet_table (readout toyProfile) toy_realizes⟩

end Toy

end WitnessedDifference.PacketAdapter


import Mathlib.Topology.MetricSpace.Completion

/-!
# Protected queries on a realized presentation and its metric completion

This is the metric-space statement of Appendix O.1. The source set is
arbitrary; the presentation and answer spaces are admitted metric spaces.
Completeness of the answer space is explicit when extending a query.
The total Mathlib extension construction alone certifies no agreement.
No circle character, Haar integral, physical model or authority is asserted.
-/

namespace WitnessedDifference.PresentationCompletion

open UniformSpace

universe u v w

variable {X : Type u} {P : Type v} {Y : Type w}
variable [MetricSpace P] [MetricSpace Y]

/-- The original source point, retained as a point of the actual image. -/
def imagePresentation (p : X → P) (x : X) : Set.range p :=
  ⟨p x, ⟨x, rfl⟩⟩

/-- Nearby presented values must control nearby protected answers. -/
def RelativeControl (p : X → P) (q : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x x',
    dist (p x) (p x') < δ → dist (q x) (q x') < ε

theorem relative_control_fiber_constant (p : X → P) (q : X → Y)
    (h : RelativeControl p q) {x x' : X} (hp : p x = p x') : q x = q x' := by
  by_contra hne
  have hpos : 0 < dist (q x) (q x') := dist_pos.mpr hne
  obtain ⟨δ, hδ, hc⟩ := h _ hpos
  have hd : dist (p x) (p x') < δ := by simpa [hp] using hδ
  exact (lt_irrefl _) (hc x x' hd)

/-- A chosen image witness defines a map; agreement still needs fibre control. -/
noncomputable def imageQuery (p : X → P) (q : X → Y) (s : Set.range p) : Y :=
  q (Classical.choose s.property)

theorem imageQuery_agrees (p : X → P) (q : X → Y)
    (h : RelativeControl p q) (x : X) : imageQuery p q (imagePresentation p x) = q x := by
  apply relative_control_fiber_constant p q h
  exact Classical.choose_spec (imagePresentation p x).property

theorem uniformContinuous_imageQuery (p : X → P) (q : X → Y)
    (h : RelativeControl p q) : UniformContinuous (imageQuery p q) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s t hst
  have hs := Classical.choose_spec s.property
  have ht := Classical.choose_spec t.property
  apply hc (Classical.choose s.property) (Classical.choose t.property)
  change dist (s : P) (t : P) < δ at hst
  simpa only [hs, ht] using hst

theorem relativeControl_of_uniform_factor (p : X → P) (q : X → Y)
    (g : Set.range p → Y) (hg : UniformContinuous g)
    (agrees : ∀ x, g (imagePresentation p x) = q x) : RelativeControl p q := by
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x x' hxx'
  have hdist : dist (g (imagePresentation p x)) (g (imagePresentation p x')) < ε :=
    hc hxx'
  simpa [agrees] using hdist

theorem relativeControl_iff_image_factor (p : X → P) (q : X → Y) :
    RelativeControl p q ↔ ∃ g : Set.range p → Y,
      UniformContinuous g ∧ ∀ x, g (imagePresentation p x) = q x := by
  constructor
  · intro h
    exact ⟨imageQuery p q, uniformContinuous_imageQuery p q h, imageQuery_agrees p q h⟩
  · rintro ⟨g, hg, agrees⟩
    exact relativeControl_of_uniform_factor p q g hg agrees

omit [MetricSpace P] [MetricSpace Y] in
theorem image_factors_unique (p : X → P) (q : X → Y)
    (g k : Set.range p → Y)
    (hg : ∀ x, g (imagePresentation p x) = q x)
    (hk : ∀ x, k (imagePresentation p x) = q x) : g = k := by
  funext s
  obtain ⟨x, hx⟩ := s.property
  have hs : imagePresentation p x = s := Subtype.ext hx
  calc
    g s = g (imagePresentation p x) := congrArg g hs.symm
    _ = q x := hg x
    _ = k (imagePresentation p x) := (hk x).symm
    _ = k s := congrArg k hs

/-- The construction is total; its recovery theorem requires RelativeControl. -/
noncomputable def completedQuery (p : X → P) (q : X → Y) : Completion (Set.range p) → Y :=
  Completion.extension (imageQuery p q)

theorem completedQuery_uniform [CompleteSpace Y] (p : X → P) (q : X → Y) :
    UniformContinuous (completedQuery p q) := Completion.uniformContinuous_extension

theorem completedQuery_agrees [CompleteSpace Y] (p : X → P) (q : X → Y)
    (h : RelativeControl p q) (x : X) :
    completedQuery p q (imagePresentation p x : Completion (Set.range p)) = q x := by
  rw [completedQuery, Completion.extension_coe (uniformContinuous_imageQuery p q h)]
  exact imageQuery_agrees p q h x

theorem completedQuery_unique [CompleteSpace Y] (p : X → P) (q : X → Y)
    (h : RelativeControl p q) (g : Completion (Set.range p) → Y)
    (hg : UniformContinuous g)
    (agrees : ∀ x, g (imagePresentation p x : Completion (Set.range p)) = q x) :
    completedQuery p q = g := by
  apply Completion.extension_unique (uniformContinuous_imageQuery p q h) hg
  intro s
  obtain ⟨x, hx⟩ := s.property
  have hs : imagePresentation p x = s := Subtype.ext hx
  rw [← hs]
  exact (imageQuery_agrees p q h x).trans (agrees x).symm

theorem relativeControl_iff_unique_completion [CompleteSpace Y]
    (p : X → P) (q : X → Y) :
    RelativeControl p q ↔ ∃! g : Completion (Set.range p) → Y,
      UniformContinuous g ∧ ∀ x,
        g (imagePresentation p x : Completion (Set.range p)) = q x := by
  constructor
  · intro h
    refine ⟨completedQuery p q, ⟨completedQuery_uniform p q, completedQuery_agrees p q h⟩, ?_⟩
    intro g hg
    exact (completedQuery_unique p q h g hg.1 hg.2).symm
  · rintro ⟨g, hg, _⟩
    apply relativeControl_of_uniform_factor p q (fun s => g (s : Completion (Set.range p)))
    · exact hg.1.comp (Completion.uniformContinuous_coe (Set.range p))
    · exact hg.2

section SourceTransport

variable [MetricSpace X]

theorem imagePresentation_uniform (p : X → P) (hp : UniformContinuous p) :
    UniformContinuous (imagePresentation p) := by
  rw [Metric.uniformContinuous_iff] at hp ⊢
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := hp ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  exact hc hxy

theorem query_uniform (p : X → P) (q : X → Y)
    (h : RelativeControl p q) (hp : UniformContinuous p) : UniformContinuous q := by
  have heq : imageQuery p q ∘ imagePresentation p = q :=
    funext (imageQuery_agrees p q h)
  rw [← heq]
  exact (uniformContinuous_imageQuery p q h).comp (imagePresentation_uniform p hp)

noncomputable def completedPresentation (p : X → P) :
    Completion X → Completion (Set.range p) :=
  Completion.extension (fun x => (imagePresentation p x : Completion (Set.range p)))

theorem completedPresentation_uniform (p : X → P) :
    UniformContinuous (completedPresentation p) := Completion.uniformContinuous_extension

theorem completedPresentation_agrees (p : X → P) (hp : UniformContinuous p) (x : X) :
    completedPresentation p (x : Completion X) =
      (imagePresentation p x : Completion (Set.range p)) := by
  exact Completion.extension_coe
    ((Completion.uniformContinuous_coe (Set.range p)).comp (imagePresentation_uniform p hp)) x

theorem completion_routes_commute [CompleteSpace Y] (p : X → P) (q : X → Y)
    (h : RelativeControl p q) (hp : UniformContinuous p) :
    Completion.extension q = completedQuery p q ∘ completedPresentation p := by
  apply Completion.extension_unique (query_uniform p q h hp)
    ((completedQuery_uniform p q).comp (completedPresentation_uniform p))
  intro x
  simp only [Function.comp_apply]
  rw [completedPresentation_agrees p hp x, completedQuery_agrees p q h x]

end SourceTransport

end WitnessedDifference.PresentationCompletion



import WitnessedDifference.PresentationCompletion
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.GroupCompletion

/-!
# Circle characters and the completion of a metric presentation

The character extension below retains the additive homomorphism law. The
dyadic obstruction concerns the actual real subtype with its induced metric.
These results do not formalize Pontryagin duality or the compact-open topology.
-/

noncomputable section

namespace WitnessedDifference.PresentationDuality

open UniformSpace PresentationCompletion

universe u v

/-- Relative control for the unit circle, with its chordal metric. -/
def RelativeControlCircle {X : Type u} {P : Type v} [MetricSpace P]
    (p : X → P) (χ : X → Circle) : Prop := RelativeControl p χ

theorem character_pc_of_lipschitz {X : Type u} {P : Type v} [MetricSpace P]
    (p : X → P) (χ : X → Circle) (K : ℝ)
    (hK : ∀ x x', dist (χ x) (χ x') ≤ K * dist (p x) (p x')) :
    RelativeControl p χ := by
  intro ε hε
  have hpos : 0 < |K| + 1 := by positivity
  refine ⟨ε / (|K| + 1), div_pos hε hpos, ?_⟩
  intro x y hxy
  calc
    dist (χ x) (χ y) ≤ K * dist (p x) (p y) := hK x y
    _ ≤ (|K| + 1) * dist (p x) (p y) := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      linarith [le_abs_self K]
    _ < ε := (lt_div_iff₀' hpos).mp hxy

section CharacterExtension

variable {X : Type u} {P : Type v} [AddGroup X] [AddCommGroup P]
variable [MetricSpace P] [IsUniformAddGroup P]

/-- Fibre control descends a character to the actual presentation subgroup. -/
def imageCharacter (p : X →+ P) (χ : X →+ Additive Circle)
    (h : RelativeControl p χ) : p.range →+ Additive Circle where
  toFun := imageQuery p χ
  map_zero' := by
    have hp : imagePresentation p (0 : X) = (0 : p.range) := Subtype.ext p.map_zero
    rw [← hp, imageQuery_agrees p χ h, map_zero]
  map_add' s t := by
    obtain ⟨x, hx⟩ := s.property
    obtain ⟨y, hy⟩ := t.property
    have hs : imagePresentation p x = s := Subtype.ext hx
    have ht : imagePresentation p y = t := Subtype.ext hy
    have hst : imagePresentation p (x + y) = s + t := by
      apply Subtype.ext
      change p (x + y) = (s : P) + (t : P)
      rw [map_add, hx, hy]
    rw [← hst, ← hs, ← ht]
    simp only [imageQuery_agrees p χ h, map_add]

/-- Relative control gives a unique continuous homomorphic circle extension. -/
theorem unique_character_extension_to_completion (p : X →+ P)
    (χ : X →+ Additive Circle) (h : RelativeControl p χ) :
    ∃! g : Completion p.range →+ Additive Circle,
      Continuous g ∧ ∀ x,
        g ((p.rangeRestrict x : p.range) : Completion p.range) = χ x := by
  let f := imageCharacter p χ h
  have hf : UniformContinuous f := uniformContinuous_imageQuery p χ h
  refine ⟨f.extension hf.continuous, ⟨f.continuous_extension hf.continuous, ?_⟩, ?_⟩
  · intro x
    rw [f.extension_coe hf.continuous]
    exact imageQuery_agrees p χ h x
  · intro g hg
    have hu := (relativeControl_iff_unique_completion p χ).mp h
    have hgu : UniformContinuous (g : Completion p.range → Additive Circle) :=
      uniformContinuous_addMonoidHom_of_continuous hg.1
    have hfu : UniformContinuous (f.extension hf.continuous : Completion p.range → Additive Circle) :=
      uniformContinuous_addMonoidHom_of_continuous (f.continuous_extension hf.continuous)
    apply DFunLike.coe_injective
    exact hu.unique ⟨hgu, hg.2⟩
      ⟨hfu,
        fun x => (f.extension_coe hf.continuous _).trans (imageQuery_agrees p χ h x)⟩

end CharacterExtension

/-- Real dyadics, allowing integer exponents exactly as in the Lane E statement. -/
def RealDyadics : Set ℝ := {x | ∃ n k : ℤ, x = (k : ℝ) / (2 : ℝ) ^ n}

theorem sqrt_two_not_mem_realDyadics : Real.sqrt 2 ∉ RealDyadics := by
  rintro ⟨n, k, hk⟩
  apply irrational_sqrt_two
  refine ⟨(k : ℚ) / (2 : ℚ) ^ n, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_zpow, Rat.cast_ofNat] using hk.symm

/-- Dyadic floor approximations to sqrt(2) converge in the ambient real line. -/
theorem dyadic_sqrt_two_tendsto :
    Filter.Tendsto (fun n : ℕ => (⌊Real.sqrt 2 * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (Real.sqrt 2)) := by
  exact (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg 2)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

/-- The induced real metric on the dyadic rationals is not complete. -/
theorem dyadic_subspace_not_complete : ¬ CompleteSpace RealDyadics := by
  intro h
  have hc : IsClosed RealDyadics := (completeSpace_coe_iff_isComplete.mp h).isClosed
  apply sqrt_two_not_mem_realDyadics
  apply hc.mem_of_tendsto dyadic_sqrt_two_tendsto
  exact Filter.Eventually.of_forall fun n =>
    ⟨(n : ℤ), (⌊Real.sqrt 2 * (2 : ℝ) ^ n⌋₊ : ℤ), by simp⟩

end WitnessedDifference.PresentationDuality


import WitnessedDifference.PresentationDuality
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Protected subgroups and continuous circle characters

The quotient carries its quotient topology. Character separation is an explicit
mathematical hypothesis, not a consequence of completeness. The source theorem
uses the stated PC/extension correspondence; no LCA theorem is asserted here.
-/

noncomputable section

namespace WitnessedDifference.ProtectedCharacterQuotient

open Topology
open ContinuousMonoidHom
open PresentationCompletion

abbrev Character (H : Type*) [AddGroup H] [TopologicalSpace H] :=
  ContinuousAddMonoidHom H (Additive Circle)

variable {H : Type*} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]

def doubleAnnihilator (N : AddSubgroup H) : AddSubgroup H where
  carrier := {x | ∀ χ : Character H, N ≤ χ.toAddMonoidHom.ker → χ x = 0}
  zero_mem' := by intro χ _; exact map_zero χ
  add_mem' := by
    intro x y hx hy χ hχ
    simp only [map_add, hx χ hχ, hy χ hχ, add_zero]
  neg_mem' := by
    intro x hx χ hχ
    simp only [map_neg, hx χ hχ, neg_zero]

def CharactersSeparate (H : Type*) [AddGroup H] [TopologicalSpace H] : Prop :=
  ∀ x : H, (∀ χ : Character H, χ x = 0) → x = 0

omit [IsTopologicalAddGroup H] in
theorem subgroup_le_doubleAnnihilator (N : AddSubgroup H) :
    N ≤ doubleAnnihilator N := by
  intro x hx χ hχ
  exact hχ hx

theorem character_vanishes_closure_iff (N : AddSubgroup H) (χ : Character H) :
    N.topologicalClosure ≤ χ.toAddMonoidHom.ker ↔ N ≤ χ.toAddMonoidHom.ker := by
  constructor
  · exact fun h => N.le_topologicalClosure.trans h
  · intro h
    exact N.topologicalClosure_minimal h (isClosed_eq χ.continuous continuous_const)

def quotientCharacter (N : AddSubgroup H) (χ : Character H)
    (hχ : N ≤ χ.toAddMonoidHom.ker) : Character (H ⧸ N) where
  toAddMonoidHom := QuotientAddGroup.lift N χ.toAddMonoidHom hχ
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk N).continuous_iff.mpr
    χ.continuous

omit [IsTopologicalAddGroup H] in
@[simp] theorem quotientCharacter_mk (N : AddSubgroup H) (χ : Character H)
    (hχ : N ≤ χ.toAddMonoidHom.ker) (x : H) :
    quotientCharacter N χ hχ (QuotientAddGroup.mk x) = χ x := rfl

def pullbackCharacter (N : AddSubgroup H) (ψ : Character (H ⧸ N)) : Character H where
  toAddMonoidHom := ψ.toAddMonoidHom.comp (QuotientAddGroup.mk' N)
  continuous_toFun := ψ.continuous.comp QuotientAddGroup.continuous_mk

omit [IsTopologicalAddGroup H] in
theorem pullbackCharacter_vanishes (N : AddSubgroup H) (ψ : Character (H ⧸ N)) :
    N ≤ (pullbackCharacter N ψ).toAddMonoidHom.ker := by
  intro x hx
  change ψ (QuotientAddGroup.mk x) = 0
  rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]

omit [IsTopologicalAddGroup H] in
theorem quotientCharacter_unique (N : AddSubgroup H) (χ : Character H)
    (hχ : N ≤ χ.toAddMonoidHom.ker) (ψ : Character (H ⧸ N))
    (hψ : ∀ x : H, ψ (QuotientAddGroup.mk x) = χ x) :
    ψ = quotientCharacter N χ hχ := by
  apply ContinuousAddMonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact hψ x

omit [IsTopologicalAddGroup H] in
theorem mem_doubleAnnihilator_iff_quotient (N : AddSubgroup H) (x : H) :
    x ∈ doubleAnnihilator N ↔
      ∀ ψ : Character (H ⧸ N), ψ (QuotientAddGroup.mk x) = 0 := by
  constructor
  · intro hx ψ
    exact hx (pullbackCharacter N ψ) (pullbackCharacter_vanishes N ψ)
  · intro hx χ hχ
    exact hx (quotientCharacter N χ hχ)

omit [IsTopologicalAddGroup H] in
theorem doubleAnnihilator_eq_iff_quotient_separates (N : AddSubgroup H) :
    doubleAnnihilator N = N ↔ CharactersSeparate (H ⧸ N) := by
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    apply (QuotientAddGroup.eq_zero_iff y).mpr
    rw [← h]
    exact (mem_doubleAnnihilator_iff_quotient N y).mpr hx
  · intro h
    apply le_antisymm _ (subgroup_le_doubleAnnihilator N)
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff x).mp
    exact h _ ((mem_doubleAnnihilator_iff_quotient N x).mp hx)

section Source

variable {G : Type*} [AddCommGroup G]

def restrictedDoubleAnnihilator (p : G →+ H) (A : AddSubgroup G) : AddSubgroup G :=
  (doubleAnnihilator (A.map p).topologicalClosure).comap p

theorem protected_closure_le (p : G →+ H) (A : AddSubgroup G) :
    (A.map p).topologicalClosure.comap p ≤ restrictedDoubleAnnihilator p A := by
  exact AddSubgroup.comap_mono (subgroup_le_doubleAnnihilator _)

theorem source_exact_iff_image_separated (p : G →+ H) (A : AddSubgroup G) :
    restrictedDoubleAnnihilator p A = (A.map p).topologicalClosure.comap p ↔
      ∀ g : G,
        (∀ ψ : Character (H ⧸ (A.map p).topologicalClosure),
          ψ (QuotientAddGroup.mk (p g)) = 0) →
        p g ∈ (A.map p).topologicalClosure := by
  constructor
  · intro h g hg
    have hmem : g ∈ restrictedDoubleAnnihilator p A :=
      (mem_doubleAnnihilator_iff_quotient _ _).mpr hg
    rwa [h] at hmem
  · intro h
    apply le_antisymm _ (protected_closure_le p A)
    intro g hg
    exact h g ((mem_doubleAnnihilator_iff_quotient _ _).mp hg)

theorem source_exact_of_quotient_separates (p : G →+ H) (A : AddSubgroup G)
    (h : CharactersSeparate (H ⧸ (A.map p).topologicalClosure)) :
    restrictedDoubleAnnihilator p A = (A.map p).topologicalClosure.comap p := by
  unfold restrictedDoubleAnnihilator
  rw [(doubleAnnihilator_eq_iff_quotient_separates _).mpr h]

theorem source_recovery_iff (p : G →+ H) (A : AddSubgroup G)
    (h : CharactersSeparate (H ⧸ (A.map p).topologicalClosure)) :
    restrictedDoubleAnnihilator p A = A ↔ (A.map p).topologicalClosure.comap p = A := by
  rw [source_exact_of_quotient_separates p A h]

theorem protected_closure_recovery_iff (p : G →+ H) (A : AddSubgroup G) :
    (A.map p).topologicalClosure.comap p = A ↔
      p.ker ≤ A ∧ ∀ g : G, p g ∈ (A.map p).topologicalClosure → p g ∈ A.map p := by
  constructor
  · intro h
    constructor
    · intro g hg
      rw [← h]
      change p g ∈ (A.map p).topologicalClosure
      change p g = 0 at hg
      rw [hg]
      exact (A.map p).topologicalClosure.zero_mem
    · intro g hg
      have ha : g ∈ A := by rw [← h]; exact hg
      exact AddSubgroup.mem_map.mpr ⟨g, ha, rfl⟩
  · rintro ⟨hker, hclosed⟩
    apply le_antisymm
    · intro g hg
      obtain ⟨a, ha, hag⟩ := hclosed g hg
      have hk : g - a ∈ p.ker := by
        change p (g - a) = 0
        rw [map_sub, hag, sub_self]
      simpa using A.add_mem (hker hk) ha
    · intro a ha
      exact (A.map p).le_topologicalClosure (AddSubgroup.mem_map.mpr ⟨a, ha, rfl⟩)

end Source
end WitnessedDifference.ProtectedCharacterQuotient

namespace WitnessedDifference.ProtectedCharacterQuotient

open PresentationCompletion

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable [MetricSpace H] [IsTopologicalAddGroup H]

def pcDoubleAnnihilator (p : G →+ H) (A : AddSubgroup G) : Set G :=
  {g | ∀ χ : G →+ Additive Circle,
    RelativeControl p χ → A ≤ χ.ker → χ g = 0}

theorem pcDoubleAnnihilator_eq (p : G →+ H) (A : AddSubgroup G)
    (extension : ∀ χ : G →+ Additive Circle,
      RelativeControl p χ ↔ ∃ ψ : Character H, ∀ g, ψ (p g) = χ g) :
    pcDoubleAnnihilator p A = (restrictedDoubleAnnihilator p A : Set G) := by
  ext g
  constructor
  · intro hg ψ hψ
    let χ := ψ.toAddMonoidHom.comp p
    have hc : RelativeControl p χ := (extension χ).mpr ⟨ψ, fun _ => rfl⟩
    apply hg χ hc
    intro a ha
    exact hψ ((A.map p).le_topologicalClosure (AddSubgroup.mem_map.mpr ⟨a, ha, rfl⟩))
  · intro hg χ hc hA
    obtain ⟨ψ, hψ⟩ := (extension χ).mp hc
    rw [← hψ g]
    apply hg ψ
    apply (character_vanishes_closure_iff (A.map p) ψ).mpr
    rintro _ ⟨a, ha, rfl⟩
    change ψ (p a) = 0
    rw [hψ a]
    exact hA ha

end WitnessedDifference.ProtectedCharacterQuotient


import Mathlib
import WitnessedDifference.EmpiricalModel

/-!
# The tolerant packet adapter

`WDP-CH19-P02` builds an empirical model from a table of measurement packets
when the frequencies agree exactly on every overlap of contexts, and refuses
the table otherwise. The interface `WDP-CH19-O01` stays open for tables whose
frequencies agree only up to sampling error. This module gives the part of that
case that needs no probability model.

* `WDP-CH19-P06`. The signalling defect `pairDefect` of two contexts is the
  `ℓ¹` distance between the two overlap marginals of their weights. The tolerant
  adapter `adaptTol` accepts a table exactly when no context is empty and every
  pairwise defect is at most `ε`, returns the table of frequencies, and
  otherwise names the empty context or the pair whose defect exceeds `ε`. At
  `ε = 0` it accepts exactly the tables the exact adapter accepts, and
  acceptance is monotone in `ε`. If the weights are within `ε` in `ℓ¹`, in every
  context, of a compatible model, then every pairwise defect is at most `2ε`, so
  the defect is a computable necessary test for the sampling hypothesis.
* `WDP-CH19-P07`. On a cover with two contexts the test is also sufficient:
  averaging the two overlap marginals and rescaling the conditionals gives a
  compatible model within `D/2` in `ℓ¹` of each context, where `D` is the
  defect. So a compatible model within `ε` of both contexts exists exactly when
  `D ≤ 2ε`.

The sampling hypothesis here is a declared closeness to a compatible model. It
is not derived from a trial protocol or an independence assumption (§13.6,
§9.9), and covers with three or more contexts are not treated: their exact
distance to the compatible polytope is a linear program. This file declares no
synthetic axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.ToleranceAdapter

open Finset WitnessedDifference.Empirical

universe u v w z

/-! ## The signalling defect -/

section Defect

variable {X : Type u} [DecidableEq X] {O : Type v} [Fintype O] [DecidableEq O]
  {ι : Type w}

/-- The `ℓ¹` distance between two weights on the sections of `C`. -/
def l1 {C : Finset X} (p q : (C → O) → ℚ) : ℚ :=
  ∑ s, |p s - q s|

/-- The signalling defect of contexts `i` and `j`: the `ℓ¹` distance between
the marginals of their weights on the overlap. -/
def pairDefect (ctx : ι → Finset X) (w : ∀ i, (ctx i → O) → ℚ) (i j : ι) : ℚ :=
  ∑ t : ↥(ctx i ∩ ctx j) → O,
    |marginal inter_subset_left (w i) t - marginal inter_subset_right (w j) t|

/-- Every pairwise defect is at most `ε`. -/
def IsTolerant (ctx : ι → Finset X) (w : ∀ i, (ctx i → O) → ℚ) (ε : ℚ) : Prop :=
  ∀ i j, pairDefect ctx w i j ≤ ε

theorem pairDefect_nonneg (ctx : ι → Finset X) (w : ∀ i, (ctx i → O) → ℚ)
    (i j : ι) : 0 ≤ pairDefect ctx w i j :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem pairDefect_eq_zero_iff (ctx : ι → Finset X) (w : ∀ i, (ctx i → O) → ℚ)
    (i j : ι) :
    pairDefect ctx w i j = 0 ↔ ∀ t : ↥(ctx i ∩ ctx j) → O,
      marginal inter_subset_left (w i) t = marginal inter_subset_right (w j) t := by
  unfold pairDefect
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp [sub_eq_zero]

/-- At `ε = 0` the tolerance condition is exactly compatibility. -/
theorem isTolerant_zero_iff (ctx : ι → Finset X) (w : ∀ i, (ctx i → O) → ℚ) :
    IsTolerant ctx w 0 ↔ Compatible ctx w := by
  constructor
  · intro h i j t
    exact (pairDefect_eq_zero_iff ctx w i j).1
      (le_antisymm (h i j) (pairDefect_nonneg ctx w i j)) t
  · intro h i j
    exact ((pairDefect_eq_zero_iff ctx w i j).2 (h i j)).le

theorem IsTolerant.mono {ctx : ι → Finset X} {w : ∀ i, (ctx i → O) → ℚ}
    {ε ε' : ℚ} (h : IsTolerant ctx w ε) (hε : ε ≤ ε') : IsTolerant ctx w ε' :=
  fun i j => (h i j).trans hε

theorem marginal_sub {C D : Finset X} (h : D ⊆ C) (p q : (C → O) → ℚ)
    (t : D → O) :
    marginal h p t - marginal h q t =
      ∑ s ∈ univ.filter (fun s => restrict h s = t), (p s - q s) := by
  simp [marginal, Finset.sum_sub_distrib]

/-- Marginalization does not increase the `ℓ¹` distance. -/
theorem l1_marginal_le {C D : Finset X} (h : D ⊆ C) (p q : (C → O) → ℚ) :
    ∑ t : D → O, |marginal h p t - marginal h q t| ≤ l1 p q := by
  calc ∑ t : D → O, |marginal h p t - marginal h q t|
      = ∑ t : D → O, |∑ s ∈ univ.filter (fun s => restrict h s = t), (p s - q s)| := by
        simp_rw [marginal_sub]
    _ ≤ ∑ t : D → O, ∑ s ∈ univ.filter (fun s => restrict h s = t), |p s - q s| :=
        Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    _ = l1 p q := Finset.sum_fiberwise (s := univ) (g := restrict h) (f := fun s => |p s - q s|)

/-- `WDP-CH19-P06`. If the weights are within `ε` in `ℓ¹`, in every context, of
a compatible model, then every pairwise signalling defect is at most `2ε`. -/
theorem tolerant_of_within (ctx : ι → Finset X) (w : ∀ i, (ctx i → O) → ℚ)
    (m : EmpiricalModel ctx O) {ε : ℚ} (hw : ∀ i, l1 (w i) (m.weight i) ≤ ε) :
    IsTolerant ctx w (2 * ε) := by
  intro i j
  unfold pairDefect
  calc ∑ t : ↥(ctx i ∩ ctx j) → O,
        |marginal inter_subset_left (w i) t - marginal inter_subset_right (w j) t|
      ≤ ∑ t : ↥(ctx i ∩ ctx j) → O,
        (|marginal inter_subset_left (w i) t - marginal inter_subset_left (m.weight i) t| +
          |marginal inter_subset_right (w j) t -
            marginal inter_subset_right (m.weight j) t|) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hc := m.compatible i j t
        have h1 := abs_sub_le (marginal inter_subset_left (w i) t)
          (marginal inter_subset_left (m.weight i) t)
          (marginal inter_subset_right (w j) t)
        have h2 : |marginal inter_subset_left (m.weight i) t -
              marginal inter_subset_right (w j) t| =
            |marginal inter_subset_right (w j) t -
              marginal inter_subset_right (m.weight j) t| := by
          rw [hc, abs_sub_comm]
        rw [h2] at h1
        exact h1
    _ = ∑ t : ↥(ctx i ∩ ctx j) → O,
          |marginal inter_subset_left (w i) t - marginal inter_subset_left (m.weight i) t| +
        ∑ t : ↥(ctx i ∩ ctx j) → O,
          |marginal inter_subset_right (w j) t -
            marginal inter_subset_right (m.weight j) t| := Finset.sum_add_distrib
    _ ≤ ε + ε := add_le_add ((l1_marginal_le _ _ _).trans (hw i))
        ((l1_marginal_le _ _ _).trans (hw j))
    _ = 2 * ε := by ring

end Defect

/-! ## `WDP-CH19-P07`: exact repair on a two-context cover -/

section Repair

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T] [DecidableEq S]

/-- The mass that `p` puts over the point `t` of `T`. -/
def fibreMass (π : S → T) (p : S → ℚ) (t : T) : ℚ :=
  ∑ s ∈ univ.filter (fun s => π s = t), p s

/-- Rescale the conditionals of `p` over each point `t` so that the mass over
`t` becomes `ν t`. Where `p` has no mass over `t`, put `ν t` on the chosen
point `c t`. -/
def repairWeight (π : S → T) (c : T → S) (p : S → ℚ) (ν : T → ℚ) (s : S) : ℚ :=
  (if fibreMass π p (π s) = 0 then 0 else p s * ν (π s) / fibreMass π p (π s)) +
    (if fibreMass π p (π s) = 0 ∧ s = c (π s) then ν (π s) else 0)

theorem sum_fibreMass (π : S → T) (p : S → ℚ) :
    ∑ t, fibreMass π p t = ∑ s, p s :=
  Finset.sum_fiberwise (s := univ) (g := π) (f := p)

theorem repairWeight_nonneg (π : S → T) (c : T → S) {p : S → ℚ}
    (hp : ∀ s, 0 ≤ p s) {ν : T → ℚ} (hν : ∀ t, 0 ≤ ν t) (s : S) :
    0 ≤ repairWeight π c p ν s := by
  unfold repairWeight
  have hm : 0 ≤ fibreMass π p (π s) := Finset.sum_nonneg fun s _ => hp s
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hp s) (hν _)) hm
  · split_ifs
    · exact hν _
    · exact le_rfl

theorem fibreMass_repair (π : S → T) (c : T → S) (hc : ∀ t, π (c t) = t)
    {p : S → ℚ} (hp : ∀ s, 0 ≤ p s) (ν : T → ℚ) (t : T) :
    fibreMass π (repairWeight π c p ν) t = ν t := by
  unfold fibreMass repairWeight
  have hfib : ∀ s ∈ univ.filter (fun s => π s = t), π s = t := fun s hs =>
    (Finset.mem_filter.1 hs).2
  rw [Finset.sum_congr rfl fun s hs => by rw [hfib s hs]]
  rw [Finset.sum_add_distrib]
  by_cases hz : ∑ s ∈ univ.filter (fun s => π s = t), p s = 0
  · have hz' : fibreMass π p t = 0 := hz
    simp only [hz', if_true, true_and, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single (c t)]
    · simp [hc]
    · intro s hs hne
      have := hfib s hs
      simp [this, hne]
    · intro h
      simp [hc] at h
  · have hz' : fibreMass π p t ≠ 0 := hz
    simp only [hz', if_false, false_and, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    change fibreMass π p t * ν t / fibreMass π p t = ν t
    field_simp

theorem l1_repair (π : S → T) (c : T → S) (hc : ∀ t, π (c t) = t)
    {p : S → ℚ} (hp : ∀ s, 0 ≤ p s) {ν : T → ℚ} (hν : ∀ t, 0 ≤ ν t) :
    ∑ s, |p s - repairWeight π c p ν s| = ∑ t, |fibreMass π p t - ν t| := by
  rw [← Finset.sum_fiberwise (s := univ) (g := π)
    (f := fun s => |p s - repairWeight π c p ν s|)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hfib : ∀ s ∈ univ.filter (fun s => π s = t), π s = t := fun s hs =>
    (Finset.mem_filter.1 hs).2
  by_cases hz : fibreMass π p t = 0
  · have hpz : ∀ s ∈ univ.filter (fun s => π s = t), p s = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hp s).1 hz
      exact this
    have hrw : ∀ s ∈ univ.filter (fun s => π s = t),
        |p s - repairWeight π c p ν s| = if s = c t then ν t else 0 := by
      intro s hs
      have h1 := hfib s hs
      have h2 := hpz s hs
      simp only [repairWeight, h1, h2, hz, if_true, true_and, zero_mul, zero_div,
        zero_add, zero_sub]
      split_ifs
      · rw [abs_neg, abs_of_nonneg (hν t)]
      · simp
    rw [Finset.sum_congr rfl hrw, Finset.sum_eq_single (c t)]
    · rw [hz, if_pos rfl, zero_sub, abs_neg, abs_of_nonneg (hν t)]
    · intro s _ hne
      simp [hne]
    · intro h
      simp [hc] at h
  · have hpos : 0 < fibreMass π p t :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hp s) (Ne.symm hz)
    have hrw : ∀ s ∈ univ.filter (fun s => π s = t),
        |p s - repairWeight π c p ν s| =
          p s * (|fibreMass π p t - ν t| / fibreMass π p t) := by
      intro s hs
      have h1 := hfib s hs
      simp only [repairWeight, h1, hz, if_false, false_and, add_zero]
      have : p s - p s * ν t / fibreMass π p t =
          p s * ((fibreMass π p t - ν t) / fibreMass π p t) := by
        field_simp
      rw [this, abs_mul, abs_of_nonneg (hp s), abs_div, abs_of_pos hpos]
    rw [Finset.sum_congr rfl hrw, ← Finset.sum_mul]
    change fibreMass π p t * (|fibreMass π p t - ν t| / fibreMass π p t) = _
    field_simp

end Repair

theorem marginal_transport {X : Type u} [DecidableEq X] {O : Type v} [Fintype O]
    [DecidableEq O] {C D D' : Finset X} (e : D = D') (h : D ⊆ C) (h' : D' ⊆ C)
    (p : (C → O) → ℚ) (t : D' → O) :
    marginal h p (fun x => t ⟨x.1, by rw [← e]; exact x.2⟩) = marginal h' p t := by
  subst e
  rfl

section TwoContexts

variable {X : Type u} [DecidableEq X] {O : Type v} [Fintype O] [DecidableEq O]
  [Nonempty O]

/-- Extend an overlap section by the first outcome on the remaining
measurements. -/
noncomputable def extend {C D : Finset X} (h : D ⊆ C) (t : D → O) : C → O :=
  fun x => if hx : x.1 ∈ D then t ⟨x.1, hx⟩ else Classical.arbitrary O

theorem restrict_extend {C D : Finset X} (h : D ⊆ C) (t : D → O) :
    Empirical.restrict h (extend h t) = t := by
  funext x
  simp [Empirical.restrict, extend, x.2]

variable (ctx : Bool → Finset X)

/-- The overlap marginal of context `false`. -/
abbrev mL (w : ∀ i, (ctx i → O) → ℚ) (t : ↥(ctx false ∩ ctx true) → O) : ℚ :=
  marginal (inter_subset_left (s₁ := ctx false) (s₂ := ctx true)) (w false) t

/-- The overlap marginal of context `true`. -/
abbrev mR (w : ∀ i, (ctx i → O) → ℚ) (t : ↥(ctx false ∩ ctx true) → O) : ℚ :=
  marginal (inter_subset_right (s₁ := ctx false) (s₂ := ctx true)) (w true) t

/-- The average of the two overlap marginals. -/
noncomputable def avgMarginal (w : ∀ i, (ctx i → O) → ℚ)
    (t : ↥(ctx false ∩ ctx true) → O) : ℚ :=
  (mL ctx w t + mR ctx w t) / 2

/-- The repaired weight of context `i`: rescale to the average overlap
marginal. -/
noncomputable def repair2 (w : ∀ i, (ctx i → O) → ℚ) :
    ∀ i, (ctx i → O) → ℚ
  | false => repairWeight
      (Empirical.restrict (inter_subset_left (s₁ := ctx false) (s₂ := ctx true)))
      (extend inter_subset_left) (w false) (avgMarginal ctx w)
  | true => repairWeight
      (Empirical.restrict (inter_subset_right (s₁ := ctx false) (s₂ := ctx true)))
      (extend inter_subset_right) (w true) (avgMarginal ctx w)

theorem sum_avgMarginal (w : ∀ i, (ctx i → O) → ℚ)
    (hn : ∀ i, ∑ s, w i s = 1) : ∑ t, avgMarginal ctx w t = 1 := by
  have e0 : ∑ t, mL ctx w t = 1 :=
    (sum_fibreMass (Empirical.restrict
      (inter_subset_left (s₁ := ctx false) (s₂ := ctx true))) (w false)).trans (hn false)
  have e1 : ∑ t, mR ctx w t = 1 :=
    (sum_fibreMass (Empirical.restrict
      (inter_subset_right (s₁ := ctx false) (s₂ := ctx true))) (w true)).trans (hn true)
  simp only [avgMarginal, ← Finset.sum_div, Finset.sum_add_distrib, e0, e1]
  norm_num

/-- `WDP-CH19-P07`. On a cover with two contexts and nonempty outcomes, a table
of nonnegative normalized weights has a compatible model whose weight in each
context is at `ℓ¹` distance exactly `D/2`, where `D` is the signalling
defect. -/
theorem exists_repair (w : ∀ i, (ctx i → O) → ℚ) (hw : ∀ i s, 0 ≤ w i s)
    (hn : ∀ i, ∑ s, w i s = 1) :
    ∃ m : EmpiricalModel ctx O,
      ∀ i, l1 (w i) (m.weight i) = pairDefect ctx w false true / 2 := by
  have hμ0 : ∀ t : ↥(ctx false ∩ ctx true) → O, 0 ≤ mL ctx w t := fun t =>
    Finset.sum_nonneg fun s _ => hw false s
  have hμ1 : ∀ t : ↥(ctx false ∩ ctx true) → O, 0 ≤ mR ctx w t := fun t =>
    Finset.sum_nonneg fun s _ => hw true s
  have hν : ∀ t : ↥(ctx false ∩ ctx true) → O, 0 ≤ avgMarginal ctx w t := fun t => by
    have := hμ0 t
    have := hμ1 t
    unfold avgMarginal
    positivity
  have hc0 : ∀ t : ↥(ctx false ∩ ctx true) → O, Empirical.restrict (inter_subset_left (s₁ := ctx false) (s₂ := ctx true))
      (extend (inter_subset_left (s₁ := ctx false) (s₂ := ctx true)) t) = t :=
    fun t => restrict_extend _ t
  have hc1 : ∀ t : ↥(ctx false ∩ ctx true) → O, Empirical.restrict (inter_subset_right (s₁ := ctx false) (s₂ := ctx true))
      (extend (inter_subset_right (s₁ := ctx false) (s₂ := ctx true)) t) = t :=
    fun t => restrict_extend _ t
  have hm0 : ∀ t : ↥(ctx false ∩ ctx true) → O, fibreMass (Empirical.restrict (inter_subset_left (s₁ := ctx false) (s₂ := ctx true)))
      (repair2 ctx w false) t = avgMarginal ctx w t := fun t =>
    fibreMass_repair _ _ hc0 (hw false) _ t
  have hm1 : ∀ t : ↥(ctx false ∩ ctx true) → O, fibreMass (Empirical.restrict (inter_subset_right (s₁ := ctx false) (s₂ := ctx true)))
      (repair2 ctx w true) t = avgMarginal ctx w t := fun t =>
    fibreMass_repair _ _ hc1 (hw true) _ t
  have hnn : ∀ i s, 0 ≤ repair2 ctx w i s := by
    intro i s
    cases i
    · exact repairWeight_nonneg _ _ (hw false) hν s
    · exact repairWeight_nonneg _ _ (hw true) hν s
  have hsum : ∀ i, ∑ s, repair2 ctx w i s = 1 := by
    intro i
    cases i
    · rw [← Finset.sum_fiberwise (s := univ) (g := restrict (inter_subset_left
        (s₁ := ctx false) (s₂ := ctx true)))]
      change ∑ t, fibreMass _ (repair2 ctx w false) t = 1
      simp_rw [hm0]
      exact sum_avgMarginal ctx w hn
    · rw [← Finset.sum_fiberwise (s := univ) (g := restrict (inter_subset_right
        (s₁ := ctx false) (s₂ := ctx true)))]
      change ∑ t, fibreMass _ (repair2 ctx w true) t = 1
      simp_rw [hm1]
      exact sum_avgMarginal ctx w hn
  have hcomp : Compatible ctx (repair2 ctx w) := by
    intro i j t
    cases i <;> cases j
    · rfl
    · exact (hm0 t).trans (hm1 t).symm
    · have e : ctx true ∩ ctx false = ctx false ∩ ctx true := Finset.inter_comm _ _
      let t' : ↥(ctx false ∩ ctx true) → O := fun x => t ⟨x.1, by rw [e]; exact x.2⟩
      have ht : t = fun x => t' ⟨x.1, by rw [← e]; exact x.2⟩ := rfl
      rw [ht, marginal_transport e inter_subset_left inter_subset_right,
        marginal_transport e inter_subset_right inter_subset_left]
      exact (hm1 t').trans (hm0 t').symm
    · rfl
  refine ⟨⟨repair2 ctx w, hnn, hsum, hcomp⟩, ?_⟩
  have hD : pairDefect ctx w false true = ∑ t, |mL ctx w t - mR ctx w t| := rfl
  intro i
  cases i
  · unfold l1
    change ∑ s, |w false s - repairWeight _ _ (w false) (avgMarginal ctx w) s| = _
    rw [l1_repair _ _ hc0 (hw false) hν, hD, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    change |mL ctx w t - avgMarginal ctx w t| = _
    unfold avgMarginal
    rw [show mL ctx w t - (mL ctx w t + mR ctx w t) / 2 =
        (mL ctx w t - mR ctx w t) / 2 by ring, abs_div]
    norm_num
  · unfold l1
    change ∑ s, |w true s - repairWeight _ _ (w true) (avgMarginal ctx w) s| = _
    rw [l1_repair _ _ hc1 (hw true) hν, hD, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    change |mR ctx w t - avgMarginal ctx w t| = _
    unfold avgMarginal
    rw [show mR ctx w t - (mL ctx w t + mR ctx w t) / 2 =
        (mR ctx w t - mL ctx w t) / 2 by ring, abs_div, abs_sub_comm]
    norm_num

/-- `WDP-CH19-P07`, bundled. On a two-context cover a compatible model within
`ε` in `ℓ¹` of every context exists exactly when the signalling defect is at
most `2ε`. -/
theorem two_context_tolerance_iff (w : ∀ i, (ctx i → O) → ℚ) (hw : ∀ i s, 0 ≤ w i s)
    (hn : ∀ i, ∑ s, w i s = 1) (ε : ℚ) :
    (∃ m : EmpiricalModel ctx O, ∀ i, l1 (w i) (m.weight i) ≤ ε) ↔
      pairDefect ctx w false true ≤ 2 * ε := by
  constructor
  · rintro ⟨m, hm⟩
    exact tolerant_of_within ctx w m hm false true
  · intro h
    obtain ⟨m, hm⟩ := exists_repair ctx w hw hn
    exact ⟨m, fun i => by rw [hm i]; linarith⟩

end TwoContexts

/-! ## The typed tolerant adapter -/

section Adapter

variable {X : Type u} [DecidableEq X] {O : Type v} [Fintype O] [DecidableEq O]
  {ι : Type w} {P : Type z} {admissible : X → P → Prop} (readout : X → P → O)

/-- Why the tolerant adapter declines a table. -/
inductive TolRefusal (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) (ε : ℚ) : Type (max u v w)
  /-- Context `i` has no runs, so it has no frequencies. -/
  | emptyContext (i : ι) (empty : T i = [])
  /-- The frequencies of contexts `i` and `j` disagree on their overlap by more
  than `ε` in `ℓ¹`. -/
  | excessSignalling (i j : ι)
      (excess : ε < pairDefect ctx (freqs readout ctx T) i j)

/-- What the tolerant adapter returns: the frequencies of a table in which no
context is empty and every pairwise defect is at most `ε`. It is a model only
up to `ε`: its overlap marginals need not agree. -/
structure TolerantModel (ctx : ι → Finset X) (O : Type v) [Fintype O]
    [DecidableEq O] (ε : ℚ) where
  weight : ∀ i, (ctx i → O) → ℚ
  nonneg : ∀ i s, 0 ≤ weight i s
  normalized : ∀ i, ∑ s, weight i s = 1
  tolerant : IsTolerant ctx weight ε

open Classical in
/-- The tolerant map from run tables on a declared cover. -/
noncomputable def adaptTol (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) (ε : ℚ) :
    TolRefusal readout ctx T ε ⊕ TolerantModel ctx O ε :=
  if h : ∃ i, T i = [] then .inl (.emptyContext h.choose h.choose_spec)
  else if hc : IsTolerant ctx (freqs readout ctx T) ε then
    .inr
      { weight := freqs readout ctx T
        nonneg := fun i s => freq_nonneg readout (T i) s
        normalized := fun i => sum_freq readout (T i) fun he => h ⟨i, he⟩
        tolerant := hc }
  else
    have h2 : ∃ i j, ε < pairDefect ctx (freqs readout ctx T) i j := by
      simpa [IsTolerant, not_forall, not_le] using hc
    .inl (.excessSignalling h2.choose h2.choose_spec.choose
      h2.choose_spec.choose_spec)

/-- The tolerant adapter returns `m` exactly when no context is empty and `m`
is the table of frequencies. -/
theorem adaptTol_eq_inr_iff (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) (ε : ℚ)
    (m : TolerantModel ctx O ε) :
    adaptTol readout ctx T ε = .inr m ↔
      (∀ i, T i ≠ []) ∧ m.weight = freqs readout ctx T := by
  unfold adaptTol
  split_ifs with h hc
  · simp only [false_iff, not_and]
    obtain ⟨i, hi⟩ := h
    exact fun hne => absurd hi (hne i)
  · constructor
    · intro hm
      have hw : (⟨freqs readout ctx T, fun i s => freq_nonneg readout (T i) s,
          fun i => sum_freq readout (T i) fun he => h ⟨i, he⟩, hc⟩ :
            TolerantModel ctx O ε) = m := Sum.inr.inj hm
      exact ⟨fun i he => h ⟨i, he⟩, by rw [← hw]⟩
    · rintro ⟨_, hw⟩
      congr 1
      cases m
      simp only at hw
      subst hw
      rfl
  · simp only [false_iff, not_and]
    intro _ hw
    exact hc (hw ▸ m.tolerant)

/-- The tolerant adapter succeeds exactly when no context is empty and every
pairwise defect of the frequencies is at most `ε`. -/
theorem adaptTol_succeeds_iff (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) (ε : ℚ) :
    (∃ m, adaptTol readout ctx T ε = .inr m) ↔
      (∀ i, T i ≠ []) ∧ IsTolerant ctx (freqs readout ctx T) ε := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hne, hw⟩ := (adaptTol_eq_inr_iff readout ctx T ε m).1 hm
    exact ⟨hne, hw ▸ m.tolerant⟩
  · rintro ⟨hne, hc⟩
    exact ⟨⟨freqs readout ctx T, fun i s => freq_nonneg readout (T i) s,
      fun i => sum_freq readout (T i) (hne i), hc⟩,
      (adaptTol_eq_inr_iff readout ctx T ε _).2 ⟨hne, rfl⟩⟩

/-- Acceptance is monotone in the tolerance. -/
theorem adaptTol_mono (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) {ε ε' : ℚ} (hε : ε ≤ ε') :
    (∃ m, adaptTol readout ctx T ε = .inr m) →
      ∃ m, adaptTol readout ctx T ε' = .inr m := by
  intro h
  obtain ⟨hne, ht⟩ := (adaptTol_succeeds_iff readout ctx T ε).1 h
  exact (adaptTol_succeeds_iff readout ctx T ε').2 ⟨hne, ht.mono hε⟩

/-- `WDP-CH19-P06`. At tolerance `0` the tolerant adapter accepts exactly the
tables that the exact adapter of `WDP-CH19-P02` accepts, with the same
frequencies. -/
theorem adaptTol_zero_iff_adapt (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) :
    (∃ m, adaptTol readout ctx T 0 = .inr m) ↔
      ∃ m, adapt readout ctx T = .inr m := by
  rw [adaptTol_succeeds_iff, adapt_succeeds_iff, isTolerant_zero_iff]

/-- `WDP-CH19-P06`, bundled. -/
theorem tolerant_adapter_signature (ctx : ι → Finset X)
    (T : ∀ i, List (Run P admissible (ctx i))) :
    ((∃ m, adaptTol readout ctx T 0 = .inr m) ↔ ∃ m, adapt readout ctx T = .inr m) ∧
      (∀ ε ε' : ℚ, ε ≤ ε' → (∃ m, adaptTol readout ctx T ε = .inr m) →
        ∃ m, adaptTol readout ctx T ε' = .inr m) ∧
      (∀ (m : EmpiricalModel ctx O) (ε : ℚ),
        (∀ i, l1 (freqs readout ctx T i) (m.weight i) ≤ ε) →
          IsTolerant ctx (freqs readout ctx T) (2 * ε)) :=
  ⟨adaptTol_zero_iff_adapt readout ctx T, fun _ _ h => adaptTol_mono readout ctx T h,
    fun m _ h => tolerant_of_within ctx _ m h⟩

end Adapter

end WitnessedDifference.ToleranceAdapter


