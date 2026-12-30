import Mathlib

namespace PadicSections
namespace G

def TracePoly64 {R : Type*} [CommRing R] (w : R) : R := w + w ^ 2 + w ^ 4 + w ^ 8 + w ^ 16 + w ^ 32

def TraceCrossPoly64 {R : Type*} [CommRing R] (w : R) : R :=
  w ^ 3 + w ^ 5 + w ^ 9 + w ^ 17 + w ^ 33 + w ^ 6 + w ^ 10 + w ^ 18 + w ^ 34 + w ^ 12 + w ^ 20 +
    w ^ 36 + w ^ 24 + w ^ 40 + w ^ 48

theorem tracePoly64_sq {R : Type*} [CommRing R] (w : R) (h : w ^ 64 = w) :
    TracePoly64 w ^ 2 = TracePoly64 w + 2 * TraceCrossPoly64 w := by
  unfold TracePoly64 TraceCrossPoly64; linear_combination h

theorem map_tracePoly64 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w : R) :
    f (TracePoly64 w) = TracePoly64 (f w) := by simp [TracePoly64]

theorem map_traceCrossPoly64 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w : R) :
    f (TraceCrossPoly64 w) = TraceCrossPoly64 (f w) := by simp [TraceCrossPoly64]

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]

theorem finrank_zmod_two_eq_six_of_card_eq_64 (hq : Fintype.card F = 64) : Module.finrank (ZMod 2) F = 6 := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [hq, ZMod.card] at h
  exact (Nat.pow_right_injective (le_refl 2) (show 2 ^ 6 = 2 ^ Module.finrank (ZMod 2) F by rw [← h])).symm

theorem algebraMap_trace_eq_tracePoly64 (hq : Fintype.card F = 64) (a : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F a) = TracePoly64 a := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_zmod_two_eq_six_of_card_eq_64 hq, Nat.card_zmod]
  simp [Finset.sum_range_succ, TracePoly64]

theorem trace_sq_eq_trace_of_card_eq_64 (hq : Fintype.card F = 64) (a : F) :
    Algebra.trace (ZMod 2) F (a ^ 2) = Algebra.trace (ZMod 2) F a := by
  apply (algebraMap (ZMod 2) F).injective
  rw [algebraMap_trace_eq_tracePoly64 hq, algebraMap_trace_eq_tracePoly64 hq]
  have h : a ^ 64 = a := by rw [← hq]; exact FiniteField.pow_card a
  unfold TracePoly64; linear_combination h

end G
end PadicSections
