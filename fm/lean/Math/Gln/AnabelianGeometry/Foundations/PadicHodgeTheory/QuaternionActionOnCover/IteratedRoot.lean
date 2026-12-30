import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.TiltOfIsometryStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section R
variable {B : Type} [Field B] [IsAlgClosed B] {l : ℕ} [Fact l.Prime] [CharP B l]

theorem eq_of_pow_prime_pow_eq₃ (k : ℕ) {u v : B} (h : u ^ l ^ k = v ^ l ^ k) : u = v := by
  have : (u - v) ^ l ^ k = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : l.Prime).pos k).ne' |>.1 this)

def PrimePowerRoot (l k : ℕ) [Fact l.Prime] (x : B) : B :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : l.Prime).pos k))

theorem primePowerRoot_pow (k : ℕ) (x : B) : PrimePowerRoot l k x ^ l ^ k = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : l.Prime).pos k))

theorem primePowerRoot_eq_of_pow_eq (k : ℕ) {x y : B} (h : y ^ l ^ k = x) : PrimePowerRoot l k x = y :=
  eq_of_pow_prime_pow_eq₃ k (by rw [primePowerRoot_pow, h])

theorem primePowerRoot_add (k : ℕ) (x y : B) : PrimePowerRoot l k (x + y) = PrimePowerRoot l k x + PrimePowerRoot l k y :=
  primePowerRoot_eq_of_pow_eq k (by rw [add_pow_char_pow, primePowerRoot_pow, primePowerRoot_pow])

theorem primePowerRoot_mul (k : ℕ) (x y : B) : PrimePowerRoot l k (x * y) = PrimePowerRoot l k x * PrimePowerRoot l k y :=
  primePowerRoot_eq_of_pow_eq k (by rw [mul_pow, primePowerRoot_pow, primePowerRoot_pow])

theorem primePowerRoot_one (k : ℕ) : PrimePowerRoot l k (1 : B) = 1 := primePowerRoot_eq_of_pow_eq k (one_pow _)

theorem primePowerRoot_exponent_zero (x : B) : PrimePowerRoot l 0 x = x := primePowerRoot_eq_of_pow_eq 0 (by simp)

theorem primePowerRoot_succ_pow (k : ℕ) (x : B) : PrimePowerRoot l (k + 1) x ^ l = PrimePowerRoot l k x :=
  (primePowerRoot_eq_of_pow_eq k (by rw [← pow_mul, ← pow_succ', primePowerRoot_pow])).symm

end R

section N
variable {B : Type} [NormedField B] [IsAlgClosed B] {l : ℕ} [Fact l.Prime] [CharP B l]

theorem norm_primePowerRoot_pow (k : ℕ) (x : B) : ‖PrimePowerRoot l k x‖ ^ l ^ k = ‖x‖ := by
  rw [← norm_pow, primePowerRoot_pow]

theorem norm_primePowerRoot_le_one (k : ℕ) {x : B} (hx : ‖x‖ ≤ 1) : ‖PrimePowerRoot l k x‖ ≤ 1 := by
  by_contra h
  push Not at h
  have := one_lt_pow₀ h (pow_pos (Fact.out : l.Prime).pos k).ne'
  rw [norm_primePowerRoot_pow] at this
  linarith

end N
end PadicSections.G.LocalCurveModels
