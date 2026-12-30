import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxSiHa

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfAxPl

section gen
variable {A : Type} [CommRing A] (p f : ℕ) (si : A →+* A)

def IsFrobeniusCongruentModP (a : A) : Prop := ∃ c, si a - a ^ (p ^ f) = (p : A) * c

theorem cg_add (hp : p.Prime) {a b : A} (ha : IsFrobeniusCongruentModP p f si a) (hb : IsFrobeniusCongruentModP p f si b) : IsFrobeniusCongruentModP p f si (a + b) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp a b f
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨c + d - a * b * r, ?_⟩
  rw [map_add, hr]
  linear_combination hc + hd

theorem cg_mul {a b : A} (ha : IsFrobeniusCongruentModP p f si a) (hb : IsFrobeniusCongruentModP p f si b) : IsFrobeniusCongruentModP p f si (a * b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨c * si b + a ^ (p ^ f) * d, ?_⟩
  rw [map_mul, mul_pow]
  linear_combination (si b) * hc + a ^ (p ^ f) * hd

theorem cg_neg (hp : p.Prime) (hf : 1 ≤ f) {a : A} (ha : IsFrobeniusCongruentModP p f si a) : IsFrobeniusCongruentModP p f si (-a) := by
  obtain ⟨c, hc⟩ := ha
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have he : Even (2 ^ f) := (Nat.even_pow).mpr ⟨even_two, by omega⟩
    refine ⟨-c - a ^ (2 ^ f), ?_⟩
    rw [map_neg, he.neg_pow]
    push_cast
    linear_combination -hc
  · have ho : Odd (p ^ f) := hodd.pow
    refine ⟨-c, ?_⟩
    rw [map_neg, ho.neg_pow]
    linear_combination -hc

theorem cg_one : IsFrobeniusCongruentModP p f si (1 : A) := ⟨0, by simp⟩

theorem cg_pow {a : A} (ha : IsFrobeniusCongruentModP p f si a) (n : ℕ) : IsFrobeniusCongruentModP p f si (a ^ n) := by
  induction n with
  | zero => simpa using cg_one p f si
  | succ n ih => rw [pow_succ]; exact cg_mul p f si ih ha

theorem cg_inv {e u : A} (he : IsFrobeniusCongruentModP p f si e) (hue : u * e = 1) : IsFrobeniusCongruentModP p f si u := by
  obtain ⟨c, hc⟩ := he
  have h2 : si u * si e = 1 := by rw [← map_mul, hue, map_one]
  have h3 : (u * e) ^ (p ^ f) = 1 := by rw [hue, one_pow]
  refine ⟨-(si u * u ^ (p ^ f) * c), ?_⟩
  linear_combination (-(si u * u ^ (p ^ f))) * hc + u ^ (p ^ f) * h2 - si u * h3

theorem cg_fix {a : A} (h1 : si a = a) (h2 : a ^ (p ^ f) = a) : IsFrobeniusCongruentModP p f si a := ⟨0, by rw [h1, h2]; simp⟩

end gen

end GeoOfAxSiHa
end G
end PadicSections
