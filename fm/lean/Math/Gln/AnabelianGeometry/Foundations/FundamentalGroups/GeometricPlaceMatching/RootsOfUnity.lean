import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.InertiaKummerRoot
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Divisible

noncomputable section

namespace PadicSections
namespace G

open B

section One
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem exists_pow_eq_proL (hl : l.Prime) (hlk : (l : ka) ≠ 0) (f : proL ka K l) :
    ∃ y : proL ka K l, y ^ l = f := by
  obtain ⟨y, hy⟩ := exists_pow_eq_in_maxProL hl hlk (⟨(f : AlgebraicClosure K), f.2⟩ : M ka K l)
  refine ⟨⟨(y : AlgebraicClosure K), y.2⟩, Subtype.ext ?_⟩
  have := congrArg (fun w : M ka K l => (w : AlgebraicClosure K)) hy
  simpa using this

end One

theorem prime_natCast_ne_zero_of_charP_of_ne {ka : Type} [Field ka] {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p)
    (hc : CharP ka p) : (l : ka) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff ka p] at h
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm

theorem exists_primitiveRoot_pow_eq_of_pow_eq_one {F : Type} [Field F] {l : ℕ} (hl : l.Prime) {ζ ω : F}
    (hζ : IsPrimitiveRoot ζ l) (hω : ω ^ l = 1) : ∃ i : ℕ, ζ ^ i = ω := by
  haveI : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hω
  exact ⟨i, hi⟩

theorem exists_map_root_eq_primitiveRoot_pow_mul {F : Type} [Field F] {l : ℕ} (hl : l.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ l)
    (σ : F ≃+* F) {y f : F} (hy : y ^ l = f) (hf0 : f ≠ 0) (hσf : σ f = f) :
    ∃ i : ℕ, σ y = ζ ^ i * y := by
  have hy0 : y ≠ 0 := by rintro rfl; apply hf0; rw [← hy, zero_pow hl.ne_zero]
  have hω : (σ y / y) ^ l = 1 := by
    rw [div_pow, ← map_pow, hy, hσf, div_self hf0]
  obtain ⟨i, hi⟩ := exists_primitiveRoot_pow_eq_of_pow_eq_one hl hζ hω
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hy0]⟩

end G
end PadicSections

end
