import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicRootsField

open Polynomial

theorem ext {F k C : Type} [Field F] [Field k] [Field C] [IsAlgClosed C] (p : ℕ) (hp : p.Prime)
    (hk : ∀ y : k, ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y) (φ : F →+* k) (ψ0 : F →+* C) :
    ∃ ψ : k →+* C, ∀ x, ψ (φ x) = ψ0 x := by
  letI : Algebra F k := φ.toAlgebra
  letI : Algebra F C := ψ0.toAlgebra
  haveI : Algebra.IsAlgebraic F k := by
    refine ⟨fun y => ?_⟩
    obtain ⟨n, hn, h⟩ := hk y
    have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
    refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero F h1, ?_⟩
    simp [h]
  let f : k →ₐ[F] C := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

theorem rootsPow {F : Type} [Field F] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) [CharP F p] (b : ℕ) :
    ∃ N, 1 ≤ N ∧ ∀ x ∈ HE.rootsField F l b, x ^ (p ^ N) = x := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hpl : p = l
  · subst hpl
    refine ⟨1, le_rfl, ?_⟩
    have hle : HE.rootsField F p b ≤ (iterateFrobenius F p 1).eqLocusField (RingHom.id F) := by
      rw [HE.rootsField, Subfield.closure_le]
      intro r hr
      simp only [Set.mem_setOf_eq] at hr
      have h0 : (r - 1) ^ (p ^ b) = 0 := by rw [sub_pow_char_pow, hr, one_pow, sub_self]
      have h1 : r = 1 := sub_eq_zero.mp (pow_eq_zero_iff (pow_pos hp.pos b).ne' |>.mp h0)
      show iterateFrobenius F p 1 r = r
      rw [h1, map_one]
    intro x hx
    exact hle hx
  · refine ⟨Nat.totient (l ^ b), Nat.totient_pos.mpr (pow_pos hl.pos b), ?_⟩
    have hmod : p ^ Nat.totient (l ^ b) ≡ 1 [MOD l ^ b] :=
      Nat.ModEq.pow_totient (Nat.Coprime.pow_right b ((Nat.coprime_primes hp hl).mpr hpl))
    have hle : HE.rootsField F l b ≤ (iterateFrobenius F p (Nat.totient (l ^ b))).eqLocusField
        (RingHom.id F) := by
      rw [HE.rootsField, Subfield.closure_le]
      intro r hr
      simp only [Set.mem_setOf_eq] at hr
      show iterateFrobenius F p _ r = r
      rw [iterateFrobenius_def, pow_eq_pow_mod _ hr, hmod, ← pow_eq_pow_mod _ hr, pow_one]
    intro x hx
    exact hle hx

theorem rootsFin {F : Type} [Field F] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) [CharP F p] (b : ℕ) :
    (HE.rootsField F l b : Set F).Finite := by
  obtain ⟨N, hN, h⟩ := rootsPow p l hp hl b (F := F)
  have h1 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  refine (Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F h1)).subset ?_
  intro x hx
  simp [h x hx]

end CyclotomicRootsField
end G
end PadicSections
