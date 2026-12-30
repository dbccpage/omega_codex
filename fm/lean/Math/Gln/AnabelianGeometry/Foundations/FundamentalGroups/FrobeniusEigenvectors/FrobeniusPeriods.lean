import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsionStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.PicardFrobeniusFixedClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.AutomorphismPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.Iterates

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ringChar_prime_of_frobenius {q : ℕ} (s : ConstantPreservingAut₃ k F) (hq : ∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) : (ringChar k).Prime := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
  · exact h
  · exfalso
    obtain ⟨d, hd, rfl⟩ := hq
    have := hs 0
    rw [h, zero_pow (by omega), pow_zero, map_zero, map_zero] at this
    exact zero_ne_one this

theorem frobenius_iterate_algebraMap₂ {q : ℕ} (s : ConstantPreservingAut₃ k F)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) (m : ℕ) (c : k) :
    (⇑s.σ)^[m] (algebraMap k F c) = algebraMap k F (c ^ (q ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, hs, ← map_pow, ← pow_mul, ← pow_succ]

theorem exists_pow_ringChar_pow_eq_self {q : ℕ} (s : ConstantPreservingAut₃ k F) (hq : ∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q)
    (ho : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) :
    ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (ringChar k ^ n) = x := by
  intro x
  obtain ⟨d, hd, rfl⟩ := hq
  obtain ⟨m, hm, hx⟩ := exists_iterate_eq_self_of_finite_orbit₂ (⇑s.σ) s.σ.injective (algebraMap k F x)
    (ho (algebraMap k F x))
  rw [frobenius_iterate_algebraMap₂ s hs m x] at hx
  refine ⟨d * m, Nat.mul_pos (by omega) hm, ?_⟩
  rw [pow_mul]
  exact (algebraMap k F).injective hx

theorem constantPreservingAut_pow_apply₂ (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s n).σ x = (⇑s.σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, Function.iterate_succ_apply']

end

end G
end PadicSections

end
