import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

namespace PadicSections
namespace G

open B WeilBoundSetting Polynomial

noncomputable def PicZeroToPicHom (k L : Type) [Field k] [Field L] [Algebra k L] :
    PicardZero k L →+ Pic k L :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisors k L).subtype fun D hD => by
    rw [AddSubgroup.mem_comap]
    exact AddSubgroup.mem_addSubgroupOf.1 hD

theorem isAlgebraicOverFiniteField_of_pow_eq {p : ℕ} {k : Type} [Field k] (hp : p.Prime)
    (h : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) : PadicSections.V.IsAlgebraicOverFiniteField k := by
  intro x
  obtain ⟨n, hn, hx⟩ := h x
  have h2 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨X ^ (p ^ n) - X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast h2
  · simp [Polynomial.eval₂_sub, hx]

theorem picZeroDivisibleByPrime_holds : PicZeroDivisibleByPrimeNeChar := by
  intro p k L _ _ _ g d s hF l hl hlp x hx
  have := hF.closed
  have := hF.char
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hF.prime hl).1 h).symm
  obtain ⟨D, rfl⟩ := hx
  obtain ⟨y0, hy0⟩ := PadicSections.K.picZero_divisible_finiteField_closure k L (isAlgebraicOverFiniteField_of_pow_eq hF.prime hF.existsPowPrimePowEqSelf) hF.fun_field l
    hl.one_lt.le hl0 (QuotientAddGroup.mk D)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y0
  refine ⟨PicZeroToPicHom k L (QuotientAddGroup.mk E), ⟨E, rfl⟩, ?_⟩
  rw [← map_nsmul, hy0]
  rfl

end G
end PadicSections
