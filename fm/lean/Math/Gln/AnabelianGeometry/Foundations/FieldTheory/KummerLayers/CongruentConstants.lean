import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.FiniteOrderAutomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

namespace PadicSections
namespace G

theorem rootSystem_add_pow_eq {k : Type} [Field k] {l : ℕ} {z : ℕ → k} (hz : twRoots k l z) (c : ℕ) :
    ∀ b : ℕ, z (c + b) ^ (l ^ b) = z c := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, pow_succ, mul_comm, pow_mul, (hz (c + b)).2, ih]

theorem const_eq_of_valuation_sub_lt_one {k E : Type} [Field k] [Field E] (i : k →+* E) (W : ValuationSubring E)
    (hk : ∀ c : k, i c ∈ W) {a b : k} (h : W.valuation (i a - i b) < 1) : a = b := by
  by_contra hab
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have := valuation_const_eq_one₅ i W hk hne
  rw [map_sub] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem zmod_cast_eq_of_primitiveRoot_pow_eq_zpow {k : Type} [Field k] {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (j : ℕ) (m : ℤ) (h : ζ ^ j = ζ ^ m) : ((j : ℕ) : ZMod n) = ((m : ℤ) : ZMod n) := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne n)
  have h1 : ζ ^ (m - (j : ℤ)) = 1 := by
    rw [zpow_sub₀ h0, ← h, zpow_natCast, div_self (pow_ne_zero _ h0)]
  have h2 := (hζ.zpow_eq_one_iff_dvd (m - (j : ℤ))).mp h1
  rw [← Int.cast_natCast]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (j : ℤ) m n).mpr h2

end G
end PadicSections
