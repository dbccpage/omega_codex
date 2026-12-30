import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs

namespace PadicSections
namespace G

theorem t2Space_of_padic_moduleTopology (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] : T2Space E := by
  let e := (Module.finBasis ℚ_[l] E).equivFun
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact T2Space.of_injective_continuous e.injective hc

theorem frobenius_apply_const {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
    (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : HE.FrobAt g w) :
    ∀ x ∈ HE.kSet (K := K) p, g x = x ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  rintro x ⟨n, hn, hx⟩
  set q := Nat.card (IsLocalRing.ResidueField (HE.below w))
  have hm : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hxw : x ∈ w := by
    by_contra hxs
    rw [← w.valuation_le_one_iff, not_le] at hxs
    have := lt_self_pow₀ hxs hm
    rw [← map_pow, hx] at this
    exact lt_irrefl _ this
  set y := g x - x ^ q
  have hy : y ^ (p ^ n) = y := by
    simp only [y]
    rw [sub_pow_char_pow, ← map_pow, hx, ← pow_mul, mul_comm, pow_mul, hx]
  have hv : w.valuation y < 1 := hg.2 x hxw
  by_contra hne
  have hy0 : y ≠ 0 := sub_ne_zero.2 hne
  have h1 : y ^ (p ^ n - 1) = 1 := by
    apply mul_right_cancel₀ hy0
    rw [← pow_succ, Nat.sub_add_cancel hm.le, hy, one_mul]
  have h2 : w.valuation y ^ (p ^ n - 1) < 1 :=
    pow_lt_one₀ zero_le hv (by omega)
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

end G
end PadicSections
