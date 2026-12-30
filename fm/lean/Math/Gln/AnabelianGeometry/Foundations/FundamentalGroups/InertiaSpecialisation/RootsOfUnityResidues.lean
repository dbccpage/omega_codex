import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.CanonicalGeneratorReduction

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

theorem rootOfUnityResidueInjective_holds : RootOfUnityResidueInjective := by
  intro K _ p l n a u hl hu b x y hx hy hxN hyN hres
  obtain ⟨-, hp, hpl, hch, -, -⟩ := hu
  have hN0 : l ^ b ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hyN
    exact zero_ne_one hyN
  set z := x * y⁻¹ with hzdef
  have hzN : z ^ (l ^ b) = 1 := by rw [hzdef, mul_pow, inv_pow, hxN, hyN, inv_one, mul_one]
  have hzu : z ∈ u := mem_valuationSubring_of_pow_eq_one₃ u z _ hN0 hzN
  by_contra hne
  have hz1 : z ≠ 1 := by
    intro h
    apply hne
    have : x = z * y := by rw [hzdef, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    rw [this, h, one_mul]
  have hsum : ∑ i ∈ Finset.range (l ^ b), z ^ i = 0 := by
    have := mul_geom_sum z (l ^ b)
    rw [hzN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz1)
  let zu : u := ⟨z, hzu⟩
  let xu : u := ⟨x, hx⟩
  let yu : u := ⟨y, hy⟩
  have hsumu : ∑ i ∈ Finset.range (l ^ b), zu ^ i = 0 := by
    apply Subtype.ext
    simpa [zu] using hsum
  have hzy : zu * yu = xu := by
    apply Subtype.ext
    show z * y = x
    rw [hzdef, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  have hyunit : IsUnit yu := by
    have h : yu ^ (l ^ b) = 1 := by
      apply Subtype.ext
      simpa [yu] using hyN
    exact (Units.ofPowEqOne yu (l ^ b) h hN0).isUnit
  have hry : IsLocalRing.residue u yu ≠ 0 := by
    intro h
    rw [IsLocalRing.residue_eq_zero_iff] at h
    exact (IsLocalRing.mem_maximalIdeal _).1 h hyunit
  have hrz : IsLocalRing.residue u zu = 1 := by
    have h1 : IsLocalRing.residue u zu * IsLocalRing.residue u yu = 1 * IsLocalRing.residue u yu := by
      rw [← map_mul, hzy, one_mul]
      exact hres
    exact mul_right_cancel₀ hry h1
  have h2 := congrArg (IsLocalRing.residue u) hsumu
  rw [map_sum, map_zero] at h2
  simp only [map_pow, hrz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : p ∣ l ^ b := (CharP.cast_eq_zero_iff (ClosureResidueField u) p _).1 (by exact_mod_cast h2)
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h3))

end G
end PadicSections
