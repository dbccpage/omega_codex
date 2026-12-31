import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.ApproximationReduction

noncomputable section

namespace PadicSections
namespace G

theorem discreteValuationSubringMaximal_zpow {F : Type} [Field F] (U : ValuationSubring F) {t : F} (h1 : t ∈ U)
    (h2 : t⁻¹ ∈ U) (j : ℤ) : t ^ j ∈ U := by
  rcases j with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact U.pow_mem h1 n
  · rw [zpow_negSucc, ← inv_pow]; exact U.pow_mem h2 _

theorem discreteValuationSubringMaximal_holds : DiscreteValuationSubringMaximal := by
  intro F _ V V' t ht1 htm hto hV' hle
  by_contra hne
  have hsub : ¬ (V' : Set F) ⊆ V := fun h => hne (le_antisymm hle (fun x hx => h hx))
  obtain ⟨y, hyV', hyV⟩ := Set.not_subset.1 hsub
  have hy0 : y ≠ 0 := fun h => hyV (h ▸ V.zero_mem)
  have hvy : 1 < V.valuation y := by
    by_contra h; push Not at h; exact hyV ((V.valuation_le_one_iff y).1 h)
  obtain ⟨m, hm⟩ := hto y hy0
  have hvy0 : V.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hvt0 : V.valuation t ≠ 0 := by
    intro h0
    rw [h0] at hm
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, zpow_zero] at hm; rw [hm] at hvy; exact lt_irrefl _ hvy
    · rw [zero_zpow m hm0] at hm; exact hvy0 hm
  have ht0 : t ≠ 0 := fun h => hvt0 (by rw [h, map_zero])
  have hmneg : m < 0 := by
    by_contra h
    push Not at h
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast] at hm
    have : V.valuation t ^ n ≤ 1 := pow_le_one₀ zero_le' ht1.le
    rw [← hm] at this
    exact lt_irrefl _ (lt_of_lt_of_le hvy this)
  obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hmneg.le
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; omega
  have htV : t ∈ V := (V.valuation_le_one_iff t).1 ht1.le
  set u := y * t ^ n with hu
  have hvu : V.valuation u = 1 := by
    rw [hu, map_mul, hm, hn, map_pow, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hvt0)]
  have hu0 : u ≠ 0 := mul_ne_zero hy0 (pow_ne_zero _ ht0)
  have huV : u⁻¹ ∈ V := by
    apply (V.valuation_le_one_iff _).1; rw [map_inv₀, hvu, inv_one]
  have hti : t⁻¹ ∈ V' := by
    have he : t⁻¹ = y * u⁻¹ * t ^ (n - 1) := by
      rw [hu]
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      field_simp
      rw [Nat.succ_sub_one, pow_succ, mul_comm]
    rw [he]
    exact V'.mul_mem _ _ (V'.mul_mem _ _ hyV' (hle huV)) (hle (V.pow_mem htV _))
  apply hV'
  refine eq_top_iff.2 fun z _ => ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · exact V'.zero_mem
  obtain ⟨j, hj⟩ := hto z hz0
  have hw : z * (t ^ j)⁻¹ ∈ V := by
    apply (V.valuation_le_one_iff _).1
    rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero _ hvt0)]
  have hzz : z = z * (t ^ j)⁻¹ * t ^ j := by
    rw [inv_mul_cancel_right₀ (zpow_ne_zero _ ht0)]
  rw [hzz]
  exact V'.mul_mem _ _ (hle hw) (discreteValuationSubringMaximal_zpow V' (hle htV) hti j)

end G
end PadicSections

end
