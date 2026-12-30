import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.FiniteCase

noncomputable section

namespace PadicSections
namespace G
namespace WeightedZetaTruncation

open PowerSeries HR PowerSeriesDlog EulerProductValuationRing OrbitEulerProductCoeff PermPowerOrbits
open Classical

theorem coeff_zero_weightedOrbitZeta {k Xt : Type} [Field k] (ph : Equiv.Perm Xt)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (w : Xt → k) :
    coeff 0 (weightedOrbitZeta ph w) = 1 := by
  obtain ⟨h1, -⟩ := weightZetaRules_holds k Xt ph hfin
  have h := h1 w 0
  have hz : (fun x => (0 : k) * w x) = 0 := funext fun x => by simp
  rw [hz, weightZeta_zero] at h
  have h2 := congrArg (coeff 0) h
  rw [coeff_rescale, pow_zero, one_mul, coeff_one, if_pos rfl] at h2
  exact h2.symm

theorem X_pow_dvd_weightedOrbitZeta_sub_indicator {k Xt : Type} [Field k] (ph : Equiv.Perm Xt)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (w : Xt → k)
    (Y : Set Xt) (hYs : ∀ x, ph x ∈ Y ↔ x ∈ Y) (M : ℕ)
    (hY : ∀ x j, 1 ≤ j → j ≤ M → (ph ^ j) x = x → x ∈ Y) :
    X ^ (M + 1) ∣ weightedOrbitZeta ph w - weightedOrbitZeta ph (Y.indicator w) := by
  obtain ⟨-, -, h3, -⟩ := weightZetaRules_holds k Xt ph hfin
  rw [h3 w Y hYs]
  have hV : X ^ (M + 1) ∣ weightedOrbitZeta ph (Yᶜ.indicator w) - 1 := by
    refine X_pow_dvd_iff.mpr fun m hm => ?_
    rcases m with _ | m
    · rw [map_sub, coeff_zero_weightedOrbitZeta ph hfin, coeff_one, if_pos rfl, sub_self]
    · rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero m), sub_zero, coeff_zetaW_eq_finsum]
      refine finsum_eq_zero_of_forall_eq_zero fun E => ?_
      rw [finsum_eq_if]
      split_ifs with hE
      swap
      · rfl
      by_contra hne
      obtain ⟨hinv, hsum⟩ := hE
      have hE0 : E.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
        subst h
        simp at hsum
      obtain ⟨x, hx⟩ := hE0
      obtain ⟨j, hj1, hjc, hjx⟩ := exists_perm_pow_eq_self_of_mem_support ph E hinv x hx
      have hxY : x ∈ Y := hY x j hj1 (by have := finsupp_card_support_le_sum E; omega) hjx
      exact weightZetaTerm_ne _ E hne x hx (by simp [hxY])
  have e : weightedOrbitZeta ph (Y.indicator w) * weightedOrbitZeta ph (Yᶜ.indicator w) - weightedOrbitZeta ph (Y.indicator w) =
      weightedOrbitZeta ph (Y.indicator w) * (weightedOrbitZeta ph (Yᶜ.indicator w) - 1) := by ring
  rw [e]
  exact dvd_mul_of_dvd_right hV _

end WeightedZetaTruncation
end G
end PadicSections
