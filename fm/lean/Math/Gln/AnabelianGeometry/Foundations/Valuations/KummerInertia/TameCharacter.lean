import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.RamificationLemmas

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_algEquiv_sub_self_lt_one {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (O : ValuationSubring A)
    (V : HPlace k L) (hO : O.comap (algebraMap L A) = V.1) (g : A ≃ₐ[L] A)
    (hg : ∀ y, g y ∈ O ↔ y ∈ O) (a : A) (ha : a ∈ O) : O.valuation (g a - a) < 1 := by
  have hdeg : V.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V
  have hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O := by
    intro c
    have := V.2.1 c
    rw [← hO] at this
    exact this
  have hres : ∀ x : L, O.valuation (algebraMap L A x) ≤ 1 →
      ∃ c : k, O.valuation (algebraMap L A x - algebraMap L A (algebraMap k L c)) < 1 := by
    intro x hx
    have hx' : x ∈ V.1 := by
      rw [← hO, ValuationSubring.mem_comap]
      exact (O.valuation_le_one_iff _).1 hx
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ V hdeg hx'
    refine ⟨c, ?_⟩
    rw [← hO] at hc
    have := (valuation_comap_lt_one_iff₁₆ (algebraMap L A) O _).1 hc
    rwa [map_sub] at this
  obtain ⟨c, hc⟩ := towersResA_main (k := k) O hk hres a (Algebra.IsAlgebraic.isAlgebraic a) ha
  set C := algebraMap L A (algebraMap k L c)
  have hgC : g C = C := g.commutes _
  have h1 : O.valuation (g (a - C)) < 1 := valuation_map_lt_one_of_stabilizes O g hg hc
  have e : g a - a = g (a - C) - (a - C) := by
    rw [map_sub, hgC]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

theorem prime_dvd_of_valuation_pow_mul_zpow_eq_one {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] [IsAlgClosed A] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] {l : ℕ}
    (hl : l.Prime) (z : ℕ → k) (hz : IsPrimitiveRoot (z 1) l) (O : ValuationSubring A)
    (V : HPlace k L) (hO : O.comap (algebraMap L A) = V.1) (g : A ≃ₐ[L] A)
    (hg : ∀ y, g y ∈ O ↔ y ∈ O) (t : L) (ht : IsUnif V t)
    (hgt : ∀ y : A, y ^ l = algebraMap L A t → g y = algebraMap L A (algebraMap k L (z 1)) * y)
    (x : A) (hx0 : x ≠ 0) (hgx : g x = x) (s : ℤ)
    (hs : O.valuation (x ^ l * (algebraMap L A t) ^ (-s)) = 1) : (l : ℤ) ∣ s := by
  have ht0 : t ≠ 0 := by
    intro h
    apply Voc_unif_ne_zero V ht
    rw [h, map_zero]
  set T := algebraMap L A t with hT
  have hT0 : T ≠ 0 := (_root_.map_ne_zero _).2 ht0
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq T hl.pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hy
    exact hT0 hy.symm
  set w := y ^ s * x⁻¹ with hw
  have hwl : w ^ l = (x ^ l * T ^ (-s))⁻¹ := by
    rw [hw, mul_pow, ← zpow_natCast (y ^ s), ← zpow_mul, mul_comm s, zpow_mul, zpow_natCast, hy,
      inv_pow, mul_inv, zpow_neg, inv_inv, mul_comm]
  have hwv : O.valuation w = 1 := by
    refine valuation_eq_one_of_pow₃ O hl.ne_zero ?_
    rw [hwl, map_inv₀, hs, inv_one]
  have hwO : w ∈ O := (O.valuation_le_one_iff _).1 hwv.le
  set ζ := algebraMap L A (algebraMap k L (z 1)) with hζ
  have hgw : g w = ζ ^ s * w := by
    rw [hw, map_mul, map_zpow₀, map_inv₀, hgt y hy, hgx, mul_zpow]
    ring
  have hlt := valuation_algEquiv_sub_self_lt_one hF O V hO g hg w hwO
  rw [hgw, show ζ ^ s * w - w = (ζ ^ s - 1) * w by ring, map_mul, hwv, mul_one] at hlt
  have hz1 : z 1 ^ s = 1 := by
    by_contra hne
    have hc0 : z 1 ^ s - 1 ≠ 0 := sub_ne_zero.2 hne
    have hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O := by
      intro c
      have := V.2.1 c
      rw [← hO] at this
      exact this
    have himg : ζ ^ s - 1 = algebraMap L A (algebraMap k L (z 1 ^ s - 1)) := by
      rw [map_sub, map_sub, map_zpow₀, map_zpow₀, map_one, map_one]
    have hv1 : O.valuation (algebraMap L A (algebraMap k L (z 1 ^ s - 1))) = 1 := by
      refine valuation_eq_one_of_mem_of_inv_mem₂₁ O ?_ (hk _) ?_
      · exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc0)
      · rw [← map_inv₀, ← map_inv₀]
        exact hk _
    rw [himg, hv1] at hlt
    exact lt_irrefl _ hlt
  exact (hz.zpow_eq_one_iff_dvd s).1 hz1

end G
end PadicSections

end
