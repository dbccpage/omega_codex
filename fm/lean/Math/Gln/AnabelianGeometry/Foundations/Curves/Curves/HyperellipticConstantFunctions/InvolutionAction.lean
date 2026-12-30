import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Basic

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem symm_apply_eq_of_involutive (s : B.ConstantPreservingAut₃ K F) (hs2 : ∀ z, s.σ (s.σ z) = z) (z : F) :
    s.σ.symm z = s.σ z := by
  rw [RingEquiv.symm_apply_eq, hs2]

theorem push_valuation_lt_one_iff₂ (s : B.ConstantPreservingAut₃ K F) (hs2 : ∀ z, s.σ (s.σ z) = z) (V : B.HPlace K F) (a : F) :
    (B.HPlace.push s V).1.valuation a < 1 ↔ V.1.valuation (s.σ a) < 1 := by
  have := B.HPlace.push_lt_iff s V a 1
  rw [map_one, map_one, map_one, symm_apply_eq_of_involutive s hs2] at this
  exact this

theorem at_push_neg_of_involution {f : K[X]} (C : KCurve K F f) (s : B.ConstantPreservingAut₃ K F) (hs2 : ∀ z, s.σ (s.σ z) = z)
    (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c) (hx : s.σ C.x = C.x)
    (hy : s.σ C.y = -C.y) {V : B.HPlace K F} {a b : K} (h : C.IsFirstChartPoint V a b) :
    C.IsFirstChartPoint (B.HPlace.push s V) a (-b) := by
  refine ⟨(push_valuation_lt_one_iff₂ s hs2 V _).2 ?_, (push_valuation_lt_one_iff₂ s hs2 V _).2 ?_⟩
  · rw [map_sub, hx, hc]; exact h.1
  · have e : s.σ (C.y - algebraMap K F (-b)) = -(C.y - algebraMap K F b) := by
      rw [map_sub, hy, hc, map_neg]; ring
    rw [e, Valuation.map_neg]; exact h.2

theorem secondChart_at_push_neg_of_involution {f : K[X]} (C : KCurve K F f) (g : ℕ) (s : B.ConstantPreservingAut₃ K F)
    (hs2 : ∀ z, s.σ (s.σ z) = z)
    (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c) (hx : s.σ C.x = C.x)
    (hy : s.σ C.y = -C.y) {V : B.HPlace K F} {u w : K} (h : C.IsSecondChartPoint g V u w) :
    C.IsSecondChartPoint g (B.HPlace.push s V) u (-w) := by
  refine ⟨(push_valuation_lt_one_iff₂ s hs2 V _).2 ?_, (push_valuation_lt_one_iff₂ s hs2 V _).2 ?_⟩
  · rw [map_sub, map_inv₀, hx, hc]; exact h.1
  · have e : s.σ (C.y / C.x ^ (g + 1) - algebraMap K F (-w)) =
        -(C.y / C.x ^ (g + 1) - algebraMap K F w) := by
      rw [map_sub, map_div₀, map_pow, hy, hx, hc, map_neg]; ring
    rw [e, Valuation.map_neg]; exact h.2

theorem inL_push_apply (s : B.ConstantPreservingAut₃ K F) {D : B.HDiv K F} {h : F} (hD : B.InL D h) :
    B.InL (B.HDiv.push s D) (s.σ h) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_le_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (B.IsUnif.of_push s V ht)

theorem valuation_lt_one_of_odd_of_fixed_place (s : B.ConstantPreservingAut₃ K F) (hs2 : ∀ z, s.σ (s.σ z) = z)
    (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c) (h2 : (2 : K) ≠ 0)
    {W : B.HPlace K F} (hW : B.HPlace.push s W = W) (hd : W.deg = 1) {z : F} (hz : z ∈ W.1)
    (hσz : s.σ z = -z) : W.1.valuation z < 1 := by
  obtain ⟨c, hc'⟩ := exists_const_congr_of_mem_place W hd hz
  have h1 : W.1.valuation (-z - algebraMap K F c) < 1 := by
    have := (push_valuation_lt_one_iff₂ s hs2 W (-z - algebraMap K F c)).2 (by
      rw [map_sub, map_neg, hσz, neg_neg, hc]; exact hc')
    rwa [hW] at this
  by_cases c0 : c = 0
  · simpa [c0] using hc'
  · exfalso
    have e : algebraMap K F (2 * c) = -((z - algebraMap K F c) + (-z - algebraMap K F c)) := by
      rw [map_mul, map_ofNat]; ring
    have e1 := valuation_const_eq_one₆ W (mul_ne_zero h2 c0)
    rw [e, Valuation.map_neg] at e1
    have e2 := lt_of_le_of_lt (W.1.valuation.map_add _ _) (max_lt hc' h1)
    rw [e1] at e2
    exact lt_irrefl _ e2

end K
end PadicSections

end
