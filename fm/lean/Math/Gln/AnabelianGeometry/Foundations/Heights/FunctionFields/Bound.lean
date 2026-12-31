import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.BoundStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
namespace Sa

open B Classical

private theorem valuation_eq_uniformizer_zpow_placeOrder {k F : Type} [Field k] [Field F] [Algebra k F]
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (V : HPlace k F) {t : F} (ht : IsUnif V t)
    {f : F} (hf : f ≠ 0) : V.1.valuation f = V.1.valuation t ^ placeOrder₅ k V f := by
  have h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D := ⟨hf, hD f hf⟩
  unfold placeOrder₅
  rw [dif_pos h]
  exact h.2.choose_spec V t ht

theorem ht2Of_holds : PadicSections.G.Sa.PlaceOrderPropertiesOfDegreeZero := by
  intro _ p k F _ _ _ _ _ _ hac hfun
  have := hac
  obtain ⟨-, hU, hD, -⟩ := PadicSections.V.CBaseT_base k F hfun
  intro V
  obtain ⟨t, ht⟩ := hU V
  set v := V.1.valuation with hv
  have g0 : 0 < v t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have g1 : v t < 1 := ht.1
  have key : ∀ f : F, f ≠ 0 → v f = v t ^ placeOrder₅ k V f := fun f hf => valuation_eq_uniformizer_zpow_placeOrder hD V ht hf
  have inj : ∀ m n : ℤ, v t ^ m = v t ^ n → m = n := fun m n h =>
    (zpow_right_strictAnti₀ g0 g1).injective h
  have le : ∀ m n : ℤ, v t ^ m ≤ v t ^ n ↔ n ≤ m := fun m n =>
    zpow_le_zpow_iff_right_of_lt_one₀ g0 g1
  have lt : ∀ m n : ℤ, v t ^ m < v t ^ n ↔ n < m := fun m n =>
    zpow_lt_zpow_iff_right_of_lt_one₀ g0 g1
  have t0 : t ≠ 0 := fun h => (Voc_unif_ne_zero V ht) (by rw [h, map_zero])
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · have := key t t0
    exact (inj _ _ (by rw [← this, zpow_one])).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      simp [placeOrder₅]
    · have hc' : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
      have h1 : v (algebraMap k F c) = 1 := by
        have a : v (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
        have b : v (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
        rw [map_inv₀, map_inv₀] at b
        exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc'))).1 b)
      have := key _ hc'
      rw [h1] at this
      exact inj _ _ (by rw [← this, zpow_zero])
  · intro x y hx hy
    have kx := key x hx
    have ky := key y hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := key (x * y) (mul_ne_zero hx hy)
      rw [map_mul, kx, ky, ← zpow_add₀ (ne_of_gt g0)] at this
      exact (inj _ _ this).symm
    · have := key x⁻¹ (inv_ne_zero hx)
      rw [map_inv₀, kx, ← zpow_neg] at this
      exact (inj _ _ this).symm
    · rw [kx, ky, le]
    · have := le (placeOrder₅ k V x) 0
      rw [zpow_zero, ← kx] at this
      rw [← this]
      exact V.1.valuation_le_one_iff x
    · intro hxy
      have kxy := key (x + y) hxy
      have h := V.1.valuation.map_add x y
      rw [kxy, kx, ky] at h
      rcases le_total (placeOrder₅ k V x) (placeOrder₅ k V y) with hh | hh
      · rw [min_eq_left hh]
        rw [max_eq_left ((le _ _).2 hh)] at h
        exact (le _ _).1 h
      · rw [min_eq_right hh]
        rw [max_eq_right ((le _ _).2 hh)] at h
        exact (le _ _).1 h
    · intro hlt
      have hv' : v y < v x := by rw [kx, ky]; exact (lt _ _).2 hlt
      have e := Valuation.map_add_eq_of_lt_left V.1.valuation hv'
      have hxy : x + y ≠ 0 := by
        intro h0; rw [h0, map_zero] at e; exact hx ((Valuation.zero_iff _).1 e.symm)
      have kxy := key (x + y) hxy
      rw [kxy, kx] at e
      exact inj _ _ e

end Sa
end G
end PadicSections
