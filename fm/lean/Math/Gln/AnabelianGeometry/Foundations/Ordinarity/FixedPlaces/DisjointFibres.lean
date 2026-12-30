import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.FibreDivisor

universe u

namespace PadicSections
namespace O

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem const_eq_of_valuation_sub_lt_one₁₀ (V : HPlace k F) (w : F) {y y' : k}
    (h : V.1.valuation (w - algebraMap k F y) < 1) (h' : V.1.valuation (w - algebraMap k F y') < 1) :
    y = y' := by
  by_contra hne
  have e : algebraMap k F (y - y') = (w - algebraMap k F y') - (w - algebraMap k F y) := by
    rw [map_sub]; ring
  have h1 := valuation_const_eq_one₇ V (sub_ne_zero.2 hne)
  rw [e] at h1
  have h2 := Valuation.map_sub V.1.valuation (w - algebraMap k F y') (w - algebraMap k F y)
  rw [h1] at h2
  exact absurd (lt_of_le_of_lt h2 (max_lt h' h)) (lt_irrefl _)

section
variable (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
  (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  {P0 : HPlace k F} {n : ℤ} (hn : 1 ≤ n) {w : F} (hw1 : InL (Finsupp.single P0 n) w)
  (hw0 : ¬ InL (Finsupp.single P0 (n - 1)) w)
include hu hdiv hn hw1 hw0

theorem singlePole_sub_algebraMap_ne_zero (y : k) : w - algebraMap k F y ≠ 0 := by
  intro h
  have hv := (one_lt_valuation_pole_and_le_one_elsewhere hu hdiv hn hw1 hw0).2.1
  rw [sub_eq_zero.1 h] at hv
  exact absurd ((P0.1.valuation_le_one_iff _).2 (P0.2.1 y)) (not_le.2 hv)

theorem chosenDivisorOf_sub_const_pole_and_nonneg (y : k) :
    (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F) P0 = -n ∧
      ∀ V : HPlace k F, V ≠ P0 → 0 ≤ (ChosenDivisorOf (w - algebraMap k F y) : HDiv k F) V := by
  obtain ⟨hw, hP, hle⟩ := one_lt_valuation_pole_and_le_one_elsewhere hu hdiv hn hw1 hw0
  have hD := isDivOf_chosenDivisorOf hdiv (singlePole_sub_algebraMap_ne_zero hu hdiv hn hw1 hw0 y)
  have hc : ∀ V : HPlace k F, V.1.valuation (algebraMap k F y) ≤ 1 :=
    fun V => (V.1.valuation_le_one_iff _).2 (V.2.1 y)
  refine ⟨?_, fun V hV => ?_⟩
  · obtain ⟨t, ht⟩ := hu P0
    have hDw := isDivOf_chosenDivisorOf hdiv hw
    have e : P0.1.valuation (w - algebraMap k F y) = P0.1.valuation w :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (hc P0) hP)
    rw [hD P0 t ht, hDw P0 t ht] at e
    rw [(valuation_uniformizer_zpow_strictAnti P0 ht).injective e]
    exact chosenDivisorOf_apply_pole hdiv hw1 hw0
  · obtain ⟨t, ht⟩ := hu V
    have := Valuation.map_sub_le _ (hle V hV) (hc V)
    rw [← zpow_zero (V.1.valuation t), valuation_le_uniformizer_zpow_iff₃ V ht hD] at this
    exact this

end

end O
end PadicSections
