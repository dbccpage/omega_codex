import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.SimpleExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.NewtonApproximateRoots
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PrincipalUnitRoots
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ValueGroupApproximation

namespace PadicSections
namespace G
open B

variable {k F F₁ : Type} [Field k] [Field F] [Algebra k F] [Field F₁] [Algebra k F₁]
  [Algebra F F₁] [IsScalarTower k F F₁]

theorem ne_zero_of_isUnif₃ {V : HPlace k F} {t : F} (ht : IsUnif V t) : t ≠ 0 := by
  rintro rfl
  apply V.2.2
  rw [eq_top_iff]
  intro a _
  by_contra ha
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.1.zero_mem
  have h1 : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ (by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact ha0), ← not_le,
      ValuationSubring.valuation_le_one_iff]
    exact ha
  have h2 := ht.2 _ h1
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at h2
  exact inv_ne_zero ha0 h2

theorem exists_valuation_eq_zpow_of_dvd_order [IsAlgClosed k] {l : ℕ} (hl : l ≠ 0) (hlk : (l : k) ≠ 0) (h : F) (y : F₁)
    (hy : y ^ l = algebraMap F F₁ h) (hgen : IntermediateField.adjoin F {y} = ⊤)
    (V : HPlace k F) (hd : V.deg = 1) (t : F) (htu : IsUnif V t)
    (hval : ∀ c : F, c ≠ 0 → ∃ n : ℤ, V.1.valuation c = V.1.valuation t ^ n) (m : ℤ)
    (hhm : V.1.valuation h = V.1.valuation t ^ ((l : ℤ) * m)) (W : ValuationSubring F₁)
    (hW : ∀ a : F, algebraMap F F₁ a ∈ W ↔ a ∈ V.1) (a : F₁) (ha : a ≠ 0) :
    ∃ n : ℤ, W.valuation a = W.valuation (algebraMap F F₁ t) ^ n := by
  have ht0 : t ≠ 0 := ne_zero_of_isUnif₃ htu
  have hvt : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hWk : ∀ c : k, algebraMap k F₁ c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F F₁]
    exact (hW _).2 (V.2.1 c)
  have hyi : IsIntegral F y :=
    ⟨Polynomial.X ^ l - Polynomial.C h, Polynomial.monic_X_pow_sub_C h hl, by simp [hy]⟩
  have : Algebra.IsAlgebraic F F₁ := isAlgebraic_of_adjoin_simple_eq_top y hyi hgen
  set u := h * t ^ (-((l : ℤ) * m)) with hu_def
  have hvu : V.1.valuation u = 1 := by
    rw [hu_def, map_mul, map_zpow₀, hhm, ← zpow_add₀ hvt, add_neg_cancel, zpow_zero]
  have huV : u ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hvu.le
  set ρ := y * (algebraMap F F₁ t) ^ (-m) with hρ_def
  have hρl : ρ ^ l = algebraMap F F₁ u := by
    rw [hρ_def, mul_pow, hy, hu_def, map_mul, map_zpow₀, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring
  obtain ⟨c₀, hc₀⟩ := degreeOnePlace_res V hd u huV
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hvu] at hc₀
    exact lt_irrefl _ hc₀
  have hρc : W.valuation (ρ ^ l - algebraMap k F₁ c₀) < 1 := by
    rw [hρl, IsScalarTower.algebraMap_apply k F F₁, ← map_sub]
    exact (valuation_lt_one_iff_algebraMap hW _).1 hc₀
  obtain ⟨d, hdl, hρd⟩ := degreeOnePlace_root W hl c₀ ρ hρc
  have hd0 : d ≠ 0 := by
    rintro rfl; exact hc₀0 (by rw [← hdl, zero_pow hl])
  set w := ρ * (algebraMap k F₁ d)⁻¹ with hw_def
  set u' := u * (algebraMap k F c₀)⁻¹ with hu'_def
  have hwu : w ^ l = algebraMap F F₁ u' := by
    rw [hw_def, mul_pow, hρl, inv_pow, ← map_pow, hdl, hu'_def,
      IsScalarTower.algebraMap_apply k F F₁ c₀, ← map_inv₀ (algebraMap F F₁),
      ← map_mul (algebraMap F F₁)]
  have hvc₀ : V.1.valuation (algebraMap k F c₀) = 1 := degreeOnePlace_const V.1 V.2.1 hc₀0
  have hu1 : V.1.valuation (u' - 1) < 1 := by
    have : u' - 1 = (u - algebraMap k F c₀) * (algebraMap k F c₀)⁻¹ := by
      rw [hu'_def, sub_mul, mul_inv_cancel₀ ((map_ne_zero _).2 hc₀0)]
    rw [this, map_mul, map_inv₀, hvc₀, inv_one, mul_one]
    exact hc₀
  have hvd : W.valuation (algebraMap k F₁ d) = 1 := degreeOnePlace_const W hWk hd0
  have hw1 : W.valuation (w - 1) < 1 := by
    have : w - 1 = (ρ - algebraMap k F₁ d) * (algebraMap k F₁ d)⁻¹ := by
      rw [hw_def, sub_mul, mul_inv_cancel₀ ((map_ne_zero _).2 hd0)]
    rw [this, map_mul, map_inv₀, hvd, inv_one, mul_one]
    exact hρd
  have hwW : w ∈ W := (ValuationSubring.valuation_le_one_iff _ _).1 (valuation_eq_one_of_sub_one_lt₂ W hw1).le
  have hgen' : Algebra.adjoin F ({w} : Set F₁) = ⊤ := by
    have hyw : y = algebraMap F F₁ (t ^ m * algebraMap k F d) * w := by
      have ht' : (algebraMap F F₁ t) ^ m ≠ 0 := zpow_ne_zero _ ((map_ne_zero _).2 ht0)
      have hd' : algebraMap k F₁ d ≠ 0 := (map_ne_zero _).2 hd0
      rw [hw_def, hρ_def, map_mul, map_zpow₀, ← IsScalarTower.algebraMap_apply k F F₁, zpow_neg]
      field_simp
    have hyA : y ∈ Algebra.adjoin F ({w} : Set F₁) := by
      rw [hyw]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (Set.mem_singleton w))
    have htop : Algebra.adjoin F ({y} : Set F₁) = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, hgen]
      rfl
    rw [eq_top_iff, ← htop]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hyA)
  have hlF : V.1.valuation (l : F) = 1 := by
    rw [← map_natCast (algebraMap k F)]; exact degreeOnePlace_const V.1 V.2.1 hlk
  have hlW : W.valuation (l : F₁) = 1 := by
    rw [← map_natCast (algebraMap k F₁)]; exact degreeOnePlace_const W hWk hlk
  have happ : ∀ N : ℕ, ∃ z : F, algebraMap F F₁ z ∈ W ∧
      W.valuation (w - algebraMap F F₁ z) ≤ W.valuation (algebraMap F F₁ t) ^ N := by
    intro N
    obtain ⟨z, hz1, hzN⟩ := newton_exists_approx_root V.1 t htu.2 htu.1 l hlF u' hu1 N
    refine ⟨z, ?_, ?_⟩
    · have hvz := valuation_eq_one_of_sub_one_lt₂ V.1 hz1
      exact (hW z).2 ((ValuationSubring.valuation_le_one_iff _ _).1 hvz.le)
    · refine le_trans (valuation_root_sub_le_of_pow_sub_le hW ht0 l hlW u' w hwu hw1 z hz1 (N + 1) hzN) ?_
      have htW : W.valuation (algebraMap F F₁ t) < 1 := (valuation_lt_one_iff_algebraMap hW t).1 htu.1
      exact pow_le_pow_right_of_le_one' htW.le (Nat.le_succ N)
  exact exists_valuation_eq_zpow_of_approx hW ht0 htu.1 hval w hwW hgen' happ a ha

end G
end PadicSections
