import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.UnitEigenvalue

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem valuation_algebraMap_eq_one_of_comap_eq {P : ValuationSubring F} {Q : ValuationSubring F'}
    (hQ : Q.comap (algebraMap F F') = P) {u : F} (hu : P.valuation u = 1) :
    Q.valuation (algebraMap F F' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : u ∈ P := (P.valuation_le_one_iff _).1 hu.le
  have h2 : u⁻¹ ∈ P := by rw [← P.valuation_le_one_iff, map_inv₀, hu, inv_one]
  rw [← hQ] at h1 h2
  have a1 : Q.valuation (algebraMap F F' u) ≤ 1 := (Q.valuation_le_one_iff _).2 h1
  have a2 : Q.valuation (algebraMap F F' u⁻¹) ≤ 1 := (Q.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hp : 0 < Q.valuation (algebraMap F F' u) :=
    (Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 hu0)
  exact le_antisymm a1 ((inv_le_one₀ hp).1 a2)

theorem valuation_algebraMap_lt_one_iff₂ {P : ValuationSubring F} {Q : ValuationSubring F'}
    (hQ : Q.comap (algebraMap F F') = P) (a : F) :
    Q.valuation (algebraMap F F' a) < 1 ↔ P.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂, ← map_inv₀, map_eq_zero_iff _ (algebraMap F F').injective]
  have : a⁻¹ ∈ P ↔ algebraMap F F' a⁻¹ ∈ Q := by rw [← hQ]; rfl
  rw [this]

theorem valuation_algebraMap_eq_of_valuation_eq {P : ValuationSubring F} {Q : ValuationSubring F'}
    (hQ : Q.comap (algebraMap F F') = P) {a b : F} (hb : b ≠ 0)
    (h : P.valuation a = P.valuation b) :
    Q.valuation (algebraMap F F' a) = Q.valuation (algebraMap F F' b) := by
  have hv : P.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : P.valuation (a / b) = 1 := by rw [map_div₀, h, div_self hv]
  have h2 := valuation_algebraMap_eq_one_of_comap_eq hQ h1
  have hQb : Q.valuation (algebraMap F F' b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hb)
  rw [map_div₀, map_div₀] at h2
  exact (div_eq_one_iff_eq hQb).1 h2

theorem exists_eq_aeval_of_adjoin_eq_top {θ : F'} (hθ : IsIntegral F θ)
    (htop : IntermediateField.adjoin F ({θ} : Set F') = ⊤) :
    ∀ x : F', ∃ q : F[X], x = aeval θ q := by
  intro x
  have hx : x ∈ (IntermediateField.adjoin F ({θ} : Set F')).toSubalgebra := by
    rw [htop]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, hq⟩ := hx
  exact ⟨q, hq.symm⟩

theorem adjoin_eq_top_of_generator_mem {y θ : F'} (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤)
    (hy : y ∈ IntermediateField.adjoin F ({θ} : Set F')) :
    IntermediateField.adjoin F ({θ} : Set F') = ⊤ := by
  rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
  exact hy

theorem valuation_zpow_le_one_of_lt_one {P : ValuationSubring F} {t : F} (ht : P.valuation t < 1) {n : ℤ} (hn : 0 ≤ n) : P.valuation t ^ n ≤ 1 := by
  rw [← Int.toNat_of_nonneg hn, zpow_natCast]
  exact pow_le_one₀ zero_le ht.le

theorem exists_mul_pow_mem_of_uniformizer {P : ValuationSubring F} {t δ : F} (ht : P.valuation t < 1) (ht0 : t ≠ 0)
    (hdisc : ∀ a : F, a ≠ 0 → ∃ n : ℤ, P.valuation a = P.valuation t ^ n)
    (hδ : P.valuation δ = P.valuation t) : ∀ a : F, ∃ N : ℕ, a * δ ^ N ∈ P := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨n, hn⟩ := hdisc a ha
  have hv : P.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  refine ⟨n.natAbs, ?_⟩
  rw [← P.valuation_le_one_iff, map_mul, map_pow, hn, hδ, ← zpow_natCast, ← zpow_add₀ hv]
  exact valuation_zpow_le_one_of_lt_one ht (by omega)

end G
end PadicSections
