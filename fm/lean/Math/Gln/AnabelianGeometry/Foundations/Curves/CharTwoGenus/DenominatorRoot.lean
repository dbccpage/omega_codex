import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.PlaceOverPoint

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def IsIntegralWhereUnit (K : Type) {Y : Type} [Field K] [Field Y] [Algebra K Y] (z u : Y) : Prop :=
  ∀ V : HPlace K Y, z ∈ V.1 → z⁻¹ ∈ V.1 → u ∈ V.1

theorem place_valuation_const_eq_one (V : HPlace K Y) {α : K} (hα : α ≠ 0) :
    V.1.valuation (algebraMap K Y α) = 1 := by
  have h1 : V.1.valuation (algebraMap K Y α) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 α)
  have h2 : V.1.valuation (algebraMap K Y α⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have e : V.1.valuation (algebraMap K Y α) * V.1.valuation (algebraMap K Y α⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hα, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation (algebraMap K Y α) * V.1.valuation (algebraMap K Y α⁻¹) := e.symm
    _ ≤ V.1.valuation (algebraMap K Y α) * 1 := by gcongr
    _ = _ := mul_one _

theorem false_of_isRoot_denom_not_isRoot_num [IsAlgClosed K] (hF : IsFunField K Y) {z : Y} (hz : Transcendental K z)
    {u : Y} (hu : IsIntegralWhereUnit K z u) {p q : K[X]} {α : K} (hα : α ≠ 0) (hq : q.IsRoot α)
    (hp : ¬ p.IsRoot α) (he : u * aeval z q = aeval z p) : False := by
  obtain ⟨V, hV⟩ := exists_place_valuation_sub_algebraMap_lt_one hF hz α
  have hα1 := place_valuation_const_eq_one V hα
  have hzα : V.1.valuation (z - algebraMap K Y α) < V.1.valuation (algebraMap K Y α) := by
    rw [hα1]; exact hV
  have hzv : V.1.valuation z = 1 := by
    have : z = algebraMap K Y α + (z - algebraMap K Y α) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hzα, hα1]
  have hzV : z ∈ V.1 := (V.1.valuation_le_one_iff _).1 hzv.le
  have hzi : z⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hzv, inv_one])
  have huV := hu V hzV hzi
  have hq' : q = (X - C α) * (q /ₘ (X - C α)) := (mul_divByMonic_eq_iff_isRoot.2 hq).symm
  have hp' : p = C (p.eval α) + (X - C α) * (p /ₘ (X - C α)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C α), modByMonic_X_sub_C_eq_C_eval]
  have hxa : aeval z (X - C α) = z - algebraMap K Y α := by simp
  have hq1 : aeval z (q /ₘ (X - C α)) ∈ V.1 := aeval_mem_place_of_mem₂ V _ z hzV
  have hp1 : aeval z (p /ₘ (X - C α)) ∈ V.1 := aeval_mem_place_of_mem₂ V _ z hzV
  have hlhs : V.1.valuation (u * aeval z q) < 1 := by
    rw [hq', map_mul (aeval z), hxa, map_mul, map_mul]
    have a1 : V.1.valuation u ≤ 1 := (V.1.valuation_le_one_iff _).2 huV
    have a2 : V.1.valuation (aeval z (q /ₘ (X - C α))) ≤ 1 := (V.1.valuation_le_one_iff _).2 hq1
    calc V.1.valuation u * (V.1.valuation (z - algebraMap K Y α) *
          V.1.valuation (aeval z (q /ₘ (X - C α))))
        ≤ 1 * (V.1.valuation (z - algebraMap K Y α) * 1) := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact hV
  have hrhs : V.1.valuation (aeval z p) = 1 := by
    have hc : p.eval α ≠ 0 := hp
    have hsmall : V.1.valuation (aeval z ((X - C α) * (p /ₘ (X - C α)))) <
        V.1.valuation (aeval z (C (p.eval α))) := by
      rw [aeval_C, place_valuation_const_eq_one V hc, map_mul (aeval z), hxa, map_mul]
      have a2 : V.1.valuation (aeval z (p /ₘ (X - C α))) ≤ 1 := (V.1.valuation_le_one_iff _).2 hp1
      calc V.1.valuation (z - algebraMap K Y α) * V.1.valuation (aeval z (p /ₘ (X - C α)))
          ≤ V.1.valuation (z - algebraMap K Y α) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hV
    rw [hp', map_add, Valuation.map_add_eq_of_lt_left _ hsmall, aeval_C, place_valuation_const_eq_one V hc]
  rw [he, hrhs] at hlhs
  exact lt_irrefl _ hlhs

end G
end PadicSections
