import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem valuation_eq_one_of_mem_of_inv_mem₂₅ {F : Type u} [Field F] (B : ValuationSubring F) {x : F} (hx0 : x ≠ 0)
    (hx : x ∈ B) (hxi : x⁻¹ ∈ B) : B.valuation x = 1 := by
  have hu : IsUnit (⟨x, hx⟩ : B) :=
    ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩,
      rfl⟩
  exact (B.valuation_eq_one_iff _).1 hu

theorem valuation_const_eq_one_at_place₂ {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F]
    (V : HPlace E F) {c : E} (hc : c ≠ 0) : V.1.valuation (algebraMap E F c) = 1 := by
  refine valuation_eq_one_of_mem_of_inv_mem₂₅ V.1 ((map_ne_zero (algebraMap E F)).2 hc) (V.2.1 c) ?_
  rw [← map_inv₀]
  exact V.2.1 c⁻¹

theorem isDivOf_div_const {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F]
    {f : F} {D : HDiv E F} (hf : IsDivOf E F f D) {c : E} (hc : c ≠ 0) :
    IsDivOf E F (f / algebraMap E F c) D := by
  intro V t ht
  rw [map_div₀, valuation_const_eq_one_at_place₂ V hc, div_one]
  exact hf V t ht

theorem reductionKeepsPrincipal_of_unit_reduction : Api_RedUnit2.{u} → ReductionKeepsPrincipal₂.{u} := by
  intro hU E _ O F _ _ Fb _ _ hP G hN h hA D hD
  obtain ⟨f, hf0, hfD⟩ := hD
  obtain ⟨c, hc⟩ := G.val_surj f
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hf0 hc
  have hcv : G.A.valuation (algebraMap E F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  obtain ⟨u, hu_def⟩ : ∃ u : F, u = f / algebraMap E F c := ⟨_, rfl⟩
  have hu1 : G.A.valuation u = 1 := by
    rw [hu_def, map_div₀, hc, div_self hcv]
  have huA : u ∈ G.A := (G.A.valuation_le_one_iff u).1 hu1.le
  have huD : IsDivOf E F u D := hu_def ▸ isDivOf_div_const hfD hc0
  have hred := hU E O F Fb hP G hN h u D huA hu1 huD (fun V _ => hA V)
  refine ⟨G.red u, ?_, hred⟩
  rw [Defs_red_mem G huA]
  intro h0
  have hlt : G.A.valuation u < 1 := (G.res_eq_zero ⟨u, huA⟩).1 h0
  rw [hu1] at hlt
  exact lt_irrefl _ hlt

end V
end PadicSections
