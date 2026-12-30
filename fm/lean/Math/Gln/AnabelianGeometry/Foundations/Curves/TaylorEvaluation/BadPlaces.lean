import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.BadPlacesStatement
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.ValuesAtPlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem linearCombinationValueOrder_holds : LinearCombinationValueOrder := by
  intro k F K₁ _ _ _ _ _ hk hF hK m ph c hind hc P
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    obtain ⟨r, -⟩ := Function.ne_iff.1 hc
    exact ⟨r, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hmax⟩ := Finset.univ.exists_max_image (fun r => P.1.valuation (c r)) hne
  have hc0 : c r₀ ≠ 0 := by
    intro h0
    apply hc
    funext r
    have h1 := hmax r (Finset.mem_univ r)
    simp only [h0, map_zero] at h1
    exact (Valuation.zero_iff _).1 (le_antisymm h1 zero_le)
  have hv0 : P.1.valuation (c r₀) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hc0
  set d : Fin m → K₁ := fun r => c r / c r₀ with hddef
  have hd : ∀ r, P.1.valuation (d r) ≤ 1 := by
    intro r
    simp only [hddef, map_div₀]
    exact div_le_one_of_le₀ (hmax r (Finset.mem_univ r)) zero_le
  choose e he using fun r => exists_vValAt_of_valuation_le_one hK P (hd r)
  have he0 : e r₀ = 1 := by
    have h1 : VValAt P (d r₀) 1 := by
      unfold VValAt
      simp [hddef, div_self hc0]
    exact vValAt_unique (he r₀) h1
  set g : F := ∑ r, algebraMap k F (e r) * ph r with hgdef
  have hg : g ≠ 0 := by
    intro h0
    have h1 := (Fintype.linearIndependent_iff.1 hind) e (by
      simpa [Algebra.smul_def] using h0)
    have := h1 r₀
    rw [he0] at this
    exact one_ne_zero this
  obtain ⟨-, hU, hDiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨D, hD⟩ := hDiv g hg
  refine ⟨r₀, hc0, D.support, ?_⟩
  intro w hw b hb
  have hgw : w.1.valuation g = 1 := by
    obtain ⟨t, ht⟩ := hU w
    rw [hD w t ht, Finsupp.notMem_support_iff.1 hw, zpow_zero]
  have hsum0 : ∑ r, e r * b r ≠ 0 := by
    intro h0
    have hlt : w.1.valuation (g - algebraMap k F (∑ r, e r * b r)) < 1 := by
      have e1 : g - algebraMap k F (∑ r, e r * b r) =
          ∑ r, algebraMap k F (e r) * (ph r - algebraMap k F (b r)) := by
        simp only [hgdef, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [e1]
      refine Valuation.map_sum_lt _ one_ne_zero (fun r _ => ?_)
      rw [map_mul]
      rw [mul_comm]
      exact mul_lt_one_of_lt_of_le (hb r) ((w.1.valuation_le_one_iff _).2 (w.2.1 _))
    rw [h0, map_zero, sub_zero, hgw] at hlt
    exact lt_irrefl _ hlt
  have hsplit : ∑ r, c r * algebraMap k K₁ (b r) =
      c r₀ * (algebraMap k K₁ (∑ r, e r * b r) +
        ∑ r, (d r - algebraMap k K₁ (e r)) * algebraMap k K₁ (b r)) := by
    have hc' : ∀ r, c r = c r₀ * d r := fun r => by
      simp only [hddef]; field_simp
    simp only [map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hc' r]; ring
  have hrest : P.1.valuation (∑ r, (d r - algebraMap k K₁ (e r)) * algebraMap k K₁ (b r)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero (fun r _ => ?_)
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (he r) ((P.1.valuation_le_one_iff _).2 (P.2.1 _))
  have hconst : P.1.valuation (algebraMap k K₁ (∑ r, e r * b r)) = 1 :=
    hPlace_valuation_algebraMap_eq_one P hsum0
  rw [hsplit, map_mul, Valuation.map_add_eq_of_lt_left _ (by rw [hconst]; exact hrest), hconst,
    mul_one]

end G
end PadicSections
