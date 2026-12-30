import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.EquivalenceStatement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.UniqueGaussRing
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.IntegralFunctions
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ValueAtPoint
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.FinitePoints

noncomputable section

namespace PadicSections
namespace G

open B

private theorem valuation_algebraMap_lt_one_iff_of_comap_eq₅ {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (u : ValuationSubring F) (hO : u.comap (algebraMap k₁ F) = O) (c : k₁) :
    u.valuation (algebraMap k₁ F c) < 1 ↔ O.valuation c < 1 := by
  rw [← valuation_comap_lt_one_iff₂, hO]

private theorem hasValueAtPoint_of_common_value {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (u u'' : ValuationSubring F) (hO : u.comap (algebraMap k₁ F) = O)
    (hO'' : u''.comap (algebraMap k₁ F) = O) (b : F) (c c' : k₁) (h1 : hasValueAtPoint u b c)
    (h2 : hasValueAtPoint u b c') (h3 : hasValueAtPoint u'' b c') : hasValueAtPoint u'' b c := by
  unfold hasValueAtPoint at *
  have e1 : u.valuation (algebraMap k₁ F (c' - c)) < 1 := by
    have : algebraMap k₁ F (c' - c) = (b - algebraMap k₁ F c) + -(b - algebraMap k₁ F c') := by
      rw [map_sub]; ring
    rw [this]
    exact Valuation.map_add_lt _ h1 (by rw [Valuation.map_neg]; exact h2)
  have e2 : u''.valuation (algebraMap k₁ F (c' - c)) < 1 :=
    (valuation_algebraMap_lt_one_iff_of_comap_eq₅ O u'' hO'' _).2 ((valuation_algebraMap_lt_one_iff_of_comap_eq₅ O u hO _).1 e1)
  have : b - algebraMap k₁ F c = (b - algebraMap k₁ F c') + algebraMap k₁ F (c' - c) := by
    rw [map_sub]; ring
  rw [this]
  exact Valuation.map_add_lt _ h3 e2

private theorem gauss_valuation_parameter_sub_const_eq_one {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (z : F) (W : ValuationSubring F) (hW : GrdGauss O z W) (c : k₁)
    (hc : c ∈ O) : W.valuation (z - algebraMap k₁ F c) = 1 := by
  have hco : ∀ i, (Polynomial.X - Polynomial.C c).coeff i ∈ O := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_
    · split_ifs
      · exact O.one_mem
      · exact O.zero_mem
    · split_ifs
      · exact hc
      · exact O.zero_mem
  have h := hW.2 (Polynomial.X - Polynomial.C c) hco ⟨1, by simp⟩
  simpa using h

theorem pointClassEquivalenceOnPoints_holds : PointClassEquivalenceOnPoints := by
  intro k₁ F _ _ _ p O z hS
  have hzW : ∀ W, GrdGauss O z W → W.valuation z = 1 := fun W hW => by
    simpa using gauss_valuation_parameter_sub_const_eq_one O z W hW 0 O.zero_mem
  have hzB : z ∈ gaussIntegralClosure O z := by
    refine ⟨?_, fun W hW => (W.valuation_le_one_iff z).1 (hzW W hW).le⟩
    show IsIntegral (Algebra.adjoin k₁ {z}) z
    exact isIntegral_algebraMap (x := (⟨z, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k₁ {z}))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hz : z ∈ u
    · refine Or.inl ⟨hz, hz, fun b hb => ?_⟩
      obtain ⟨c, hc, h⟩ := exists_value_at_point O z hS u hu b
        (mem_point_of_finite O z hS u hu.1 hz b hb)
      exact ⟨c, hc, h, h⟩
    · refine Or.inr ⟨hz, hz, fun b hb => ?_⟩
      obtain ⟨c, hc, h⟩ := exists_value_at_point O z hS u hu b
        (mem_point_of_infinite O z hS u hu.1 hz b hb)
      exact ⟨c, hc, h, h⟩
  · intro u u' h
    rcases h with ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact Or.inl ⟨h2, h1, fun b hb => by
        obtain ⟨c, hc, a1, a2⟩ := h b hb; exact ⟨c, hc, a2, a1⟩⟩
    · exact Or.inr ⟨h2, h1, fun b hb => by
        obtain ⟨c, hc, a1, a2⟩ := h b hb; exact ⟨c, hc, a2, a1⟩⟩
  · intro u hu u' hu' u'' hu'' h1 h2
    rcases h1 with ⟨a1, a2, h⟩ | ⟨a1, a2, h⟩ <;> rcases h2 with ⟨b1, b2, h'⟩ | ⟨b1, b2, h'⟩
    · refine Or.inl ⟨a1, b2, fun b hb => ?_⟩
      obtain ⟨c, hc, x1, x2⟩ := h b hb
      obtain ⟨c', -, y1, y2⟩ := h' b hb
      exact ⟨c, hc, x1, hasValueAtPoint_of_common_value O u' u'' hu'.1 hu''.1 b c c' x2 y1 y2⟩
    · exact absurd a2 b1
    · exact absurd b1 a2
    · refine Or.inr ⟨a1, b2, fun b hb => ?_⟩
      obtain ⟨c, hc, x1, x2⟩ := h b hb
      obtain ⟨c', -, y1, y2⟩ := h' b hb
      exact ⟨c, hc, x1, hasValueAtPoint_of_common_value O u' u'' hu'.1 hu''.1 b c c' x2 y1 y2⟩
  · intro u W W' hW hW' h h'
    exact gaussRing_unique_above_point O z hS u W W' hW hW' h h'
  · intro u hu
    by_cases hz : z ∈ u
    · obtain ⟨c₀, hc₀, h₀⟩ := exists_value_at_point O z hS u hu z hz
      apply (finite_points_valuation_lt_one O z hS (z - algebraMap k₁ F c₀)
        (fun W hW => gauss_valuation_parameter_sub_const_eq_one O z W hW c₀ hc₀)).subset
      rintro u' ⟨hu', hs⟩
      refine ⟨hu', ?_⟩
      rcases hs with ⟨-, -, h⟩ | ⟨h1, -, -⟩
      · obtain ⟨c, -, x1, x2⟩ := h z hzB
        exact hasValueAtPoint_of_common_value O u u' hu.1 hu'.1 z c₀ c h₀ x1 x2
      · exact absurd hz h1
    · have hz0 : z ≠ 0 := by rintro rfl; exact hz u.zero_mem
      apply (finite_points_valuation_lt_one O z hS z⁻¹
        (fun W hW => by rw [map_inv₀, hzW W hW, inv_one])).subset
      rintro u' ⟨hu', hs⟩
      refine ⟨hu', ?_⟩
      rcases hs with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
      · exact absurd h1 hz
      · rw [valuation_lt_one_iff_mem_and_not_inv_mem]
        refine ⟨(u'.mem_or_inv_mem z).resolve_left h2, fun h => h2 ?_⟩
        simpa using h.2

end G
end PadicSections
