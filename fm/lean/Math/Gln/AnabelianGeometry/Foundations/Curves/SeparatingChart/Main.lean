import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.Statements
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.Separation
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.PoleBound
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.InverseCoordinate
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_integralOverChart_separating_values {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) {w x : M.SpecialFibrePlace} {u : F} (hu : M.ch w = u) (h : ¬ M.SameChartValues w x) :
    ∃ a ∈ IntegralOverChart b u, ∀ c, ¬ (ArtinSchreierPicard.Val w.2 (M.red w.1 a) c ∧ ArtinSchreierPicard.Val x.2 (M.red x.1 a) c) := by
  by_contra hne
  apply h
  intro a ha
  by_contra hc
  exact hne ⟨a, hu ▸ ha, fun c hc' => hc ⟨c, hc'⟩⟩

theorem existsSeparatingChart_holds (h0 : M0) (h1 : M1) (h3 : M3) : ExistsSeparatingChart := by
  intro l _ Ω κ F _ _ _ _ b M S w
  by_cases hw : M.red w.1 M.t ∈ w.2.1
  · have hch : M.ch w = M.t := by simp [GaussModel.ch, hw]
    obtain ⟨u', h, e1, e2, e3, e4, c, hc1, hc2⟩ := ComponentReductionValues.exists_chart_separating_reduced_places h0 h1 h3 M S w hw
    refine ⟨u', h, by rw [hch]; exact e1, by rw [hch]; exact e2, e3, by rw [hch]; exact e4, c, hc1, ?_⟩
    intro x hx hxw hxc hsm
    exact hc2 x hx hxw (hch ▸ hxc) (exists_integralOverChart_separating_values M hch hsm)
  · have hch : M.ch w = M.t⁻¹ := by simp [GaussModel.ch, hw]
    have hwN : (InverseGaussModel M).red w.1 (InverseGaussModel M).t ∈ w.2.1 := by
      show M.red w.1 M.t⁻¹ ∈ w.2.1
      rw [(t_inv_mem_and_red_inv M w.1).2]
      have hgt : 1 < w.2.1.valuation (M.red w.1 M.t) := by
        rw [← not_le]; exact fun h' => hw ((w.2.1.valuation_le_one_iff _).1 h')
      apply (w.2.1.valuation_le_one_iff _).1
      rw [map_inv₀]
      exact le_of_lt (inv_lt_one_of_one_lt₀ hgt)
    obtain ⟨u', h, e1, e2, e3, e4, c, hc1, hc2⟩ := ComponentReductionValues.exists_chart_separating_reduced_places h0 h1 h3 (InverseGaussModel M) S w hwN
    refine ⟨u', h, by rw [hch]; exact e1, by rw [hch]; exact e2, e3, by rw [hch]; exact e4, c, hc1, ?_⟩
    intro x hx hxw hxc hsm
    exact hc2 x hx hxw (by rw [hch] at hxc; exact hxc) (exists_integralOverChart_separating_values M hch hsm)

end PadicSections.G.LocalCurveModels
