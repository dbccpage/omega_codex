import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.IteratedDivision
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.DivisibilityStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SeriesOfParameter
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem vanishingOrderDivisibility_of_local (hLoc : LocalSeriesLemmaMu) : VanishingOrderDivisibility := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U j q cs xs Z kk hxs hZ
  obtain ⟨s, hs1, h1, hmul, hsm, hs1', hbd, -, -, hun, hord⟩ := hLoc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j
  obtain ⟨hul, hcs, -⟩ := Y.tt.1.ul.1
  have := hul
  have := hcs
  obtain ⟨hmem, hser⟩ := series_sum_smul_red_eq U j hs1 (fun h hh h' hh' => (hmul h hh h' hh').2.1) hsm cs xs hxs
  obtain ⟨hta, hsta⟩ := parameter_mem_and_discPowerSeries_eq_X U j
  have hH : IsLocalSeriesExpansion (DiscRegularSpan X B U.L j) s (algebraMap _ _ (M.red (X.w j).1 (X.ta j))) (U.Q j) :=
    ⟨h1, hs1', Submodule.subset_span ⟨X.ta j, hta, rfl⟩, by rw [hs1 _ hta, hsta], hmul, hsm, hbd, hun, hord⟩
  obtain ⟨ψ, hψ, he⟩ := exists_bounded_eq_prod_linear_mul hH hmem Z kk hZ
  exact ⟨ψ, hψ, by rw [← hser, he]⟩
end PadicSections.G.LocalCurveModels
