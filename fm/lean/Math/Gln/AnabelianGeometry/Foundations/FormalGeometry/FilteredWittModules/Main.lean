import Gln.AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.ReductionKernel

noncomputable section

namespace PadicSections
namespace G
namespace GeoAxPf

open TruncatedWittModel HzMdG WordOperators FiltrationBounds ReductionKernel₂

theorem geoax_holds : PadicSections.G.HzMdG.GeoAx := by
  intro W _ p ι _ q _ G hq hart hA
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -, -, -, -, h18, -⟩ := hA
  refine ⟨fun κ => h13 κ (G.N κ), fun d κ x hx => h18 κ d x hx, ?_, ?_, ?_, ?_⟩
  · intro κ x
    obtain ⟨n, hn⟩ := absorb G hA' κ x
    exact ⟨n, fun u hu => hn u hu⟩
  · exact fun κ c x => ps_smul G hA' κ c x
  · exact fun d κ x => ps_T G hA' d κ x
  · exact fun κ u hu => exists_eq_prime_pow_smul_mem_stable G hq hart hA' κ u hu

end GeoAxPf
end G
end PadicSections
