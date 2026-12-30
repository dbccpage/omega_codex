import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.EqualRank
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem rankin_selberg_poles_holds : DoubleCosetMass.M0 → G0 → G1 → CuspFormsFiniteSupport → R0 → R1 → R2 → EulerProductLogDerivative₂ → DoubleCosetMass.EventuallyPeriodicSeriesProperty → HoweVectorEigenformProperty → CuspFormOrthogonalUnlessDual → Howe → CuspFormTwistsAndAdjoints → R3 := by
  intro hM g0 g1 fs r0 r1 r2 eu pl ih ot ho tw ka K Om _ _ _ _ gen K0 om ψ k fr sq S A hsq hS hA k' A' hA'
  by_cases hk : k = k'
  · subst hk
    obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by have := hA.1; omega⟩
    exact exists_isRankinSelbergRootsPoles_of_rank_eq hM g0 g1 fs r0 r1 eu pl ih ot ho tw fr hsq hS hA hA'
  · exact exists_isRankinSelbergRootsPoles_of_rank_ne eu pl r0 r2 fr hk hsq hS hA hA'
end PadicSections.G.FunctionFieldLanglands.B2
