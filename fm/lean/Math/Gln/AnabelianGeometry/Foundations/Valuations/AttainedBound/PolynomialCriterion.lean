import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FormsLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.FundamentalInequalityLemmas

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdNineAFormsPoly_of (hE : ExistsRingOverGaussValuation) : PolynomialMemGaussRingIff := by
  intro k₁ L _ _ _ p O z hS P
  constructor
  · intro hP n
    obtain ⟨W, hW⟩ := hE k₁ L p O z hS
    by_cases hP0 : P = 0
    · simp [hP0]
    obtain ⟨c, hc, hc1, hc2⟩ := exists_content_normalize_coeff_valuation_one O P hP0
    have hu := hW.2 _ hc1 hc2
    have e : aeval z P = algebraMap k₁ L c * aeval z (C c⁻¹ * P) := by
      rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    have h1 := hP W hW
    rw [e, mul_mem_iff_mem_of_valuation_eq_one W _ _ hu, ← ValuationSubring.mem_comap, hW.1] at h1
    have h2 := O.mul_mem _ _ h1 (hc1 n)
    rwa [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul] at h2
  · intro hP W hW
    exact grdDataExFund_polyMem O z W hW P hP

end G
end PadicSections
