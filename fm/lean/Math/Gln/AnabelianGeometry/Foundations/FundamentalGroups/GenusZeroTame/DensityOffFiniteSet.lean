import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

private theorem nrDenOff_act_ne_top {K : Type} [Field K] (g : HE.GK K)
    (u : ValuationSubring (HE.Cl K)) (hu : u ≠ ⊤) : HE.act g u ≠ ⊤ := by
  intro h
  apply hu
  rw [eq_top_iff]
  intro a _
  have ha : g a ∈ HE.act g u := by rw [h]; exact ValuationSubring.mem_top _
  simpa [HE.act, ValuationSubring.mem_comap] using ha

theorem nrDenOff : DenOff := by
  intro p hp ka K _ _ _ _ _ hK S hS
  refine ⟨fun h => h.1 rfl, fun g u hu => ⟨nrDenOff_act_ne_top g u hu.1, ?_⟩, ?_⟩
  · rw [below_act_eq_below]; exact hu.2
  · intro N hN hNn g S' hS'
    obtain ⟨u, hu, hbu, ph, d, hdeg, hfr, hN'⟩ := exists_frobenius_mem_coset p hp hK N hN hNn g (S ∪ S')
      (hS.union hS')
    exact ⟨u, ⟨hu, fun h => hbu (Or.inl h)⟩, fun h => hbu (Or.inr h), ph, d, hdeg, hfr, hN'⟩

end GenusZeroPrimeToP
end G
end PadicSections
