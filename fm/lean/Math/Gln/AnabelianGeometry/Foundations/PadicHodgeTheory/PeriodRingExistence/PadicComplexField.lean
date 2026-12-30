import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums

namespace PadicSections.G.PadicComplexField

theorem big (l : ℕ) [Fact l.Prime] : PadicSections.G.SectionDatumSenTheory.Big l ℂ_[l] := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  have h : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← h, PadicComplex.norm_extends']
  simp

end PadicSections.G.PadicComplexField
