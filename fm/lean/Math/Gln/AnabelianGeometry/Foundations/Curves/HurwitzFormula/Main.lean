import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzFormula.Statement
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.FiniteExtension

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B

theorem hurwitzFormula_HuI_holds : HuI := by
  intro k F L _ _ _ _ _ _ _ _ _ g g' hk hF hg hg'
  classical
  obtain ⟨x, hxt, -⟩ := hF.2.1
  obtain ⟨⟨Dx, hDx⟩, hPF⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k F hF x hxt
  obtain ⟨hfdF, -⟩ := hPF Dx hDx
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {algebraMap F L x}) L := by
    rw [finrank_adjoin_simple_tower x]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  have hfd : FiniteDimensional (IntermediateField.adjoin k {algebraMap F L x}) L :=
    Module.finite_of_finrank_pos hpos
  have hL : IsFunField k L := FunctionFieldOfFiniteExtension.funField_of_finite hk hF x hxt hfd
  have := hurwitzGenusInequality_holds k F L hF hL inferInstance inferInstance (g : ℤ) (g' : ℤ) hg hg'
  linarith

end TowerRegulators
end G
end PadicSections
