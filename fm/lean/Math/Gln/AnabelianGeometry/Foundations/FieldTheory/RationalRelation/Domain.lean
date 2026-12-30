import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Statements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes

noncomputable section

namespace PadicSections
namespace G

theorem geometric_element_in_all_levels : GeometricElementInAllLevels := by
  intro p l _ hl hpl K _ _ D m' g hg b hb
  obtain ⟨hbar, b0, -, hb0⟩ := hg
  have hK : g ∈ (D.Km m').fixingSubgroup := by
    unfold HE.GLa at hb0
    rw [IntermediateField.fixingSubgroup_sup] at hb0
    exact hb0.1
  exact mem_levelGroup_of_mem_barPart p l D (Fact.out : p.Prime) hl hpl m' b hb g ⟨hK, hbar.2⟩

end G
end PadicSections
