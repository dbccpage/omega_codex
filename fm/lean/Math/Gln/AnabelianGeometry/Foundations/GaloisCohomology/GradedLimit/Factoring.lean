import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.FactoringStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.GradedLimit.InducedFactoring

namespace PadicSections
namespace G

theorem inducedFactoringOfGrading_holds : InducedFactoringOfGrading := by
  intro l D A _ _ _ _ _ _ _ L Y _ _ _ pt C hint hpt hC hfix hNex hex hst a
  obtain ⟨N, hNn, hNo, hNt⟩ := hNex a
  obtain ⟨k, hk⟩ := hex a
  refine ⟨N, hNn, k, hNo, ?_⟩
  intro N'' hle hN''n hN''o
  obtain ⟨b, hab, hstab⟩ := hst a N'' hN''n hN''o
  obtain ⟨u, w, hu, hw, ht⟩ :=
    GradedInducedFactoring.core L Y pt C hint hpt hC hfix a N hNo hNt N'' hle hN''o b hab hstab
  exact ⟨b, hab, L.X a, inferInstance, inferInstance, u, w, hk, hu, hw, ht⟩

end G
end PadicSections
