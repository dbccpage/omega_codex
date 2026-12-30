import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.GenusLemmas

namespace PadicSections.G.LocalCurveModels

open PadicSections.B

theorem constantExtension_xe_holds : ExistsPlaceOver₂ := by
  intro κ F K L _ _ _ _ _ _ _ _ _ _ hE hc W
  let _ : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq (fun c => (hc c).symm)
  obtain ⟨Q, hQK, hQF⟩ := PadicSections.V.exists_valuationSubring_over_place₂ hE W
  have hne : Q ≠ ⊤ := by
    intro h
    apply W.2.2
    ext b
    simp only [ValuationSubring.mem_top, iff_true]
    exact (hQF b).mp (by rw [h]; exact ValuationSubring.mem_top _)
  refine ⟨⟨Q, hQK, hne⟩, ?_⟩
  ext b
  exact hQF b

end PadicSections.G.LocalCurveModels
