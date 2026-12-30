import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerLevels.LevelStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.GenusZero

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem universalDomainExists_holds : UniversalDomainExists := by
  intro p _ K _ _ k _ _ _
  obtain ⟨Ω, _, _, hΩ, htr⟩ := PadicSections.G.ZarhinThetaJacobians.existsUniversalDomain_holds k
  let _ : Algebra K Ω := ((algebraMap k Ω).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, inferInstance, hΩ, htr⟩, ⟨inferInstance, ?_, hΩ, htr⟩⟩
  exact IsAlgClosed.instIsAlgClosure k

end PadicSections.G.Mv
