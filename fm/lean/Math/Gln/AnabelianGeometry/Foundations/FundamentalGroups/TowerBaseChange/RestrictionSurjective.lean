import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.AutomorphismExtension

noncomputable section

namespace PadicSections.G
namespace GenBCOntoC

open B GenBCGlue

theorem resOnto : TowerBaseChangeRestriction.TowerAutExtendsAlongBaseChange := by
  intro p l n g ka Lb Ab A' _ _ _ _ _ _ _ Sb hH L' A'' _ _ _ _ S' jL hC j hj τ
  obtain ⟨-, -, -, -, -, hka, -, -⟩ := hH
  haveI := hka
  haveI := TowerBaseChangeRestriction.normal_proEllTower A' L' A'' l (Set.range S')
  haveI := TowerBaseChangeRestriction.normal_proEllTower ka Lb Ab l (Set.range Sb)
  exact GenBCOntoB.onto_core jL j hj hC.2.1 hC.2.2.1 hC.2.2.2.2 τ

end GenBCOntoC
end PadicSections.G
