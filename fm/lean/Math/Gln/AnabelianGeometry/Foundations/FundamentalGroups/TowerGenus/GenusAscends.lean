import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrimeIndexInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.HurwitzStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.Eigenvector
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

theorem ptTwGenusUp_holds : GenusTwoLeAscends := by
  intro k L A _ _ _ _ _ l S hS H H' hH hle hH'
  have hB : twBase k L A l := ⟨hS.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.1⟩
  obtain ⟨-, hC, -, hP⟩ := galois_towerGroup_isProL k L A l S hB
  have hl : l.Prime := hS.2.2.2.2.2.1
  intro hG
  exact ptTwGenusUpA_ind hl hP H (fun K => @GenusGeTwo k (towerLayerField K) _ _ (layerConstantAlgebra K)) hG
    (fun R K hR hK hKR _ hnor hidx hPR => by
      obtain ⟨y, hy, hfix, hyl, hne⟩ := ptTwGenusUpD_y hS R K hK hR hKR hnor hidx
      exact ptTwGenusUpC_step hS R K hR hK hKR y hy hfix hyl hne hPR) H' hH' hle

end G
end PadicSections

end
