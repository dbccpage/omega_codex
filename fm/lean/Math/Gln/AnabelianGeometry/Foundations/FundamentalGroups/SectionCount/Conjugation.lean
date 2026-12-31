import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections

open G

theorem stepgluConj_holds : PadicSections.G.frobeniusConjIsHomeomorph := by
  intro k L A _ _ _ _ _ l S Q ph _ hF
  have hG : IsGalois L (G.twT k L A l S) := G.tower_isGalois k L A l S
  have : Algebra.IsIntegral L (G.twT k L A l S) := inferInstance
  have hK : G.KeepsBaseField (K := L) ph := ⟨hF.2.1, hF.2.2.1⟩
  refine ⟨{ toMulEquiv := G.GaloisConjMulEquiv ph hK,
            continuous_toFun := G.galoisConjMulEquiv_cont ph hK,
            continuous_invFun := G.galoisConjMulEquiv_cont ph.symm hK.symm }, fun g x => rfl⟩

end PadicSections

end
