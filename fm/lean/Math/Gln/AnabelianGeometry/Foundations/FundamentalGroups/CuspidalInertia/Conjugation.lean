import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G

theorem frobenius_conj_homeomorph : FrobeniusConjHomeomorph := by
  intro k L A _ _ _ _ _ l S _ Q ph hF
  have hG : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  have : Algebra.IsIntegral L (twT k L A l S) := inferInstance
  have hK : KeepsBaseField (K := L) ph := ⟨hF.2.1, hF.2.2.1⟩
  exact ⟨{ toMulEquiv := GaloisConjMulEquiv ph hK,
            continuous_toFun := galoisConjMulEquiv_cont ph hK,
            continuous_invFun := galoisConjMulEquiv_cont ph.symm hK.symm }, fun g x => rfl⟩

end G
end PadicSections

end
