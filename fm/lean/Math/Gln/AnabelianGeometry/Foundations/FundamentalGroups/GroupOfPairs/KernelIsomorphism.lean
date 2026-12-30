import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

def deckEquivTowerPairKer : MarkedLineGaloisGroup l a ≃ₜ* (towerPairProj l a).ker :=
  let m : MarkedLineGaloisGroup l a ≃* (towerPairProj l a).ker := MulEquiv.ofBijective _ (deckToTowerPairKer_bijective l a)
  let h : MarkedLineGaloisGroup l a ≃ₜ (towerPairProj l a).ker :=
    m.toEquiv.toHomeomorphOfContinuousOpen (continuous_deckToTowerPairKer l a) (isOpenMap_deckToTowerPairKer l a)
  { m with continuous_toFun := continuous_deckToTowerPairKer l a, continuous_invFun := h.continuous_invFun }

theorem deckEquivTowerPairKer_apply (σ : MarkedLineGaloisGroup l a) : deckEquivTowerPairKer l a σ = deckToTowerPairKer l a σ := rfl

end HR
end G
end PadicSections
