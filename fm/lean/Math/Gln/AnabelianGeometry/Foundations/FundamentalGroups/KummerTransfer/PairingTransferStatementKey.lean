import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingDefsKey

noncomputable section

namespace PadicSections
namespace G

open B

def KummerTransferEqNormCharacterOpen : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H), IsOpen (H₁ : Set (towerGaloisGroup₂ k L A l S)) →
      (H₁.subgroupOf H).Normal →
    ∀ hfi : (H₁.subgroupOf H).FiniteIndex,
      letI := fixedLayerInclusionAlgebra h1
      ∀ (h : towerLayerField H₁), (∃ y : twT k L A l S, y ^ l = (h : twT k L A l S)) →
      ∀ χ : H₁ →* Multiplicative (ZMod l), isKummerCharacterOf z H₁ h χ →
      ∀ n : towerLayerField H, algebraMap (towerLayerField H) (towerLayerField H₁) n = PadicSections.K.ConjugateProduct (towerLayerField H) h →
        isKummerCharacterOf z H n (letI := hfi; UnramifiedCharacterTransfer.cor h1 χ)

end G
end PadicSections

end
