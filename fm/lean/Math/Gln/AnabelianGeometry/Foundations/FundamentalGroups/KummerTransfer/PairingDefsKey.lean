import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.DefsKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Restriction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def fixedLayerInclusionAlgebra {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} {H₁ H : Subgroup (towerGaloisGroup₂ k L A l S)} (h1 : H₁ ≤ H) :
    Algebra (towerLayerField H) (towerLayerField H₁) :=
  (ptAvgIncl h1).toAlgebra

theorem isScalarTower_fixedLayer_inclusion {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} {H₁ H : Subgroup (towerGaloisGroup₂ k L A l S)} (h1 : H₁ ≤ H) :
    @IsScalarTower k (towerLayerField H) (towerLayerField H₁) (layerConstantAlgebra H).toSMul (fixedLayerInclusionAlgebra h1).toSMul
      (layerConstantAlgebra H₁).toSMul := by
  letI a1 : Algebra k (towerLayerField H) := layerConstantAlgebra H
  letI a2 : Algebra k (towerLayerField H₁) := layerConstantAlgebra H₁
  letI a3 : Algebra (towerLayerField H) (towerLayerField H₁) := fixedLayerInclusionAlgebra h1
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

def KummerKernelLayerCyclicCover : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    letI := layerConstantAlgebra H
    ∀ (f0 : towerLayerField H) (D0 : HDiv k (towerLayerField H)), f0 ≠ 0 →
      IsDivOf k (towerLayerField H) f0 (l • D0) → (∀ u : towerLayerField H, u ^ l ≠ f0) →
    ∀ ch0 : H →* Multiplicative (ZMod l), isKummerCharacterOf z H f0 ch0 →
    ∀ (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H), H₁.subgroupOf H = ch0.ker →
      letI := layerConstantAlgebra H₁
      letI := fixedLayerInclusionAlgebra h1
      haveI := isScalarTower_fixedLayer_inclusion h1
      IsFunField k (towerLayerField H₁) ∧ Nonempty (PadicSections.K.ClPerf_Cov k (towerLayerField H) (towerLayerField H₁) l f0)

def KummerTransferEqNormCharacter : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H), (H₁.subgroupOf H).Normal →
    ∀ hfi : (H₁.subgroupOf H).FiniteIndex,
      letI := fixedLayerInclusionAlgebra h1
      ∀ (h : towerLayerField H₁), (∃ y : twT k L A l S, y ^ l = (h : twT k L A l S)) →
      ∀ χ : H₁ →* Multiplicative (ZMod l), isKummerCharacterOf z H₁ h χ →
      ∀ n : towerLayerField H, algebraMap (towerLayerField H) (towerLayerField H₁) n = PadicSections.K.ConjugateProduct (towerLayerField H) h →
        isKummerCharacterOf z H n (letI := hfi; UnramifiedCharacterTransfer.cor h1 χ)

def CyclicCoverNormDivisorPairing : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f0 : F) (D0 : DegreeZeroDivisors k F)
    (_c : PadicSections.K.ClPerf_Cov k F F' l f0), PadicSections.K.ClPerf_Std k F F' l f0 (D0 : HDiv k F) →
    ∀ (h : F') (D1 : HDiv k F') (n : F), h ≠ 0 → IsDivOf k F' h (l • D1) →
      algebraMap F F' n = PadicSections.K.ConjugateProduct F h →
      ∃ E : DegreeZeroDivisors k F, IsDivOf k F n (l • (E : HDiv k F)) ∧
        ∀ e : PicardZero k F → PicardZero k F → k, PadicSections.V.IsWeilPairingOfLevel l e →
          e (PadicSections.V.DegreeZeroClass E) (PadicSections.V.DegreeZeroClass D0) = 1

end G
end PadicSections

end
