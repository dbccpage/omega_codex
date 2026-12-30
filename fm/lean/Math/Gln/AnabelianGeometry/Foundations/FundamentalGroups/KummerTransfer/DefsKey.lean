import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement

noncomputable section

namespace PadicSections
namespace G

open B

def isKummerCharacterOf {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (z : ℕ → k) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H)
    (ch : H →* Multiplicative (ZMod l)) : Prop :=
  ∀ (g : H) (y : twT k L A l S), y ^ l = (f : twT k L A l S) →
    (g : towerGaloisGroup₂ k L A l S) y =
      algebraMap L _ (algebraMap k L (z 1)) ^ (Multiplicative.toAdd (ch g)).val * y

def KummerUnramifiedIffDivisorDivisible : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ (r : ℕ) (Wc : Fin r → towerPlace k L A l S) (c : Fin r → towerGaloisGroup₂ k L A l S),
      (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ i, twCan z (Wc i) (c i)) →
      ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l, ∀ ch : H →* Multiplicative (ZMod l),
        isKummerCharacterOf z H (f : towerLayerField H) ch →
        ∀ D : HDiv k (towerLayerField H), IsDivOf k (towerLayerField H) (f : towerLayerField H) D →
          (UnramifiedCharacterTransfer.ur c H ch ↔ ∀ V, (l : ℤ) ∣ D V)

def KummerTransferPairingCriterion : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    letI := layerConstantAlgebra H
    ∀ (f0 : towerLayerField H) (D0 : DegreeZeroDivisors k (towerLayerField H)), f0 ≠ 0 →
      IsDivOf k (towerLayerField H) f0 (l • (D0 : HDiv k (towerLayerField H))) → (∀ u : towerLayerField H, u ^ l ≠ f0) →
    ∀ ch0 : H →* Multiplicative (ZMod l), isKummerCharacterOf z H f0 ch0 →
    ∀ (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H), H₁.subgroupOf H = ch0.ker →
    ∀ hfi : (H₁.subgroupOf H).FiniteIndex,
      letI := layerConstantAlgebra H₁
      ∀ (h : towerLayerField H₁) (D1 : HDiv k (towerLayerField H₁)), h ≠ 0 → IsDivOf k (towerLayerField H₁) h (l • D1) →
      ∀ χ : H₁ →* Multiplicative (ZMod l), isKummerCharacterOf z H₁ h χ →
      ∃ (n : towerLayerField H) (E : DegreeZeroDivisors k (towerLayerField H)), n ≠ 0 ∧
        IsDivOf k (towerLayerField H) n (l • (E : HDiv k (towerLayerField H))) ∧
        isKummerCharacterOf z H n (letI := hfi; UnramifiedCharacterTransfer.cor h1 χ) ∧
        ∀ e : PicardZero k (towerLayerField H) → PicardZero k (towerLayerField H) → k, PadicSections.V.IsWeilPairingOfLevel l e →
          e (PadicSections.V.DegreeZeroClass E) (PadicSections.V.DegreeZeroClass D0) = 1

end G
end PadicSections

end
