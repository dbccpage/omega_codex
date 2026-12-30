import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.LayerGenerators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.OrderDivisibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.BaseLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

def picZeroTorsionBound (K : Type) [Field K] (l : ℕ) : Prop :=
  ∀ (M : Type) [Field M] [Algebra K M], IsFunField K M → ∀ g : ℕ, IsGenus K M g →
    Finite (Pic0Tors K M l) ∧ Nat.card (Pic0Tors K M l) ≤ l ^ (2 * g)

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem layerSatisfiesBounds_layerBounds (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g)
    (hPic : picZeroTorsionBound K l) (hEc : IsAlgClosed E) (hA : Algebra.IsAlgebraic F E) (hl : l.Prime)
    (hlK : (l : K) ≠ 0) (hS : S.Finite) {n0 : ℕ} (hn0 : S.ncard ≤ n0) :
    ∀ j, layerSatisfiesBounds K F E l S j (layerBounds l g.toNat n0 j) := by
  intro j
  induction j with
  | zero => exact layerSatisfiesBounds_zero hK hF hg hS hn0
  | succ j ih =>
    obtain ⟨hfd, hrk, ⟨gM, hgM, hgen⟩, hOv, hs⟩ := ih
    haveI := hfd
    letI := intermediateConstantsAlgebra (K := K) (FrattiniLayerField K F E l j S)
    have hP := hPic (FrattiniLayerField K F E l j S) (isFunField_intermediateField hK hF _) gM hgen
    obtain ⟨r, hr, ys, hys, heq⟩ :=
      frattiniLayer_bounded_representatives TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds kummerRootOrderDvdIntermediate_holds hK hF hEc hA hl hlK hS j hgen hP hOv hs
    obtain ⟨hfd', hrk', ⟨g', hg'le, hg'⟩, hOv', hs'⟩ :=
      kummerTower_bounds kummerRootOrderDvdIntermediate_holds hK hF hEc hA hl hlK hS (FrattiniLayerField K F E l j S) hgen hOv hs r ys
        (fun t => (hys t).1)
    have hrR : r ≤ l ^ (2 * (layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2) :=
      hr.trans (Nat.pow_le_pow_right hl.pos (by omega))
    have hpw := Nat.pow_le_pow_right hl.pos hrR
    show layerSatisfiesBounds K F E l S (j + 1)
      ((l ^ (l ^ (2 * (layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2))) *
          (layerBounds l g.toNat n0 j).1,
        (l ^ (l ^ (2 * (layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2))) *
          ((layerBounds l g.toNat n0 j).2.1 +
            l ^ (2 * (layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2) *
              (layerBounds l g.toNat n0 j).2.2),
        (l ^ (l ^ (2 * (layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2))) *
          (layerBounds l g.toNat n0 j).2.2)
    unfold layerSatisfiesBounds
    rw [heq]
    refine ⟨hfd', hrk'.trans (Nat.mul_le_mul hpw hrk), ⟨g', hg'le.trans
      (Nat.mul_le_mul hpw (Nat.add_le_add hgM (Nat.mul_le_mul_right _ hrR))), hg'⟩, hOv',
      hs'.trans (Nat.mul_le_mul_right _ hpw)⟩

end UltralimitFunctionField
end G
end PadicSections
