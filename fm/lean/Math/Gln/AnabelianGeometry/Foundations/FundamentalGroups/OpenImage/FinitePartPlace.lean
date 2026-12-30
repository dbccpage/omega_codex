import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.Separability
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InactiveCaseLemmas

noncomputable section

namespace PadicSections
namespace G

open ConstantFixingAutomorphisms GaloisOpenImageEqualizerField TameExtensionSeparable

def LgpL7OFinPlaceStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : Finset (HE.Cl (RatFunc (ZMod p)))),
    (∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) →
    ∃ w : ValuationSubring (HE.kz (F := ZMod p) p), w ≠ ⊤ ∧
      ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w → ∀ t ∈ T, ¬ W.valuation t < 1

namespace TameExtensionInertiaFixed

theorem mInert {p : ℕ} [Fact p.Prime] (T : Set (HE.Cl (RatFunc (ZMod p))))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (hW : W ≠ ⊤)
    (hWT : ∀ t ∈ T, ¬ W.valuation t < 1) (g : HE.GK (RatFunc (ZMod p)))
    (hg : ∀ x ∈ HE.kz (F := ZMod p) p, g x = x) (hi : HE.InertAt g W) :
    ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p T, g x = x := by
  have hle : MaximalSolvablePrimeToPExtension (F := ZMod p) p T ≤ eqF g 1 := by
    rw [MaximalSolvablePrimeToPExtension]
    refine iSup_le fun E => ?_
    intro x hx
    rw [mem_eqF]
    exact E.2.2.2.2.2 W hW hWT g hg hi x hx
  intro x hx
  exact (mem_eqF _ _ _).mp (hle hx)

end TameExtensionInertiaFixed

end G
end PadicSections
