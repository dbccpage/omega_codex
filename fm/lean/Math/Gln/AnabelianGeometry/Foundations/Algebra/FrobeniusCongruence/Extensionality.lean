import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusCongruenceGenerators

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

theorem t_y : AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) X) =
    yk om q κ Fs Fb := rfl

theorem t_th : AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb) = levelAdjoinedRoot om q κ Fs Fb := rfl

theorem t_c (r : WittLevelRing om q κ) :
    AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C r)) =
    algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) r := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply (WittLevelRing om q κ) (WittLevelRing om q κ)[X] (A0k om q κ Fs), Polynomial.algebraMap_eq]

theorem t_ext {B : Type} [CommRing B] (f g : LevelAdjoinRootRing om q κ Fs Fb →+* B)
    (hc : ∀ r : WittLevelRing om q κ, f (algebraMap _ _ r) = g (algebraMap _ _ r))
    (hy : f (yk om q κ Fs Fb) = g (yk om q κ Fs Fb))
    (ht : f (levelAdjoinedRoot om q κ Fs Fb) = g (levelAdjoinedRoot om q κ Fs Fb)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply]
      rw [t_c]
      exact hc r
    · simp only [RingHom.comp_apply]
      rw [t_y]
      exact hy
  · rw [t_th]
    exact ht

end FrobeniusCongruenceGenerators
end G
end PadicSections
