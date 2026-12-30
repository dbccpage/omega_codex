import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace LiftedRingHomExtProof

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem akext_holds : PadicSections.G.GeoOfGalS.LiftedRingHomExt := by
  intro p _ k _ om q κ Fs Fb B _ f g hc hy hth
  have h0 : f.comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) = g.comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
    apply Polynomial.ringHom_ext
    · intro c
      have := hc c
      rw [IsScalarTower.algebraMap_apply (WittLevelRing om q κ) (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb),
        IsScalarTower.algebraMap_apply (WittLevelRing om q κ) (WittLevelRing om q κ)[X] (A0k om q κ Fs),
        AdjoinRoot.algebraMap_eq, Polynomial.algebraMap_eq] at this
      exact this
    · simpa [yk, yA] using hy
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · ext c
    exact RingHom.congr_fun h0 c
  · exact hth

end LiftedRingHomExtProof
end G
end PadicSections
