import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusLiftPower

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxRedA

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfAxPl Classical

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k)) (κ : ℕ) (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb)

theorem r_poly (hr : RedSpec om q κ Fs Fb r) (P : (WittLevelRing om q (κ + 1))[X]) :
    r (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb) (algebraMap _ (A0k om q (κ + 1) Fs) P)) =
      AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap _ (A0k om q κ Fs)
        (P.map (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ))) := by
  have h := Polynomial.ringHom_ext
    (f := r.comp ((AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)).comp
      (algebraMap _ (A0k om q (κ + 1) Fs))))
    (g := ((AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)).comp (algebraMap _ (A0k om q κ Fs))).comp
      (Polynomial.mapRingHom (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ)))
    (fun a => by
      show r (AdjoinRoot.of _ (algebraMap _ _ (C a))) =
        AdjoinRoot.of _ (algebraMap _ _ ((C a).map (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ)))
      rw [Polynomial.map_C]
      exact hr.1 a)
    (by
      show r (AdjoinRoot.of _ (algebraMap _ _ X)) =
        AdjoinRoot.of _ (algebraMap _ _ (X.map (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ)))
      rw [Polynomial.map_X]
      exact hr.2.1)
  exact RingHom.congr_fun h P

theorem Yk_eq_image_succ : TeichmullerLiftedPoints om q κ Fs = (TeichmullerLiftedPoints om q (κ + 1) Fs).image (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) := by
  unfold TeichmullerLiftedPoints
  rw [Finset.image_image]
  rfl

theorem r_E (hr : RedSpec om q κ Fs Fb r)
    (hinj : Set.InjOn (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set _)) :
    r (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)
      (algebraMap _ (A0k om q (κ + 1) Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a)))) =
    AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)
      (algebraMap _ (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) := by
  rw [r_poly om q Fs Fb κ r hr, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod]
  congr 3
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [Yk_eq_image_succ om q Fs κ, Finset.prod_image (fun x hx y hy h => hinj hx hy h)]

end

end GeoOfAxRedA
end G
end PadicSections
