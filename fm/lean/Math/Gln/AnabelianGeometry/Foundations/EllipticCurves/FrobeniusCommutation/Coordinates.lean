import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.SinglePointApproximate
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

section Q
variable {F : Type} [Field F]

theorem coords_congr {lam : F} {p : Pt lam} {x y x' y' : F} (h : HasAffineCoordinates₂ p x y) (hx : x = x') (hy : y = y') : HasAffineCoordinates₂ p x' y' := by
  subst hx hy; exact h

theorem coords_sub_chord {lam : F} {P P' : Pt lam} {x y x' y' : F} (hP : HasAffineCoordinates₂ P x y) (hP' : HasAffineCoordinates₂ P' x' y') (hx : x ≠ x') :
    HasAffineCoordinates₂ (P - P') (((y + y') / (x - x')) ^ 2 + (1 + lam) - x - x')
      (-(((y + y') / (x - x')) * ((((y + y') / (x - x')) ^ 2 + (1 + lam) - x - x') - x) + y)) := by
  obtain ⟨hn, rfl⟩ := hP
  obtain ⟨hn', rfl⟩ := hP'
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  apply coords_some_of_eq
  · rw [slope_of_X_ne hx]
    simp only [addX, negY, LegendreAffineCurve]
    ring
  · rw [slope_of_X_ne hx]
    simp only [addY, negAddY, addX, negY, LegendreAffineCurve]
    ring

theorem coords_neg₂ {lam : F} {P : Pt lam} {x y : F} (hP : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (-P) x (-y) := by
  obtain ⟨hn, rfl⟩ := hP
  rw [Point.neg_some]
  apply coords_some_of_eq
  · rfl
  · simp only [negY, LegendreAffineCurve]; ring

end Q

end PadicSections.G.LocalCurveModels
