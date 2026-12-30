import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.PointDescent
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SameResidue
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsF
variable {K L : Type} [Field K] [Field L] [Algebra K L]
def pointCastCurveEq {W₁ W₂ : WeierstrassCurve.Affine L} (h : W₁ = W₂) (P : W₁.Point) : W₂.Point := h ▸ P
theorem pointCastCurveEq_add {W₁ W₂ : WeierstrassCurve.Affine L} (h : W₁ = W₂) (P Q : W₁.Point) :
    pointCastCurveEq h (P + Q) = pointCastCurveEq h P + pointCastCurveEq h Q := by subst h; rfl
theorem pointCastCurveEq_some {W₁ W₂ : WeierstrassCurve.Affine L} (h : W₁ = W₂) {x y : L} (hn : W₁.Nonsingular x y) :
    pointCastCurveEq h (WeierstrassCurve.Affine.Point.some x y hn) = WeierstrassCurve.Affine.Point.some x y (h ▸ hn) := by
  subst h; rfl
theorem pointCastCurveEq_zero {W₁ W₂ : WeierstrassCurve.Affine L} (h : W₁ = W₂) : pointCastCurveEq h (0 : W₁.Point) = 0 := by
  subst h; rfl
theorem legendre_baseChange_eq (a : K) : (LegendreAffineCurve a).baseChange L = LegendreAffineCurve (algebraMap K L a) := legendre_map_ringHom (algebraMap K L) a
def legendrePointBaseChange (a : K) (P : Pt a) : PtL a L :=
  pointCastCurveEq (W₁ := (LegendreAffineCurve a).baseChange L) (W₂ := LegendreAffineCurve (algebraMap K L a)) (legendre_baseChange_eq a)
    (WeierstrassCurve.Affine.Point.map (W' := LegendreAffineCurve a) (Algebra.ofId K L) P)
theorem legendrePointBaseChange_add (a : K) (P Q : Pt a) : legendrePointBaseChange (L := L) a (P + Q) = legendrePointBaseChange a P + legendrePointBaseChange a Q := by
  unfold legendrePointBaseChange
  exact (congrArg (pointCastCurveEq _) (map_add _ P Q)).trans (pointCastCurveEq_add _ _ _)
theorem legendrePointBaseChange_co (a : K) {x y : K} (h : (LegendreAffineCurve a).Nonsingular x y) :
    HasAffineCoordinates₂ (legendrePointBaseChange (L := L) a (WeierstrassCurve.Affine.Point.some x y h)) (algebraMap K L x) (algebraMap K L y) := by
  unfold legendrePointBaseChange
  erw [WeierstrassCurve.Affine.Point.map_some, pointCastCurveEq_some]
  exact ⟨_, rfl⟩
theorem ct_eq_legendrePointBaseChange (a : K) (P : Pt a) : ct a P = legendrePointBaseChange (L := L) a P := by
  cases P with
  | zero =>
    rw [show (WeierstrassCurve.Affine.Point.zero : Pt a) = 0 from rfl, constantPoint_zero]
    unfold legendrePointBaseChange
    erw [WeierstrassCurve.Affine.Point.map_zero, pointCastCurveEq_zero]
  | some x y h =>
    have hc := legendrePointBaseChange_co (L := L) a h
    have hex : ∃ P' : PtL a L, ∃ x₁ y₁ x' y', HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h : Pt a) x₁ y₁ ∧
        algebraMap K L x₁ = x' ∧ algebraMap K L y₁ = y' ∧ HasAffineCoordinates₂ P' x' y' := ⟨_, x, y, _, _, ⟨h, rfl⟩, rfl, rfl, hc⟩
    unfold ct im
    rw [dif_pos hex]
    obtain ⟨x₁, y₁, x', y', h1, h2, h3, h4⟩ := hex.choose_spec
    obtain ⟨rfl, rfl⟩ := coordinates_unique h1 ⟨h, rfl⟩
    subst h2 h3
    exact point_eq_of_coordinates_eq h4 hc
theorem ct_point_add (a : K) (P Q : Pt a) : ct a (P + Q) = (ct a P + ct a Q : PtL a L) := by
  rw [ct_eq_legendrePointBaseChange, ct_eq_legendrePointBaseChange, ct_eq_legendrePointBaseChange, legendrePointBaseChange_add]
end PXsF
end PadicSections.G.LocalCurveModels
