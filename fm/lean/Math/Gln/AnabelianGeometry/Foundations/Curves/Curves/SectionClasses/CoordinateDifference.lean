import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.PointOnCurve

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {O : ValuationSubring Om} {f : Om[X]}

theorem integral_const_eq_of_congr_at_place (V : B.HPlace Om F) (z : F) (a a' : O)
    (h : V.1.valuation (z - algebraMap Om F (a : Om)) < 1)
    (h' : V.1.valuation (z - algebraMap Om F (a' : Om)) < 1) : a = a' :=
  Subtype.ext (S4Nrm1_uniq V z _ _ h h')

theorem residue_ne_zero_of_both_charts (C : KCurve Om F f) (g : ℕ) (V : B.HPlace Om F) (a b u w : O)
    (h1 : C.IsFirstChartPoint V a b) (h2 : C.IsSecondChartPoint g V u w) (hu : IsLocalRing.residue O u = 0) : False := by
  have e : (a : Om) * u = 1 := coord_mul_eq_one_of_both_charts C g V a b u w h1 h2
  have e' : a * u = 1 := Subtype.ext (by simpa using e)
  have := congrArg (IsLocalRing.residue O) e'
  rw [map_mul, hu, mul_zero, map_one] at this
  exact zero_ne_one this

theorem coordinateDifference_unique (C : KCurve Om F f) (g : ℕ) (P R : B.HPlace Om F) (e e' : Om)
    (h : IsCoordinateDifference O C g P R e) (h' : IsCoordinateDifference O C g P R e') : e = e' := by
  rcases h with ⟨a, b, a', b', hP, hR, hra, hrb, hc⟩ | ⟨u, w, u', w', hP, hR, hu, hu', hw, hc⟩ <;>
    rcases h' with ⟨α, β, α', β', qP, qR, qra, qrb, qc⟩ | ⟨μ, ν, μ', ν', qP, qR, qu, qu', qw, qc⟩
  · obtain rfl := integral_const_eq_of_congr_at_place P C.x a α hP.1 qP.1
    obtain rfl := integral_const_eq_of_congr_at_place P C.y b β hP.2 qP.2
    obtain rfl := integral_const_eq_of_congr_at_place R C.x a' α' hR.1 qR.1
    obtain rfl := integral_const_eq_of_congr_at_place R C.y b' β' hR.2 qR.2
    rcases hc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases qc with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · rfl
    · exact absurd h2 h1
    · exact absurd h1 h2
    · rfl
  · exact (residue_ne_zero_of_both_charts C g P a b μ ν hP qP qu).elim
  · exact (residue_ne_zero_of_both_charts C g P α β u w qP hP hu).elim
  · obtain rfl := integral_const_eq_of_congr_at_place P C.x⁻¹ u μ hP.1 qP.1
    obtain rfl := integral_const_eq_of_congr_at_place P (C.y / C.x ^ (g + 1)) w ν hP.2 qP.2
    obtain rfl := integral_const_eq_of_congr_at_place R C.x⁻¹ u' μ' hR.1 qR.1
    obtain rfl := integral_const_eq_of_congr_at_place R (C.y / C.x ^ (g + 1)) w' ν' hR.2 qR.2
    rcases hc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases qc with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · rfl
    · exact absurd h2 h1
    · exact absurd h1 h2
    · rfl

end K
end PadicSections

end
