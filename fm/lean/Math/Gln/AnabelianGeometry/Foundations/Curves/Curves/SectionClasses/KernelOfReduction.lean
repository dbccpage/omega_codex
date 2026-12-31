import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.CoordinateDifference
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldOfClosedField

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {O : ValuationSubring Om} {fO : O[X]}

theorem reduced_curve_smooth {g : ℕ} (hG : HasHyperellipticGoodReduction O fO g) : KSmooth (fO.map (IsLocalRing.residue O)) g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  refine ⟨h1, ?_, h4, ?_⟩
  · have := h2.map (IsLocalRing.residue O)
    rw [map_ofNat] at this
    exact this.ne_zero
  · have := (natDegree_map_le (f := IsLocalRing.residue O) (p := fO)).trans h3
    omega

theorem S4Nrm4_on (C : KCurve Om F (fO.map (algebraMap O Om))) (V : B.HPlace Om F) (a b : O)
    (h : C.IsFirstChartPoint V a b) : b ^ 2 = fO.eval a := by
  have e := S4Nrm2_on C V a b h
  have key : algebraMap O Om (b ^ 2) = algebraMap O Om (fO.eval a) := by
    rw [map_pow, ← eval₂_at_apply, ← eval_map]; exact e
  exact Subtype.ext key

theorem secondChart_integral_point_on_curve {g : ℕ} (hd : fO.natDegree ≤ 2 * g + 2)
    (C : KCurve Om F (fO.map (algebraMap O Om))) (V : B.HPlace Om F) (u w : O)
    (h : C.IsSecondChartPoint g V u w) :
    w ^ 2 = ∑ i ∈ Finset.range (2 * g + 3), fO.coeff i * u ^ (2 * g + 2 - i) := by
  have e := secondChart_point_on_curve C g (natDegree_map_le.trans hd) V u w h
  have key : algebraMap O Om (w ^ 2) =
      algebraMap O Om (∑ i ∈ Finset.range (2 * g + 3), fO.coeff i * u ^ (2 * g + 2 - i)) := by
    rw [map_pow, map_sum]
    simp only [map_mul, map_pow, ← coeff_map]
    exact e
  exact Subtype.ext key

theorem S4Nrm4_inf {g : ℕ} (hd : fO.natDegree ≤ 2 * g + 2)
    (C : KCurve Om F (fO.map (algebraMap O Om))) (V : B.HPlace Om F) (u w : O)
    (h : C.IsSecondChartPoint g V u w) (hu : IsLocalRing.residue O u = 0) :
    IsLocalRing.residue O w ^ 2 = (fO.map (IsLocalRing.residue O)).coeff (2 * g + 2) := by
  have e := congrArg (IsLocalRing.residue O) (secondChart_integral_point_on_curve hd C V u w h)
  rw [map_pow, map_sum] at e
  rw [e, coeff_map, Finset.sum_eq_single (2 * g + 2)]
  · simp
  · intro i hi hne
    have : 0 < 2 * g + 2 - i := by
      have := Finset.mem_range.1 hi; omega
    rw [map_mul, map_pow, hu, zero_pow this.ne', mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

variable {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem S4Nrm4_red [IsAlgClosed Om] (hEx : CurvePointHasPlace.{u}) {g : ℕ}
    (C : KCurve Om F (fO.map (algebraMap O Om)))
    (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
    (red : B.Pic Om F →+ B.Pic (IsLocalRing.ResidueField O) Fb) (hG : HasHyperellipticGoodReduction O fO g)
    (hR : KIsRed C Cb g red) (P R : B.HPlace Om F) (e : Om) (h : IsCoordinateDifference O C g P R e) :
    red (DivisorClass₂ (Finsupp.single P 1)) = red (DivisorClass₂ (Finsupp.single R 1)) := by
  have := isAlgClosed_residueField_valuationSubring₇ O
  have hS := reduced_curve_smooth hG
  have hE := hEx _ Fb _ g Cb hS
  rcases h with ⟨a, b, a', b', hP, hQ, hra, hrb, -⟩ | ⟨u, w, u', w', hP, hQ, hu, hu', hw, -⟩
  · have hon := congrArg (IsLocalRing.residue O) (S4Nrm4_on C P a b hP)
    rw [map_pow, ← eval₂_at_apply, ← eval_map] at hon
    obtain ⟨W, hW⟩ := hE.1 _ _ hon
    rw [hR P W (Or.inl ⟨a, b, hP, hW⟩), hR R W (Or.inl ⟨a', b', hQ, by rwa [← hra, ← hrb]⟩)]
  · have hon := S4Nrm4_inf hG.2.2.1 C P u w hP hu
    obtain ⟨W, hW⟩ := hE.2 _ hon
    rw [hR P W (Or.inr ⟨u, w, hP, by rwa [hu]⟩),
      hR R W (Or.inr ⟨u', w', hQ, by rwa [hu', ← hw]⟩)]

end K
end PadicSections

end
