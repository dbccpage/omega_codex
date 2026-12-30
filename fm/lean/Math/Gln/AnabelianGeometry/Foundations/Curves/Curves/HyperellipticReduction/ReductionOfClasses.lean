import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.DivisorReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ScalingPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.FunctionRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldOfClosedField

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S1RedP

universe u

theorem smooth_residue_of_good {Om : Type u} [Field Om] {O : ValuationSubring Om} {fO : O[X]} {g : ℕ}
    (hG : HasHyperellipticGoodReduction O fO g) : KSmooth (fO.map (IsLocalRing.residue O)) g := by
  refine ⟨hG.1, ?_, hG.2.2.2.1, ?_⟩
  · have h := (hG.2.1.map (IsLocalRing.residue O)).ne_zero
    rwa [map_ofNat] at h
  · have h1 : (fO.map (IsLocalRing.residue O)).natDegree ≤ fO.natDegree := Polynomial.natDegree_map_le
    have h2 := hG.2.2.1
    have h3 := hG.2.2.2.2
    omega

end S1RedP

universe u

theorem classReductionExists_of_place_reduction (hD : DivisorOfReductionEqReducedDivisor.{u}) (hEx : PlaceReductionExists.{u}) (hU : PlaceReductionUnique₂.{u})
    (hDiv : HyperellipticDivisorExistsUnique.{u}) : ClassReductionExists.{u} := by
  intro Om _ _ O fO g F _ _ Fb _ _ C Cb hG
  have : IsAlgClosed (IsLocalRing.ResidueField O) := isAlgClosed_residueField_valuationSubring₇ O
  choose ρ hρ using fun V => hEx Om O fO g F Fb C Cb hG V
  have hiff : ∀ V W, KRedPt C Cb g V W ↔ ρ V = W := fun V W =>
    ⟨fun h => hU Om O fO g F Fb C Cb hG V _ _ (hρ V) h, fun h => h ▸ hρ V⟩
  let rD : PadicSections.B.HDiv Om F →+ PadicSections.B.HDiv (IsLocalRing.ResidueField O) Fb :=
    Finsupp.mapDomain.addMonoidHom ρ
  have hinj : Function.Injective (algebraMap O Om) := Subtype.val_injective
  have hP : ∀ D ∈ PadicSections.B.Prin Om F, rD D ∈ PadicSections.B.Prin (IsLocalRing.ResidueField O) Fb := by
    rintro D ⟨h, hh, hhD⟩
    obtain ⟨P, Q, R, hR, hrep⟩ := HyperellipticFunctionRepresentation.rep C h
    have hR0 : R ≠ 0 := by rintro rfl; simp at hR
    have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact mul_ne_zero hh hR (by rw [hrep]; simp)
    obtain ⟨c1, hc1, p, q, hp, hq, hu1⟩ := PolynomialPairGaussScaling.exists_scaling_integral_isUnit_coeff O P Q hPQ
    obtain ⟨c2, hc2, r, r', hr, hr', hu2⟩ := PolynomialPairGaussScaling.exists_scaling_integral_isUnit_coeff O R 0 (Or.inl hR0)
    have hu2' : ∃ i, IsUnit (r.coeff i) := by
      obtain ⟨i, hi | hi⟩ := hu2
      · exact ⟨i, hi⟩
      · have h0 : r' = 0 :=
          Polynomial.map_injective _ hinj (by rw [hr', mul_zero, Polynomial.map_zero])
        rw [h0, Polynomial.coeff_zero] at hi
        exact absurd hi not_isUnit_zero
    have ha2 : algebraMap Om F c2 ≠ 0 := (_root_.map_ne_zero _).2 hc2
    have heq : algebraMap Om F (c1 / c2) * h * aeval C.x (r.map (algebraMap O Om)) =
        aeval C.x (p.map (algebraMap O Om)) + aeval C.x (q.map (algebraMap O Om)) * C.y := by
      rw [hp, hq, hr]
      simp only [map_mul, aeval_C, map_div₀]
      rw [show algebraMap Om F c1 / algebraMap Om F c2 * h * (algebraMap Om F c2 * aeval C.x R) =
        algebraMap Om F c1 * (h * aeval C.x R) by field_simp, hrep]
      ring
    have hD' : PadicSections.B.IsDivOf Om F (algebraMap Om F (c1 / c2) * h) D :=
      HyperellipticFunctionRepresentation.isDivOf_const_mul₃ D hhD (div_ne_zero hc1 hc2)
    have hL0 := hD Om O fO g F Fb C Cb hG _ p q r hu2' hu1 heq
    dsimp only at hL0
    obtain ⟨hb0, hL⟩ := hL0
    obtain ⟨⟨Db, hDb⟩, -⟩ := hDiv _ Fb _ g Cb (S1RedP.smooth_residue_of_good hG) _ hb0
    have hDD : rD D = Db := by
      ext W
      obtain ⟨s, hs, hsum⟩ := hL D Db hD' hDb W
      rw [hsum]
      show (Finsupp.mapDomain ρ D) W = _
      rw [Finsupp.mapDomain, Finsupp.sum_apply]
      unfold Finsupp.sum
      classical
      have e1 : ∀ V, (Finsupp.single (ρ V) (D V)) W = if ρ V = W then D V else 0 := by
        intro V
        by_cases hV : ρ V = W
        · simp [hV]
        · simp [hV]
      rw [Finset.sum_congr rfl fun V _ => e1 V, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun V => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, hs, hiff]
    rw [hDD]
    exact ⟨_, hb0, hDb⟩
  refine ⟨QuotientAddGroup.map (PadicSections.B.Prin Om F) (PadicSections.B.Prin (IsLocalRing.ResidueField O) Fb) rD
    (fun D hD => AddSubgroup.mem_comap.2 (hP D hD)), fun V W hVW => ?_⟩
  unfold DivisorClass₂
  rw [QuotientAddGroup.map_mk]
  congr 1
  show Finsupp.mapDomain ρ (Finsupp.single V 1) = _
  rw [Finsupp.mapDomain_single, (hiff V W).1 hVW]

end K
end PadicSections

end
