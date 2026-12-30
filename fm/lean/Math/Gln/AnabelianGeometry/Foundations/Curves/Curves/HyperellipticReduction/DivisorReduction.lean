import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.DivisorReductionEquality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.DivisorReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.OrdersFromDivisors

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem divisorOfReductionEqReducedDivisor_of (hLoc : ReducedOrderSumInequality.{u}) (hU : PlaceReductionUnique₂.{u}) (hInd : OneAndYLinearIndependent.{u})
    (hDiv : HyperellipticDivisorExistsUnique.{u}) (hD0 : HyperellipticPrincipalDegreeZero.{u}) : DivisorOfReductionEqReducedDivisor.{u} := by
  intro Om _ _ O fO g F _ _ Fb _ _ C Cb hgood h p q r hr hpq hh
  classical
  have := residueFieldIsAlgClosed_holds₂ Om O
  obtain ⟨hsm, hsmb⟩ := goodReductionSmooth_holds Om O fO g hgood
  have hr' : ∃ i, IsUnit (r.coeff i) ∨ IsUnit ((0 : O[X]).coeff i) :=
    let ⟨i, hi⟩ := hr; ⟨i, Or.inl hi⟩
  have hG := aeval_add_mul_y_ne_zero_of_isUnit_coeff (algebraMap O Om) _ g C hsm hInd p q hpq
  have hR := aeval_add_mul_y_ne_zero_of_isUnit_coeff (algebraMap O Om) _ g C hsm hInd r 0 hr'
  have hGb := aeval_add_mul_y_ne_zero_of_isUnit_coeff (IsLocalRing.residue O) _ g Cb hsmb hInd p q hpq
  have hRb := aeval_add_mul_y_ne_zero_of_isUnit_coeff (IsLocalRing.residue O) _ g Cb hsmb hInd r 0 hr'
  have z1 : aeval C.x ((0 : O[X]).map (algebraMap O Om)) * C.y = 0 := by simp
  have z2 : aeval Cb.x ((0 : O[X]).map (IsLocalRing.residue O)) * Cb.y = 0 := by simp
  rw [z1, add_zero] at hR
  rw [z2, add_zero] at hRb
  intro hb
  have hbe : hb = (aeval Cb.x (p.map (IsLocalRing.residue O)) +
      aeval Cb.x (q.map (IsLocalRing.residue O)) * Cb.y) *
      (aeval Cb.x (r.map (IsLocalRing.residue O)))⁻¹ := div_eq_mul_inv _ _
  have hb0 : hb ≠ 0 := by rw [hbe]; exact mul_ne_zero hGb (inv_ne_zero hRb)
  refine ⟨hb0, ?_⟩
  intro D Db hD hDb W
  have hhe : h = (aeval C.x (p.map (algebraMap O Om)) + aeval C.x (q.map (algebraMap O Om)) * C.y) *
      (aeval C.x (r.map (algebraMap O Om)))⁻¹ := by
    rw [← hh, mul_assoc, mul_inv_cancel₀ hR, mul_one]
  have hh0 : h ≠ 0 := by rw [hhe]; exact mul_ne_zero hG (inv_ne_zero hR)
  obtain ⟨⟨DG, hDG⟩, -⟩ := hDiv Om F _ g C hsm _ hG
  obtain ⟨⟨DR, hDR⟩, -⟩ := hDiv Om F _ g C hsm _ hR
  obtain ⟨⟨DGb, hDGb⟩, -⟩ := hDiv _ Fb _ g Cb hsmb _ hGb
  obtain ⟨⟨DRb, hDRb⟩, -⟩ := hDiv _ Fb _ g Cb hsmb _ hRb
  have eD : D = DG + -DR := (hDiv Om F _ g C hsm h hh0).2 D _ hD
    (hhe ▸ isDivOf_mul₁₄ hDG (isDivOf_inv₁₆ hDR))
  have eDb : Db = DGb + -DRb := (hDiv _ Fb _ g Cb hsmb hb hb0).2 Db _ hDb
    (hbe ▸ isDivOf_mul₁₄ hDGb (isDivOf_inv₁₆ hDRb))
  have hDR' : PadicSections.B.IsDivOf Om F (aeval C.x (r.map (algebraMap O Om)) +
      aeval C.x ((0 : O[X]).map (algebraMap O Om)) * C.y) DR := by rw [z1, add_zero]; exact hDR
  have hDRb' : PadicSections.B.IsDivOf (IsLocalRing.ResidueField O) Fb (aeval Cb.x (r.map (IsLocalRing.residue O)) +
      aeval Cb.x ((0 : O[X]).map (IsLocalRing.residue O)) * Cb.y) DRb := by rw [z2, add_zero]; exact hDRb
  let T := (D.support ∪ DG.support ∪ DR.support).filter (fun V => KRedPt C Cb g V W)
  have hT1 : ∀ V ∈ T, KRedPt C Cb g V W := fun V hV => (Finset.mem_filter.1 hV).2
  have eG := divisor_reduction_eq_of_gaussNorm_one hLoc hU Om O fO g F Fb C Cb hgood p q hpq DG DGb hDG hDGb
    (hD0 Om F _ g C hsm _ DG hG hDG) (hD0 _ Fb _ g Cb hsmb _ DGb hGb hDGb) W T hT1
    (fun V hV hr => Finset.mem_filter.2 ⟨by simp [hV], hr⟩)
  have eR := divisor_reduction_eq_of_gaussNorm_one hLoc hU Om O fO g F Fb C Cb hgood r 0 hr' DR DRb hDR' hDRb'
    (hD0 Om F _ g C hsm _ DR hR hDR) (hD0 _ Fb _ g Cb hsmb _ DRb hRb hDRb) W T hT1
    (fun V hV hr => Finset.mem_filter.2 ⟨by simp [hV], hr⟩)
  refine ⟨D.support.filter (fun V => KRedPt C Cb g V W), fun V => Finset.mem_filter, ?_⟩
  have esub : ∑ V ∈ D.support.filter (fun V => KRedPt C Cb g V W), D V = ∑ V ∈ T, D V := by
    apply Finset.sum_subset
    · intro V hV
      rw [Finset.mem_filter] at hV
      exact Finset.mem_filter.2 ⟨by simp [hV.1], hV.2⟩
    · intro V hV hV'
      by_contra hne
      exact hV' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hT1 V hV⟩)
  rw [esub, eDb, Finsupp.add_apply, Finsupp.neg_apply, ← eG, ← eR, eD]
  simp only [Finsupp.add_apply, Finsupp.neg_apply]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

end K
end PadicSections

end
