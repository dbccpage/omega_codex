import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.ValuationCongruences
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.Charts
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.KernelPoints.Statement

noncomputable section

open Polynomial

namespace PadicSections
namespace H

universe u

open PadicSections.K

section
variable {Om : Type u} [Field Om] {O : ValuationSubring Om}

theorem GExDel_lt {a a' : O} (h : IsLocalRing.residue O a = IsLocalRing.residue O a') :
    O.valuation ((a : Om) - a') < 1 := by
  have h0 : IsLocalRing.residue O (a - a') = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  have := (ValuationSubring.valuation_lt_one_iff O (a - a')).1 h0
  simpa using this

theorem GExDel_norm {fO : O[X]} {g : ℕ} {F Fb : Type u} [Field F] [Algebra Om F] [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb]
    {C : KCurve Om F (fO.map (algebraMap O Om))}
    {Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))}
    {V : PadicSections.B.HPlace Om F} {W : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb}
    (h : KRedPt C Cb g V W) :
    (∃ a b : O, C.IsFirstChartPoint V a b ∧ Cb.IsFirstChartPoint W (IsLocalRing.residue O a) (IsLocalRing.residue O b)) ∨
    (∃ u w : O, C.IsSecondChartPoint g V u w ∧
      Cb.IsSecondChartPoint g W (IsLocalRing.residue O u) (IsLocalRing.residue O w) ∧
      IsLocalRing.residue O u = 0) := by
  rcases h with h | ⟨u, w, h1, h2⟩
  · exact Or.inl h
  by_cases hu : IsLocalRing.residue O u = 0
  · exact Or.inr ⟨u, w, h1, h2, hu⟩
  left
  obtain ⟨v, hv⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit u).1 hu
  have hvu : (↑v⁻¹ : O) * u = 1 := by rw [← hv]; exact Units.inv_mul v
  have hu0 : (u : Om) ≠ 0 := by
    intro h0
    have : u = 0 := Subtype.ext h0
    exact hu (by rw [this, map_zero])
  have ea : ((↑v⁻¹ : O) : Om) = (u : Om)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have := congrArg (fun z : O => (z : Om)) hvu
    simpa using this
  have eb : ((w * (↑v⁻¹ : O) ^ (g + 1) : O) : Om) = (w : Om) * (u : Om)⁻¹ ^ (g + 1) := by
    push_cast; rw [ea]
  have ea' : IsLocalRing.residue O (↑v⁻¹ : O) = (IsLocalRing.residue O u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, hvu, map_one]
  have eb' : IsLocalRing.residue O (w * (↑v⁻¹ : O) ^ (g + 1)) =
      IsLocalRing.residue O w * (IsLocalRing.residue O u)⁻¹ ^ (g + 1) := by
    rw [map_mul, map_pow, ea']
  refine ⟨(↑v⁻¹ : O), w * (↑v⁻¹ : O) ^ (g + 1), ?_, ?_⟩
  · rw [ea, eb]; exact PadicSections.J.affineChart_of_secondChart C g V hu0 h1
  · rw [ea', eb']; exact PadicSections.J.affineChart_of_secondChart Cb g W hu h2

end

theorem S1ExistSDel_holds : PadicSections.J.S1ExistSDel.{u} := by
  intro Om _ O fO g F Fb _ _ _ _ C Cb P R W hP hR
  rcases GExDel_norm hP with ⟨a, b, hPa, hWa⟩ | ⟨u, w, hPu, hWu, hu⟩ <;>
    rcases GExDel_norm hR with ⟨a', b', hRa, hWa'⟩ | ⟨u', w', hRu, hWu', hu'⟩
  · have e1 := PadicSections.J.const_eq_of_valuation_sub_lt_one₂ W hWa.1 hWa'.1
    have e2 := PadicSections.J.const_eq_of_valuation_sub_lt_one₂ W hWa.2 hWa'.2
    by_cases hb : IsLocalRing.residue O b = 0
    · exact ⟨(b : Om) - b', Or.inl ⟨a, b, a', b', hPa, hRa, e1, e2, Or.inr ⟨hb, rfl⟩⟩,
        GExDel_lt e2⟩
    · exact ⟨(a : Om) - a', Or.inl ⟨a, b, a', b', hPa, hRa, e1, e2, Or.inl ⟨hb, rfl⟩⟩,
        GExDel_lt e1⟩
  · rw [hu'] at hWu'
    exact (PadicSections.J.not_secondChart_zero_of_affineChart Cb g W hWa hWu').elim
  · rw [hu] at hWu
    exact (PadicSections.J.not_secondChart_zero_of_affineChart Cb g W hWa' hWu).elim
  · have e2 := PadicSections.J.const_eq_of_valuation_sub_lt_one₂ W hWu.2 hWu'.2
    by_cases hw : IsLocalRing.residue O w = 0
    · exact ⟨(w : Om) - w', Or.inr ⟨u, w, u', w', hPu, hRu, hu, hu', e2, Or.inr ⟨hw, rfl⟩⟩,
        GExDel_lt e2⟩
    · exact ⟨(u : Om) - u', Or.inr ⟨u, w, u', w', hPu, hRu, hu, hu', e2, Or.inl ⟨hw, rfl⟩⟩,
        GExDel_lt (hu.trans hu'.symm)⟩

end H
end PadicSections

end
