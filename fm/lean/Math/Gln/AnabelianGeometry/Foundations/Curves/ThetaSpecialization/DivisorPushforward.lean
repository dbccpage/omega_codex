import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.CoefficientsAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section SpL
variable {Ω : Type} [Field Ω] (s : Sp Ω)

theorem specializesTo_unique {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨ha, rfl⟩ := h; obtain ⟨ha', rfl⟩ := h'; rfl

theorem specializesTo_mul₃ {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h; obtain ⟨ha', rfl⟩ := h'
  exact ⟨s.w.mul_mem _ _ ha ha', by rw [← map_mul]; rfl⟩

theorem specializesTo_zero : s.SpecializesTo₂ 0 0 := ⟨s.w.zero_mem, map_zero s.ρ⟩

theorem specializesTo_one : s.SpecializesTo₂ 1 1 := ⟨s.w.one_mem, map_one s.ρ⟩

theorem ne_zero_of_specializesTo {a b : Ω} (h : s.SpecializesTo₂ a b) (hb : b ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hb (specializesTo_unique s h (specializesTo_zero s))

theorem specializesTo_inv {a b : Ω} (h : s.SpecializesTo₂ a b) (hb : b ≠ 0) : s.SpecializesTo₂ a⁻¹ b⁻¹ := by
  obtain ⟨ha, rfl⟩ := h
  have hl := s.loc
  set x : s.w := ⟨a, ha⟩ with hx
  have hu : IsUnit x := isUnit_of_map_unit s.ρ x (Ne.isUnit hb)
  have hy : x * ((hu.unit⁻¹ : s.wˣ) : s.w) = 1 := hu.mul_val_inv
  have hy' : a * (((hu.unit⁻¹ : s.wˣ) : s.w) : Ω) = 1 := by
    exact congrArg Subtype.val hy
  have e1 : (((hu.unit⁻¹ : s.wˣ) : s.w) : Ω) = a⁻¹ := eq_inv_of_mul_eq_one_right hy'
  have key : s.ρ ((hu.unit⁻¹ : s.wˣ) : s.w) = (s.ρ x)⁻¹ := by
    have := map_mul s.ρ x ((hu.unit⁻¹ : s.wˣ) : s.w)
    rw [hy, map_one] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  refine ⟨e1 ▸ ((hu.unit⁻¹ : s.wˣ) : s.w).2, ?_⟩
  convert key using 2
  exact Subtype.ext e1.symm

theorem specializesTo_div {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') (hb : b' ≠ 0) :
    s.SpecializesTo₂ (a / a') (b / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact specializesTo_mul₃ s h (specializesTo_inv s h' hb)

end SpL

section Md
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem mapDomain_sub_pnt (rp : C.CurvePlace₂ → C.CurvePlace₂) (Z : C.Dv) (x : C.CurvePlace₂) :
    Finsupp.mapDomain rp (Z - C.pnt x) = Finsupp.mapDomain rp Z - C.pnt (rp x) := by
  rw [Finsupp.mapDomain_sub]
  unfold Cv.pnt
  rw [Finsupp.mapDomain_single]

theorem mapDomain_add_pnt (rp : C.CurvePlace₂ → C.CurvePlace₂) (Z : C.Dv) (x : C.CurvePlace₂) :
    Finsupp.mapDomain rp (Z + C.pnt x) = Finsupp.mapDomain rp Z + C.pnt (rp x) := by
  rw [Finsupp.mapDomain_add]
  unfold Cv.pnt
  rw [Finsupp.mapDomain_single]

theorem mapDomain_divisor_eq_self (rp : C.CurvePlace₂ → C.CurvePlace₂) (D : C.Dv) (h : ∀ V ∈ D.support, rp V = V) :
    Finsupp.mapDomain rp D = D := by
  rw [Finsupp.mapDomain_congr (g := id) h, Finsupp.mapDomain_id]

end Md

end PadicSections.G.ThetaVarieties
