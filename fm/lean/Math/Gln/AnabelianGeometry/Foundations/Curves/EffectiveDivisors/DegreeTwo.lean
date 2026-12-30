import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.RationalPoint
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.EffectiveRepresentative
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem DegreeTwoEffectiveDivisor.rationalPoint_of_pointField_le {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {L : IntermediateField K Ω} {V : C.CurvePlace₂}
    (h : C.ptF (k0 K k Ω) V ≤ L) : C.IsRationalPointOver L V := by
  refine (placeDivisorSecondStatement_holds p K k Ω hp hU C hC L V).2 fun f hf hfV => h ?_
  exact RationalPointLift.value_mem_pointField₂ (k0 K k Ω) V hf hfV

theorem DegreeTwoEffectiveDivisor.pair_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    {x y z w : C.CurvePlace₂} (h : C.pnt x + C.pnt y = C.pnt z + C.pnt w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  unfold Cv.pnt at h
  by_cases hxz : x = z
  · subst hxz
    left
    refine ⟨rfl, ?_⟩
    have h2 := add_left_cancel h
    exact Finsupp.single_left_injective one_ne_zero h2
  · have h1 := congrArg (fun D : C.Dv => D x) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [if_pos trivial, if_neg (Ne.symm hxz)] at h1
    by_cases hwx : w = x
    · subst hwx
      right
      refine ⟨rfl, ?_⟩
      have h3 : Finsupp.single y (1 : ℤ) = Finsupp.single z 1 := by
        have := h
        rw [add_comm (Finsupp.single z 1)] at this
        exact add_left_cancel this
      exact Finsupp.single_left_injective one_ne_zero h3
    · rw [if_neg hwx] at h1
      split_ifs at h1 <;> omega

theorem DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) : C.gs σ (C.pnt V) = C.pnt (C.gp σ V) := by
  show B.HDiv.push (C.lift σ) (Finsupp.single V 1) = _
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  rfl

theorem DegreeTwoEffectiveDivisor.gs_mem_principal {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {Y : C.Dv} (hY : Y ∈ B.Prin Ω C.F) :
    C.gs σ Y ∈ B.Prin Ω C.F := by
  have hY0 : Y ∈ B.DegreeZeroDivisors Ω C.F := by
    obtain ⟨f, hf, hD⟩ := hY
    exact (AddMonoidHom.mem_ker).2 (LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf hD)
  have hJ5 := JacobianConstruction.j5 p K k Ω hp hU C hC ⊥ Y Y hY0 hY0
  have hfl : C.fl Y = ⊥ := by
    have := (hJ5.2.1 Y hY).2
    exact this
  have h4 := (hJ5.2.2.2.1 σ).2 (fun c hc => by
    rw [hfl] at hc
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hc
    exact σ.commutes r)
  have := add_mem h4 hY
  simpa using this

theorem DegreeTwoEffectiveDivisor.deg2 {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {E : C.Dv} (h0 : 0 ≤ E) (h2 : E.deg = 2) :
    ∃ y z : C.CurvePlace₂, E = C.pnt y + C.pnt z := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hne : E ≠ 0 := by
    rintro rfl
    have h' : B.HDiv.deg (0 : C.Dv) = 0 := by show B.degHom Ω C.F 0 = 0; exact map_zero _
    have h'' : B.HDiv.deg (0 : C.Dv) = 2 := h2
    omega
  obtain ⟨y, hy⟩ : ∃ y, E y ≠ 0 := by
    by_contra h; push_neg at h; exact hne (Finsupp.ext h)
  have hy0 := Finsupp.le_def.1 h0 y
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hy0
  have hE'0 : 0 ≤ E - C.pnt y := by
    rw [Finsupp.le_def]
    intro V
    have hV0 := Finsupp.le_def.1 h0 V
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hV0
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Cv.pnt,
      Finsupp.single_apply]
    split_ifs with hyV
    · subst hyV; omega
    · omega
  have hE'1 : (E - C.pnt y).deg = 1 := by
    show B.HDiv.deg (E - C.pnt y) = 1
    rw [PointDivisorDegreeEll.deg_sub, PointDivisorDegreeEll.deg_pointDivisor hU hC]
    have : B.HDiv.deg E = 2 := h2
    omega
  obtain ⟨z, hz⟩ := DegreeTwoDivisors.eff1 hC.1 hE'0 hE'1
  exact ⟨y, z, eq_add_of_sub_eq' hz⟩

end PadicSections.G.Mv
