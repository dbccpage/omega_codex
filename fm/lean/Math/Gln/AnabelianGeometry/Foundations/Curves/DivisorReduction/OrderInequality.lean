import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ParameterExistence

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem mapDomain_divisor_le_divisor_reduction (H : IsReductionSetting k p C s u rd rp) {P : C.CurvePlace₂} (hPfix : rp P = P)
    (hEB : HasRationalBasesOfPoleSpaces k C P) {y : C.CurvePlace₂} (hyP : y ≠ P) :
    ∀ (m : ℕ) (c : u), IsUnitDenominatorQuotient rd P y (c : C.F) → rd c ≠ 0 → ∀ Dc Drc : C.Dv,
      B.IsDivOf Ω C.F (c : C.F) Dc → B.IsDivOf Ω C.F (rd c) Drc →
      Finsupp.mapDomain rp Dc y = m → (m : ℤ) ≤ Drc y := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c hcT hc0 Dc Drc hDc hDrc hm
  obtain ⟨cu, hcu, hry, exists_place_above₆⟩ := exists_reduction_mem_of_isUnitDenominatorQuotient H hyP hEB hcT
  have hcu' : cu = c := Subtype.ext hcu
  subst hcu'
  have hnn : ∀ x ∈ Dc.support.filter (fun i => rp i = y), 0 ≤ Dc x := fun x hx =>
    (mem_place_iff_nonneg_of_isDivOf₂ hF hDc x).1 ((exists_place_above₆ x (Finset.mem_filter.1 hx).2).1)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have := (mem_place_iff_nonneg_of_isDivOf₂ hF hDrc y).1 hry
    simpa using this
  have hsum : ∑ i ∈ Dc.support.filter (fun i => rp i = y), Dc i = (m : ℤ) := by
    rw [← mapDomain_divisor_apply_eq_sum_filter]; exact hm
  obtain ⟨x, hxS, hxpos⟩ : ∃ x ∈ Dc.support.filter (fun i => rp i = y), 0 < Dc x := by
    by_contra hall
    push_neg at hall
    have h6 : ∑ i ∈ Dc.support.filter (fun i => rp i = y), Dc i ≤ 0 :=
      Finset.sum_nonpos hall
    rw [hsum] at h6
    omega
  have hxy : rp x = y := (Finset.mem_filter.1 hxS).2
  have hcx := (exists_place_above₆ x hxy).1
  have hcv : C.vl x cu = 0 := by
    apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x
    rw [map_zero, sub_zero]
    exact (valuation_lt_one_iff_pos_of_isDivOf hF hDc x).2 hxpos
  subst hxy
  obtain ⟨τ, hτ0, Dτ, Dτ', hD, hD', hx1, hx0, hy1, hA, hdivT⟩ := exists_parameter_isUnitDenominatorQuotient_mul_inv H hPfix hEB hyP
  obtain ⟨uτ, huτ⟩ := isUnit_of_reduction_ne_zero_of_isReductionSetting H hτ0
  have h5 : ((uτ⁻¹ : uˣ) : u) * τ = 1 := by rw [← huτ]; exact uτ.inv_mul
  let c' : u := cu * ((uτ⁻¹ : uˣ) : u)
  have hc'coe : (c' : C.F) = cu * (τ : C.F)⁻¹ := by
    show (cu : C.F) * (((uτ⁻¹ : uˣ) : u) : C.F) = _
    congr 1
    exact eq_inv_of_mul_eq_one_left (congr_arg Subtype.val h5)
  have hrdi : rd ((uτ⁻¹ : uˣ) : u) = (rd τ)⁻¹ := by
    have := congr_arg rd h5
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have hrc' : rd c' = rd cu * (rd τ)⁻¹ := by
    show rd (cu * ((uτ⁻¹ : uˣ) : u)) = _
    rw [map_mul, hrdi]
  have hc'0 : rd c' ≠ 0 := by rw [hrc']; exact mul_ne_zero hc0 (inv_ne_zero hτ0)
  have hT' : IsUnitDenominatorQuotient rd P (rp x) (c' : C.F) := by
    rw [hc'coe]; exact hdivT _ hcT hcx hcv
  have hDc' : B.IsDivOf Ω C.F (c' : C.F) (Dc + -Dτ) := by
    rw [hc'coe]; exact PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDc (PadicSections.G.DivisorAutomorphismAction.isDivOf_inv hD)
  have hDrc' : B.IsDivOf Ω C.F (rd c') (Drc + -Dτ') := by
    rw [hrc']; exact PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDrc (PadicSections.G.DivisorAutomorphismAction.isDivOf_inv hD')
  have hτmap : Finsupp.mapDomain rp Dτ (rp x) = 1 := by
    rw [mapDomain_divisor_apply_eq_sum_filter, Finset.sum_eq_single x]
    · exact hx1
    · intro x' hx' hne
      exact hx0 x' (Finset.mem_filter.1 hx').2 hne
    · intro hxn
      exfalso
      apply hxn
      exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by rw [hx1]; norm_num), rfl⟩
  have hm' : Finsupp.mapDomain rp (Dc + -Dτ) (rp x) = ((m - 1 : ℕ) : ℤ) := by
    have hlin : Finsupp.mapDomain rp (-Dτ) = -Finsupp.mapDomain rp Dτ :=
      map_neg (Finsupp.mapDomain.addMonoidHom rp) Dτ
    rw [Finsupp.mapDomain_add, hlin, Finsupp.add_apply, Finsupp.neg_apply, hτmap, hm]
    omega
  have := ih (m - 1) (by omega) c' hT' hc'0 _ _ hDc' hDrc' hm'
  simp only [Finsupp.add_apply, Finsupp.neg_apply] at this
  omega

end

end PadicSections.G.ThetaVarieties
