import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisionByParameter

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem exists_parameter_sub_placeValue (H : IsReductionSetting k p C s u rd rp) {P x : C.CurvePlace₂} (hyP : rp x ≠ P) {N : ℕ}
    {e : C.F} (he : e ∈ C.FunctionSubfieldOver (k0 K k Ω)) (heL : e ∈ B.LSp ((N : ℤ) • Finsupp.single P 1)) :
    IsUnitDenominatorQuotient rd P (rp x) (e - algebraMap Ω C.F (C.vl x e)) ∧
      e - algebraMap Ω C.F (C.vl x e) ∈ x.1 ∧ C.vl x (e - algebraMap Ω C.F (C.vl x e)) = 0 ∧
      e ∈ x.1 := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hD0 : (0 : C.Dv) ≤ (N : ℤ) • Finsupp.single P 1 := by
    intro W; simp only [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_mul]; split_ifs <;> omega
  have hDy : ((N : ℤ) • Finsupp.single P 1 : C.Dv) (rp x) = 0 := by
    simp [Finsupp.single_apply, Ne.symm hyP]
  have hey : e ∈ (rp x).1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hDy heL
  obtain ⟨hex, hw, -⟩ := H.2.2.2.2.2 x e he hey
  obtain ⟨heu, -⟩ := exists_mem_reduction_eq_self_of_rational H he
  let a : u := ⟨e, heu⟩ - ⟨_, (algebraMap_mem_iff_of_reductionSetting H _).2 hw⟩
  have hv0 : C.vl x (e - algebraMap Ω C.F (C.vl x e)) = 0 := by
    apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x
    rw [map_zero, sub_zero]
    exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x hex
  refine ⟨⟨N, a, 1, sub_mem heL (C.algebraMap_mem_riemannRochSpace_of_nonneg hF hD0 _), ?_, ?_, ?_, ?_⟩,
    sub_mem hex (x.2.1 _), hv0, hex⟩
  · exact C.algebraMap_mem_riemannRochSpace_of_nonneg hF hD0 1 |> (by simpa using ·)
  · rw [map_one]; exact one_mem _
  · rw [map_one, C.placeValue_one_eq_one hF hΩ]; exact one_ne_zero
  · show e - algebraMap Ω C.F (C.vl x e) = (e - algebraMap Ω C.F (C.vl x e)) * ((1 : u) : C.F)⁻¹
    simp

theorem exists_parameter_isUnitDenominatorQuotient_mul_inv (H : IsReductionSetting k p C s u rd rp) {P : C.CurvePlace₂} (hPfix : rp P = P)
    (hEB : HasRationalBasesOfPoleSpaces k C P) {x : C.CurvePlace₂} (hyP : rp x ≠ P) :
    ∃ τ : u, rd τ ≠ 0 ∧ ∃ Dτ Dτ' : C.Dv, B.IsDivOf Ω C.F (τ : C.F) Dτ ∧
      B.IsDivOf Ω C.F (rd τ) Dτ' ∧ Dτ x = 1 ∧ (∀ x', rp x' = rp x → x' ≠ x → Dτ x' = 0) ∧
      Dτ' (rp x) = 1 ∧ (∀ V, V ≠ P → 0 ≤ Dτ V) ∧
      ∀ c, IsUnitDenominatorQuotient rd P (rp x) c → c ∈ x.1 → C.vl x c = 0 →
        IsUnitDenominatorQuotient rd P (rp x) (c * (τ : C.F)⁻¹) := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hg := H.2.2.1.2.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hxP : x ≠ P := fun h => hyP (by rw [h, hPfix])
  set N0 : ℕ := 2 * C.g + 1 with hyp217
  have hN0 : 2 * (C.g : ℤ) < N0 := by rw [hyp217]; push_cast; omega
  set M : ℕ := N0 + 2 * C.g + 1 with hMdef
  obtain ⟨n0, e0, he0, hei0, hsp0⟩ := hEB N0
  obtain ⟨nM, eM, heM, heMi, hspM⟩ := hEB M
  obtain ⟨nN, eN, heN, heNi, hspN⟩ := hEB (N0 + M)
  obtain ⟨τ, hτ0, hτL, hτx, hτv, hr1, hr2, hc⟩ := exists_parameter_reduction_simple_zero H hN0 e0 he0 hsp0 hyP
  have hτF0 : (τ : C.F) ≠ 0 := fun h => hτ0 (by rw [show τ = 0 from Subtype.ext h, map_zero])
  obtain ⟨Dτ, hD⟩ := hdiv _ hτF0
  obtain ⟨Dτ', hD'⟩ := hdiv _ hτ0
  obtain ⟨hA, hx1, hA', hy1, hP0, hPP⟩ :=
    C.parameter_divisor_order_bounds hF hΩ hyP hτF0 hτL hτx hτv hr1 hr2 hc hD hD'
  obtain ⟨b, hbU, hby, hbv⟩ := reduction_divisor_of_nonvanishing_function H hxP hyP hN0 (le_refl M) e0 he0 hsp0 eM heM heMi hspM
    eN heN heNi hspN τ hτ0 hτL hD hD' hA hx1 hA' hy1 hP0 hPP
  have hdivT : ∀ c, IsUnitDenominatorQuotient rd P (rp x) c → c ∈ x.1 → C.vl x c = 0 →
      IsUnitDenominatorQuotient rd P (rp x) (c * (τ : C.F)⁻¹) := fun c hc hcx hcv =>
    isUnitDenominatorQuotient_mul_inv_parameter H hxP hyP hEB τ hτ0 hD hA hx1 hP0 b hbU hby hbv hc hcx hcv
  have hD0n : (0 : C.Dv) ≤ (N0 : ℤ) • Finsupp.single P 1 := by
    intro W; simp only [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_mul]; split_ifs <;> omega
  have hdeg0 : 2 * (C.g : ℤ) < B.HDiv.deg ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) := by
    rw [show ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) = Finsupp.single P (N0 : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], divisor_deg_single_of_isFunField hF]; exact hN0
  have hDV : ∀ V, V ≠ P → ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) V = 0 := fun V hV => by
    simp [Finsupp.single_apply, Ne.symm hV]
  have he0L : ∀ i, e0 i ∈ B.LSp ((N0 : ℤ) • Finsupp.single P 1) := fun i =>
    hsp0 ▸ Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ i, ∀ x', rp x' = rp x →
      (e0 i - algebraMap Ω C.F (C.vl x (e0 i))) * (τ : C.F)⁻¹ ∈ x'.1 := by
    intro i x' hx'
    obtain ⟨hT, hcx, hcv, -⟩ := exists_parameter_sub_placeValue H hyP (he0 i) (he0L i)
    obtain ⟨cu, hcu, -, exists_place_above₆⟩ := exists_reduction_mem_of_isUnitDenominatorQuotient H hyP hEB (hdivT _ hT hcx hcv)
    exact (exists_place_above₆ x' hx').1
  refine ⟨τ, hτ0, Dτ, Dτ', hD, hD', ?_, ?_, hy1, hA, hdivT⟩
  · obtain ⟨i, hi1, hi2⟩ := C.exists_sub_placeValue_simple_zero hF hΩ hg hD0n hdeg0 e0 hsp0 (hDV x hxP)
    have hc0 : e0 i - algebraMap Ω C.F (C.vl x (e0 i)) ≠ 0 := by
      intro h; apply hi2; rw [h]; exact zero_mem _
    obtain ⟨Dc, hDc⟩ := hdiv _ hc0
    have h1 := (mem_riemannRochSpace_iff_neg_le_div hF hDc _).1 hi1 x
    have h2 := (mem_riemannRochSpace_iff_neg_le_div hF hDc _).not.1 hi2
    push_neg at h2
    obtain ⟨V, hV⟩ := h2
    have h3 := (mem_riemannRochSpace_iff_neg_le_div hF hDc _).1 hi1 V
    simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hxP), hDV x hxP] at h1
    have hDcx : Dc x ≤ 1 := by
      by_cases hVx : V = x
      · subst hVx
        simp only [Finsupp.sub_apply, Finsupp.single_apply, if_true, hDV V hxP] at hV
        omega
      · simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVx)] at hV h3
        omega
    have hreg := key i x rfl
    have hDq := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDc (PadicSections.G.DivisorAutomorphismAction.isDivOf_inv hD)
    have := (mem_place_iff_nonneg_of_isDivOf₂ hF hDq x).1 hreg
    simp only [Finsupp.add_apply, Finsupp.neg_apply] at this
    omega
  · intro x' hx' hne
    have hx'P : x' ≠ P := fun h => hyP (by rw [← hx', h, hPfix])
    obtain ⟨i, hi⟩ := C.exists_spanning_placeValue_ne_of_ne hF hΩ hg hD0n hdeg0 e0 hsp0 (hDV x hxP) (hDV x' hx'P)
      (Ne.symm hne)
    have hc0 : e0 i - algebraMap Ω C.F (C.vl x (e0 i)) ≠ 0 := by
      intro h
      apply hi
      have := congr_arg (C.vl x') h
      rw [C.placeValue_zero hF hΩ] at this
      have hex' : e0 i ∈ x'.1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ (hDV x' hx'P) (he0L i)
      have e1 : C.vl x' (e0 i - algebraMap Ω C.F (C.vl x (e0 i))) =
          C.vl x' (e0 i) - C.vl x (e0 i) := by
        apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x'
        have e2 : e0 i - algebraMap Ω C.F (C.vl x (e0 i)) -
            algebraMap Ω C.F (C.vl x' (e0 i) - C.vl x (e0 i)) =
            e0 i - algebraMap Ω C.F (C.vl x' (e0 i)) := by rw [map_sub]; ring
        rw [e2]; exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x' hex'
      rw [e1] at this
      exact (sub_eq_zero.1 this).symm
    obtain ⟨Dc, hDc⟩ := hdiv _ hc0
    have hex' : e0 i ∈ x'.1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ (hDV x' hx'P) (he0L i)
    have hcx' : e0 i - algebraMap Ω C.F (C.vl x (e0 i)) ∈ x'.1 := sub_mem hex' (x'.2.1 _)
    have hDc0 : Dc x' = 0 := by
      have h1 := (mem_place_iff_nonneg_of_isDivOf₂ hF hDc x').1 hcx'
      have h2 : ¬ x'.1.valuation (e0 i - algebraMap Ω C.F (C.vl x (e0 i))) < 1 := by
        intro hlt
        apply hi
        have h8 := C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x' (a := 0) (by rw [map_zero, sub_zero]; exact hlt)
        have e1 : C.vl x' (e0 i - algebraMap Ω C.F (C.vl x (e0 i))) =
            C.vl x' (e0 i) - C.vl x (e0 i) := by
          apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x'
          have e2 : e0 i - algebraMap Ω C.F (C.vl x (e0 i)) -
              algebraMap Ω C.F (C.vl x' (e0 i) - C.vl x (e0 i)) =
              e0 i - algebraMap Ω C.F (C.vl x' (e0 i)) := by rw [map_sub]; ring
          rw [e2]; exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x' hex'
        rw [e1] at h8
        exact (sub_eq_zero.1 h8).symm
      have h3 := (valuation_lt_one_iff_pos_of_isDivOf hF hDc x').not.1 h2
      omega
    have hreg := key i x' hx'
    have hDq := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDc (PadicSections.G.DivisorAutomorphismAction.isDivOf_inv hD)
    have h4 := (mem_place_iff_nonneg_of_isDivOf₂ hF hDq x').1 hreg
    simp only [Finsupp.add_apply, Finsupp.neg_apply] at h4
    have h5 := hA x' hx'P
    omega

end

end PadicSections.G.ThetaVarieties
