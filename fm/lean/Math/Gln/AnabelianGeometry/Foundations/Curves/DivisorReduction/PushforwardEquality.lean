import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DegreeZero

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem isUnitDenominatorQuotient_of_mem_lsp (H : IsReductionSetting k p C s u rd rp) {P y : C.CurvePlace₂} {N : ℕ} (a : u)
    (haL : (a : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single P 1)) :
    IsUnitDenominatorQuotient rd P y (a : C.F) := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  have hD0 : (0 : C.Dv) ≤ (N : ℤ) • Finsupp.single P 1 := by
    intro W; simp only [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_mul]; split_ifs <;> omega
  refine ⟨N, a, 1, haL, ?_, ?_, ?_, by simp⟩
  · simpa using C.algebraMap_mem_riemannRochSpace_of_nonneg hF hD0 1
  · rw [map_one]; exact one_mem _
  · rw [map_one, C.placeValue_one_eq_one hF hΩ]; exact one_ne_zero

theorem mapDomain_nonneg_of_nonneg_off_fixed_place (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {P y : C.CurvePlace₂}
    (hfix : rp P = P) (hyP : y ≠ P) {D : C.Dv} (hD : ∀ V, V ≠ P → 0 ≤ D V) :
    0 ≤ Finsupp.mapDomain rp D y := by
  haveI := hΩ
  rw [mapDomain_divisor_apply_eq_sum_filter]
  refine Finset.sum_nonneg fun x hx => hD x ?_
  intro h
  apply hyP
  rw [← (Finset.mem_filter.1 hx).2, h, hfix]

theorem divisor_reduction_eq_mapDomain (H : IsReductionSetting k p C s u rd rp) {Q : C.CurvePlace₂} (hQ : Q ≠ C.inf)
    (hQpt : C.IsRationalPointOver (k0 K k Ω) Q) {N : ℕ} (a : u) (ha0 : rd a ≠ 0)
    (haL : (a : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single C.inf 1)) {Da Dra : C.Dv}
    (hDa : B.IsDivOf Ω C.F (a : C.F) Da) (hDra : B.IsDivOf Ω C.F (rd a) Dra) :
    Dra = Finsupp.mapDomain rp Da := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hEBi := hasRationalBases_infinity H
  have hfixI := reduction_place_eq_of_hasRationalBasesOfPoleSpaces H hEBi
  have hEBQ := hasRationalBases_of_rational_point H hQpt
  have hfixQ := reduction_place_eq_of_hasRationalBasesOfPoleSpaces H hEBQ
  have haF0 : (a : C.F) ≠ 0 := fun h => ha0 (by rw [show a = 0 from Subtype.ext h, map_zero])
  have hLa := (mem_riemannRochSpace_iff_neg_le_div hF hDa _).1 haL
  have hregA : ∀ V, V ≠ C.inf → 0 ≤ Da V := fun V hV => by
    have := hLa V; simpa [Finsupp.single_apply, Ne.symm hV] using this
  have hDai : -(N : ℤ) ≤ Da C.inf := by have := hLa C.inf; simpa using this
  have hge : ∀ y, Finsupp.mapDomain rp Da y ≤ Dra y := by
    intro y
    by_cases hy : y = C.inf
    · subst hy
      have hyQ : rp C.inf ≠ Q := by rw [hfixI]; exact Ne.symm hQ
      obtain ⟨τ, hτ0, Dτ, Dτ', hD, hD', hx1, hx0, hy1, hA, -⟩ :=
        exists_parameter_isUnitDenominatorQuotient_mul_inv H hfixQ hEBQ (x := C.inf) hyQ
      rw [hfixI] at hy1 hx0
      let h : u := a * τ ^ N
      have hDh : B.IsDivOf Ω C.F (h : C.F) (Da + N • Dτ) := by
        show B.IsDivOf Ω C.F ((a : C.F) * (τ : C.F) ^ N) _
        exact PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDa (isDivOf_pow_nsmul₈ hD N)
      have hrh : rd h = rd a * rd τ ^ N := by
        show rd (a * τ ^ N) = _; rw [map_mul, map_pow]
      have hrh0 : rd h ≠ 0 := by rw [hrh]; exact mul_ne_zero ha0 (pow_ne_zero _ hτ0)
      have hDrh : B.IsDivOf Ω C.F (rd h) (Dra + N • Dτ') := by
        rw [hrh]; exact PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDra (isDivOf_pow_nsmul₈ hD' N)
      have hhnn : ∀ V, V ≠ Q → 0 ≤ (Da + N • Dτ) V := by
        intro V hV
        simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
        by_cases hVi : V = C.inf
        · subst hVi; rw [hx1]; omega
        · have h1 := hregA V hVi
          have h2 := hA V hV
          positivity
      set N' : ℕ := (-(Da + N • Dτ) Q).toNat with hN'
      have hhL : (h : C.F) ∈ B.LSp ((N' : ℤ) • Finsupp.single Q 1) := by
        rw [mem_riemannRochSpace_iff_neg_le_div hF hDh]
        intro V
        by_cases hVQ : V = Q
        · subst hVQ; simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          rw [hN']; omega
        · simp only [Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hVQ), smul_zero,
            neg_zero]
          exact hhnn V hVQ
      have hT := isUnitDenominatorQuotient_of_mem_lsp H (y := C.inf) h hhL
      have hm0 := mapDomain_nonneg_of_nonneg_off_fixed_place hF hΩ hfixQ (Ne.symm hQ) hhnn
      have hz := mapDomain_divisor_le_divisor_reduction H hfixQ hEBQ (Ne.symm hQ) _ h hT hrh0 _ _ hDh hDrh
        (Int.toNat_of_nonneg hm0).symm
      rw [Int.toNat_of_nonneg hm0] at hz
      have hτmap : Finsupp.mapDomain rp Dτ C.inf = 1 := by
        rw [mapDomain_divisor_apply_eq_sum_filter, Finset.sum_eq_single C.inf]
        · exact hx1
        · intro x' hx' hne
          exact hx0 x' (Finset.mem_filter.1 hx').2 hne
        · intro hxn
          exfalso
          apply hxn
          exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by rw [hx1]; norm_num), hfixI⟩
      have hlin : Finsupp.mapDomain rp (N • Dτ) = N • Finsupp.mapDomain rp Dτ :=
        map_nsmul (Finsupp.mapDomain.addMonoidHom rp) N Dτ
      rw [Finsupp.mapDomain_add, hlin, Finsupp.add_apply, Finsupp.smul_apply, hτmap] at hz
      simp only [Finsupp.add_apply, Finsupp.smul_apply, hy1, nsmul_eq_mul, mul_one] at hz
      omega
    · have hm0 := mapDomain_nonneg_of_nonneg_off_fixed_place hF hΩ hfixI hy hregA
      have hT := isUnitDenominatorQuotient_of_mem_lsp H (y := y) a haL
      have hz := mapDomain_divisor_le_divisor_reduction H hfixI hEBi hy _ a hT ha0 _ _ hDa hDra (Int.toNat_of_nonneg hm0).symm
      rw [Int.toNat_of_nonneg hm0] at hz
      exact hz
  have hd1 := deg_principal_divisor_eq_zero hF ha0 hDra
  have hd2 : B.HDiv.deg (Finsupp.mapDomain rp Da) = 0 := by
    rw [deg_mapDomain_places hF, deg_principal_divisor_eq_zero hF haF0 hDa]
  have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₄ hF (D := Dra - Finsupp.mapDomain rp Da)
    (fun V => by simp only [Finsupp.sub_apply]; have := hge V; omega)
    (by rw [PadicSections.G.RiemannRochInterpolation.deg_sub, hd1, hd2]; simp)
  exact sub_eq_zero.1 hz

end

end PadicSections.G.ThetaVarieties
