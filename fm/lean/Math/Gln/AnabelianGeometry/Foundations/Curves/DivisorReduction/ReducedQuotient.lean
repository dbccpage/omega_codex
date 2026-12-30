import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ResidualZeros

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem isUnit_of_reduction_ne_zero_of_isReductionSetting (H : IsReductionSetting k p C s u rd rp) {a : u} (ha : rd a ≠ 0) : IsUnit a := by
  haveI := H.2.2.2.2.1.2.1
  exact isUnit_of_map_unit rd a (isUnit_iff_ne_zero.2 ha)

theorem gaussRing_red (H : IsReductionSetting k p C s u rd rp) {P x : C.CurvePlace₂} (hxP : x ≠ P)
    (hyP : rp x ≠ P) {N0 M : ℕ} (hN0 : 2 * (C.g : ℤ) < N0)
    {n0 : ℕ} (e0 : Fin n0 → C.F) (he0 : ∀ i, e0 i ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (hsp0 : Submodule.span Ω (Set.range e0) = B.LSp ((N0 : ℤ) • Finsupp.single P 1))
    {nM : ℕ} (eM : Fin nM → C.F) (heM : ∀ i, eM i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (heMi : LinearIndependent Ω eM)
    (hspM : Submodule.span Ω (Set.range eM) = B.LSp ((M : ℤ) • Finsupp.single P 1))
    {nN : ℕ} (eN : Fin nN → C.F) (heN : ∀ i, eN i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (heNi : LinearIndependent Ω eN)
    (hspN : Submodule.span Ω (Set.range eN) = B.LSp (((N0 + M : ℕ) : ℤ) • Finsupp.single P 1))
    (τ : u) (hτ0 : rd τ ≠ 0) {Dτ Dτ' : C.Dv} (hD : B.IsDivOf Ω C.F (τ : C.F) Dτ)
    (hD' : B.IsDivOf Ω C.F (rd τ) Dτ') (hA : ∀ V, V ≠ P → 0 ≤ Dτ V) (hx1 : 1 ≤ Dτ x)
    (hA' : ∀ V, V ≠ P → 0 ≤ Dτ' V) (hy1 : Dτ' (rp x) = 1) (hP0 : Dτ P < 0)
    (b : u) (hb : (b : C.F) ∈ B.LSp ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ x P))
    (hb0 : rd b ≠ 0) :
    rd b ∈ B.LSp ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ' (rp x) P) := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hg := H.2.2.1.2.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hZx : ∀ V, 0 ≤ C.ResidualZeroDivisor Dτ x P V := by
    intro V
    rw [C.residual_zero_divisor_apply Dτ hxP V]
    by_cases h1 : V = x
    · subst h1; simp [hxP]; omega
    · by_cases h2 : V = P
      · subst h2; simp [h1]
      · simp [h1, h2]; exact hA V h2
  have hbM : (b : C.F) ∈ B.LSp ((M : ℤ) • Finsupp.single P 1) :=
    riemannRochSpace_mono_of_isFunField hF (sub_le_self _ hZx) hb
  obtain ⟨hrbM, -⟩ := reduction_mem_span_and_value_specialises H eM heM heMi (hspM ▸ hbM) b.2
  rw [hspM] at hrbM
  obtain ⟨Drb, hDrb⟩ := hdiv _ hb0
  have hM := (mem_riemannRochSpace_iff_neg_le_div hF hDrb _).1 hrbM
  rw [mem_riemannRochSpace_iff_neg_le_div hF hDrb]
  intro V
  rw [Finsupp.sub_apply, C.residual_zero_divisor_apply Dτ' hyP.symm.symm V]
  have eM' := hM V
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at eM' ⊢
  by_cases hVP : V = P
  · subst hVP
    simp only [if_true, if_neg hyP.symm] at eM' ⊢
    omega
  have hVP' : ¬ P = V := fun h => hVP h.symm
  simp only [if_neg hVP', if_neg hVP] at eM' ⊢
  by_cases hVy : V = rp x
  · subst hVy; simp only [if_true]; rw [hy1]; omega
  simp only [if_neg hVy]
  by_cases hz : Dτ' V ≤ 0
  · omega
  push_neg at hz
  have hD0n : (0 : C.Dv) ≤ (N0 : ℤ) • Finsupp.single P 1 := by
    intro W; simp only [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_mul]; split_ifs <;> omega
  have hdeg0 : 2 * (C.g : ℤ) < B.HDiv.deg ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) := by
    rw [show ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) = Finsupp.single P (N0 : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], divisor_deg_single_of_isFunField hF]; exact hN0
  have hD0 : ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) V = 0 := by
    simp [Finsupp.single_apply, hVP']
  have hD0y : ((N0 : ℤ) • Finsupp.single P 1 : C.Dv) (rp x) = 0 := by
    simp [Finsupp.single_apply, Ne.symm hyP]
  obtain ⟨i, hi⟩ := C.exists_spanning_placeValue_ne_of_ne hF hΩ hg hD0n hdeg0 e0 hsp0 hD0 hD0y hVy
  have he''L : e0 i ∈ B.LSp ((N0 : ℤ) • Finsupp.single P 1) := hsp0 ▸ Submodule.subset_span ⟨i, rfl⟩
  have he''y : e0 i ∈ (rp x).1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hD0y he''L
  have he''V : e0 i ∈ V.1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hD0 he''L
  obtain ⟨he''x, hw, hρ⟩ := H.2.2.2.2.2 x (e0 i) (he0 i) he''y
  obtain ⟨heu, her⟩ := exists_mem_reduction_eq_self_of_rational H (he0 i)
  let a : u := ⟨e0 i, heu⟩ - ⟨_, (algebraMap_mem_iff_of_reductionSetting H _).2 hw⟩
  have hrda : rd a = e0 i - algebraMap Ω C.F (C.vl (rp x) (e0 i)) := by
    simp only [a, map_sub, her, reduction_algebraMap_const H _ hw, hρ]
  have haL : (a : C.F) ∈ B.LSp ((N0 : ℤ) • Finsupp.single P 1) :=
    sub_mem he''L (C.algebraMap_mem_riemannRochSpace_of_nonneg hF hD0n _)
  have hax : (a : C.F) ∈ x.1 := sub_mem he''x (x.2.1 _)
  have hav : C.vl x a = 0 := by
    apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x
    rw [map_zero, sub_zero]
    exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x he''x
  obtain ⟨uτ, huτ⟩ := isUnit_of_reduction_ne_zero_of_isReductionSetting H hτ0
  have hτF0 : (τ : C.F) ≠ 0 := fun h => hτ0 (by rw [show τ = 0 from Subtype.ext h, map_zero])
  let c : u := a * b * ((uτ⁻¹ : uˣ) : u)
  have hccoe : (c : C.F) = a * b * (τ : C.F)⁻¹ := by
    show (a : C.F) * b * (((uτ⁻¹ : uˣ) : u) : C.F) = _
    congr 1
    have h5 : ((uτ⁻¹ : uˣ) : u) * τ = 1 := by rw [← huτ]; exact uτ.inv_mul
    exact eq_inv_of_mul_eq_one_left (congr_arg Subtype.val h5)
  have hcL : (c : C.F) ∈ B.LSp (((N0 + M : ℕ) : ℤ) • Finsupp.single P 1) := by
    rw [hccoe]; exact C.mul_mul_inv_mem_riemannRochSpace hF hΩ hxP hD hτF0 hA hx1 hP0 haL hax hav hb
  obtain ⟨hrcL, -⟩ := reduction_mem_span_and_value_specialises H eN heN heNi (hspN ▸ hcL) c.2
  rw [hspN] at hrcL
  have hcτ : c * τ = a * b := by
    show a * b * ((uτ⁻¹ : uˣ) : u) * τ = a * b
    rw [mul_assoc, ← huτ, uτ.inv_mul, mul_one]
  have hrd2 : rd c * rd τ = rd a * rd b := by rw [← map_mul, ← map_mul, hcτ]
  have hvrda : C.vl V (rd a) = C.vl V (e0 i) - C.vl (rp x) (e0 i) := by
    apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V
    have e3 : e0 i - algebraMap Ω C.F (C.vl (rp x) (e0 i)) -
        algebraMap Ω C.F (C.vl V (e0 i) - C.vl (rp x) (e0 i)) =
        e0 i - algebraMap Ω C.F (C.vl V (e0 i)) := by rw [map_sub]; ring
    rw [hrda, e3]
    exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V he''V
  have hrdaV : rd a ∈ V.1 := by rw [hrda]; exact sub_mem he''V (V.2.1 _)
  have hrda0 : rd a ≠ 0 := by
    intro h0
    apply hi
    have := hvrda
    rw [h0, C.placeValue_zero hF hΩ V] at this
    exact (sub_eq_zero.1 this.symm)
  have hrc0 : rd c ≠ 0 := by
    intro h
    have h7 := hrd2
    rw [h, zero_mul] at h7
    exact mul_ne_zero hrda0 hb0 h7.symm
  obtain ⟨Drc, hDrc⟩ := hdiv _ hrc0
  obtain ⟨Dra, hDra⟩ := hdiv _ hrda0
  have hm1 := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDrc hD'
  have hm2 := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDra hDrb
  rw [← hrd2] at hm2
  have hsum := isDivOf_unique_of_isFunField₂ hF hm1 hm2
  have hcV := (mem_riemannRochSpace_iff_neg_le_div hF hDrc _).1 hrcL V
  have haV0 : Dra V = 0 := by
    have h1 := (mem_place_iff_nonneg_of_isDivOf₂ hF hDra V).1 hrdaV
    have h2 : ¬ V.1.valuation (rd a) < 1 := by
      intro hlt
      apply hi
      have h8 := C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V (a := 0) (by rw [map_zero, sub_zero]; exact hlt)
      rw [hvrda] at h8
      exact sub_eq_zero.1 h8
    have h3 := (valuation_lt_one_iff_pos_of_isDivOf hF hDra V).not.1 h2
    omega
  have h9 := congr_arg (fun D : C.Dv => D V) hsum
  simp only [Finsupp.add_apply] at h9
  simp only [Finsupp.smul_apply, Finsupp.single_apply, if_neg hVP', smul_zero, neg_zero] at hcV
  omega

end

end PadicSections.G.ThetaVarieties
