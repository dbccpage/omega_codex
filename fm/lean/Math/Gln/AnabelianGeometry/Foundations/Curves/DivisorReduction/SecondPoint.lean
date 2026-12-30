import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.SpecializationExists

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem existsFiniteRationalPoint_holds : ExistsFiniteRationalPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  obtain ⟨s, hsOv, hsk⟩ := exists_specialization_residues_mem_base hU
  obtain ⟨u, rd, hR⟩ := existsGaussReductionRing_holds p K k Ω hp hU C hC s hsOv
  choose rp hrp using everyPlaceHasReduction_holds p K k Ω hp hU C hC s hsOv
  have H : IsReductionSetting k p C s u rd rp := ⟨hp, hU, hC, hsOv, hR, hrp⟩
  have hF : B.IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  haveI := hΩ
  have hg := hC.2.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hEBi := hasRationalBases_infinity H
  obtain ⟨n, e, he, hei, hsp⟩ := hEBi (2 * C.g + 1)
  have hD : ∀ V, V ≠ C.inf → (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv) V = 0 :=
    fun V hV => by simp [Finsupp.single_apply, Ne.symm hV]
  have heL : ∀ i, e i ∈ B.LSp (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv) :=
    fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hdd : B.HDiv.deg (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv) =
      ((2 * C.g + 1 : ℕ) : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_of_isFunField hF]
  have hex : ∃ i, e i ∉ C.inf.1 := by
    by_contra hall
    push_neg at hall
    have hle : B.LSp (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv) ≤
        B.LSp (0 : C.Dv) := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show e i ∈ B.LSp (0 : C.Dv)
      rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
      intro V t ht
      rw [Finsupp.zero_apply, neg_zero, zpow_zero, V.1.valuation_le_one_iff]
      by_cases hV : V = C.inf
      · subst hV; exact hall i
      · exact C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ (hD V hV) (heL i)
    haveI : FiniteDimensional Ω (B.LSp (0 : C.Dv)) := (hg.1 _).1
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_riemannRochSpace_of_deg_gt hF hg (D := (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv))
      (by rw [hdd]; omega)
    rw [hdd] at h2
    have h3 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.1
    omega
  obtain ⟨i, hi⟩ := hex
  have ht0 : e i ≠ 0 := fun h => hi (h ▸ zero_mem _)
  obtain ⟨Dt, hDt⟩ := hdiv _ ht0
  have hDi : Dt C.inf < 0 := by
    have := (mem_place_iff_nonneg_of_isDivOf₂ hF hDt C.inf).not.1 hi
    omega
  have hzero : ∃ x, 0 < Dt x := by
    by_contra hall
    push_neg at hall
    have hd0 := deg_principal_divisor_eq_zero hF ht0 hDt
    unfold B.HDiv.deg Finsupp.sum at hd0
    have hmem : C.inf ∈ Dt.support := Finsupp.mem_support_iff.2 (ne_of_lt hDi)
    rw [← Finset.add_sum_erase _ _ hmem] at hd0
    have hrest : ∑ V ∈ Dt.support.erase C.inf, Dt V * (V.deg : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun V _ => by rw [place_deg_eq_one_of_isFunField hF]; simpa using hall V
    have hd1 : Dt C.inf * (C.inf.deg : ℤ) +
        ∑ V ∈ Dt.support.erase C.inf, Dt V * (V.deg : ℤ) = 0 := hd0
    rw [place_deg_eq_one_of_isFunField hF] at hd1
    simp only [Nat.cast_one, mul_one] at hd1
    omega
  obtain ⟨x, hx⟩ := hzero
  have htx : e i ∈ x.1 := (mem_place_iff_nonneg_of_isDivOf₂ hF hDt x).2 hx.le
  have htxv : x.1.valuation (e i) < 1 := (valuation_lt_one_iff_pos_of_isDivOf hF hDt x).2 hx
  have hy : rp x ≠ C.inf := by
    intro h
    have hgt := one_lt_valuation_of_isDivOf_neg hF hDt C.inf hDi
    have hinvE : (e i)⁻¹ ∈ C.FunctionSubfieldOver (k0 K k Ω) := inv_mem (he i)
    have hinvI : (e i)⁻¹ ∈ C.inf.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ hgt).le
    have h1 := (hrp x _ hinvE (h ▸ hinvI)).1
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at h1
    have h0 : x.1.valuation (e i) ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
    have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, htxv⟩
    exact absurd h1 (not_le.2 this)
  have hvk : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (rp x).1 → C.vl (rp x) f ∈ k0 K k Ω := by
    intro f hf hfy
    obtain ⟨-, hw, hρ⟩ := hrp x f hf hfy
    exact hsk _ _ ⟨hw, hρ⟩
  refine ⟨rp x, hy, ?_, fun f hf hfy => ⟨C.vl (rp x) f, hvk f hf hfy, C.valuation_sub_placeValue_lt_one_of_mem hF hΩ _ hfy⟩⟩
  have hD0n : (0 : C.Dv) ≤ (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv) := by
    intro W; simp only [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_mul]; split_ifs <;> omega
  have hdeg0 : 2 * (C.g : ℤ) < B.HDiv.deg (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single C.inf 1 : C.Dv) := by
    rw [hdd]; push_cast; omega
  obtain ⟨j, hj1, hj2⟩ := C.exists_sub_placeValue_simple_zero hF hΩ hg hD0n hdeg0 e hsp (hD (rp x) hy)
  have hejy : e j ∈ (rp x).1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ (hD (rp x) hy) (heL j)
  have hk := hvk (e j) (he j) hejy
  have hπE : e j - algebraMap Ω C.F (C.vl (rp x) (e j)) ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
    sub_mem (he j) (Subfield.subset_closure (Or.inr ⟨_, hk, rfl⟩))
  have hπ0 : e j - algebraMap Ω C.F (C.vl (rp x) (e j)) ≠ 0 := by
    intro h; apply hj2; rw [h]; exact zero_mem _
  obtain ⟨Dπ, hDπ⟩ := hdiv _ hπ0
  have hπy : Dπ (rp x) = 1 := by
    have e1 := (mem_riemannRochSpace_iff_neg_le_div hF hDπ _).1 hj1 (rp x)
    have e2 := (mem_riemannRochSpace_iff_neg_le_div hF hDπ _).not.1 hj2
    push_neg at e2
    obtain ⟨V, hV⟩ := e2
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at e1 hV
    rw [if_neg (Ne.symm hy)] at e1
    by_cases hVy : V = rp x
    · subst hVy
      rw [if_neg (Ne.symm hy)] at hV
      simp at e1 hV
      omega
    · have e3 := (mem_riemannRochSpace_iff_neg_le_div hF hDπ _).1 hj1 V
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at e3
      rw [if_neg (Ne.symm hVy)] at hV e3
      simp at e1 hV e3
      omega
  obtain ⟨ty, hty⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 (rp x)
  have hvπ : (rp x).1.valuation (e j - algebraMap Ω C.F (C.vl (rp x) (e j))) =
      (rp x).1.valuation ty := by
    rw [hDπ (rp x) ty hty, hπy, zpow_one]
  refine ⟨_, hπE, ?_, fun a ha => ?_⟩
  · rw [hvπ]; exact hty.1
  · rw [hvπ]; exact hty.2 a ha

end PadicSections.G.ThetaVarieties
