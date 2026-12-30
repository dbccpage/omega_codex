import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RationalPoles

noncomputable section

open Classical

namespace PadicSections.G.PointDivisorRatio

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PoleAtRationalPoint

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem zsmul_pointDivisor_apply (C : Cv k Ω) (V₀ V : C.CurvePlace₂) (n : ℤ) :
    (n • C.pnt V₀) V = if V = V₀ then n else 0 := by
  simp only [Cv.pnt, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : V = V₀
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

theorem ratio (hJp : RationalSpanStatement) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (p : ℕ) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    (C : Cv k Ω) (hC : C.IsCurveModel) (V₀ : C.CurvePlace₂) (hV₀ : C.IsRationalPointOver (k0 k k Ω) V₀) (f : C.F)
    (hf : f ∈ C.FunctionSubfieldOver (k0 k k Ω)) :
    ∃ (N : ℕ) (a b : C.F), a ∈ B.LSp ((N : ℤ) • C.pnt V₀) ∧ a ∈ C.FunctionSubfieldOver (k0 k k Ω) ∧
      b ∈ B.LSp ((N : ℤ) • C.pnt V₀) ∧ b ∈ C.FunctionSubfieldOver (k0 k k Ω) ∧ b ≠ 0 ∧ f = a / b := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hC.1
  obtain ⟨-, hUn, hDiv, -, -, hdeg1, -⟩ := hbase
  have hone : ∀ N : ℕ, (1 : C.F) ∈ B.LSp ((N : ℤ) • C.pnt V₀) := by
    intro N
    apply Submodule.subset_span
    intro V t ht
    rw [map_one, zsmul_pointDivisor_apply]
    have hx0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (B.Voc_unif_ne_zero V ht).symm
    split_ifs
    · exact (one_le_zpow_iff_right_of_lt_one₀ hx0 ht.1).2 (by simp)
    · simp
  by_cases hf0 : f = 0
  · exact ⟨0, 0, 1, Submodule.zero_mem _, Subfield.zero_mem _, hone 0, Subfield.one_mem _,
      one_ne_zero, by rw [hf0, zero_div]⟩
  obtain ⟨D, hD⟩ := hDiv f hf0
  set Pol := D.support.filter (fun V => D V < 0 ∧ V ≠ V₀) with hPol
  set E : C.Dv := ∑ V ∈ Pol, (-(D V)) • C.pnt V with hE
  set M : ℤ := ∑ V ∈ Pol, -(D V) with hM
  have hEV : ∀ V, E V = if V ∈ Pol then -(D V) else 0 := by
    intro V
    rw [hE, Finsupp.finsetSum_apply]
    simp_rw [zsmul_pointDivisor_apply]
    rw [Finset.sum_ite_eq]
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun V hV => by
    have := (Finset.mem_filter.1 hV).2.1
    omega
  set D' : C.Dv := (M + (C.g : ℤ)) • C.pnt V₀ - E with hD'
  have hdegD' : B.HDiv.deg D' = C.g := by
    have h1 : ∀ V : C.CurvePlace₂, B.HDiv.deg (C.pnt V) = 1 := fun V => deg_single_one₃ V (hdeg1 V)
    show B.degHom Ω C.F D' = _
    rw [hD', map_sub, map_zsmul, hE, map_sum]
    simp_rw [map_zsmul]
    have h2 : ∀ V, B.degHom Ω C.F (C.pnt V) = 1 := h1
    simp only [h2, smul_eq_mul, mul_one]
    rw [← hM]
    ring
  have hRR := (hC.2.1.1 D').2
  rw [hdegD'] at hRR
  have hpos : 0 < Module.finrank Ω (B.LSp D') := by
    have : (1 : ℤ) ≤ Module.finrank Ω (B.LSp D') := by linarith
    exact_mod_cast this
  have hpole : ∀ V, D V < 0 → f ∉ V.1 := by
    intro V hV hfV
    obtain ⟨t, ht⟩ := hUn V
    have hx0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (B.Voc_unif_ne_zero V ht).symm
    have h1 : V.1.valuation f ≤ 1 := (V.1.valuation_le_one_iff f).2 hfV
    rw [hD V t ht] at h1
    have := (zpow_le_one_iff_right_of_lt_one₀ hx0 ht.1).1 h1
    omega
  have hsupp : ∀ V ∈ D'.support, C.IsRationalPointOver (k0 k k Ω) V := by
    intro V hV
    by_cases hV0 : V = V₀
    · rw [hV0]; exact hV₀
    by_cases hVP : V ∈ Pol
    · have := (Finset.mem_filter.1 hVP).2.1
      exact pole_pt hGv hPv p hp hU C hC V f hf (hpole V this)
    · exfalso
      apply Finsupp.mem_support_iff.1 hV
      rw [hD', Finsupp.sub_apply, zsmul_pointDivisor_apply, hEV, if_neg hV0, if_neg hVP, sub_zero]
  obtain ⟨hspanJ, -, -⟩ := hJp p k k Ω hp hU C hC (k0 k k Ω) D' hsupp
  obtain ⟨h, hhL, hhK, hh0⟩ : ∃ h, h ∈ B.LSp D' ∧ h ∈ C.FunctionSubfieldOver (k0 k k Ω) ∧ h ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hbot : B.LSp D' = ⊥ := by
      rw [hspanJ, Submodule.span_eq_bot]
      rintro z ⟨hz1, hz2⟩
      exact hno z hz1 hz2
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  have hInL := inRiemannRochSpace_of_mem D' hhL
  set n₀ : ℕ := (-(D V₀)).toNat
  set N : ℕ := (M + (C.g : ℤ)).toNat + n₀ with hN
  have hNge : M + (C.g : ℤ) + (-(D V₀)) ≤ (N : ℤ) := by
    have h1 : (M + (C.g : ℤ)) ≤ ((M + (C.g : ℤ)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : -(D V₀) ≤ (n₀ : ℤ) := Int.self_le_toNat _
    have h3 : (0 : ℤ) ≤ n₀ := Int.natCast_nonneg _
    push_cast [hN]
    omega
  have hNge' : M + (C.g : ℤ) ≤ (N : ℤ) := by
    have h2 : (0 : ℤ) ≤ (n₀ : ℤ) := Int.natCast_nonneg _
    have h1 : (M + (C.g : ℤ)) ≤ ((M + (C.g : ℤ)).toNat : ℤ) := Int.self_le_toNat _
    push_cast [hN]
    omega
  have hkey : ∀ (V : C.CurvePlace₂) (t : C.F), B.IsUnif V t →
      V.1.valuation h ≤ V.1.valuation t ^ (-(((N : ℤ) • C.pnt V₀) V)) ∧
      V.1.valuation (h * f) ≤ V.1.valuation t ^ (-(((N : ℤ) • C.pnt V₀) V)) := by
    intro V t ht
    have hx0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (B.Voc_unif_ne_zero V ht).symm
    have hx1 : V.1.valuation t ≤ 1 := le_of_lt ht.1
    have hh := hInL V t ht
    have hfv := hD V t ht
    rw [zsmul_pointDivisor_apply]
    rw [hD', Finsupp.sub_apply, zsmul_pointDivisor_apply, hEV] at hh
    by_cases hV0 : V = V₀
    · have hnP : V₀ ∉ Pol := fun hm => (Finset.mem_filter.1 hm).2.2 rfl
      rw [if_pos hV0]
      rw [if_pos hV0, hV0, if_neg hnP, sub_zero] at hh
      subst hV0
      refine ⟨le_trans hh (zpow_le_zpow_right_of_le_one₀ hx0 hx1 (by omega)), ?_⟩
      rw [map_mul, hfv]
      calc V.1.valuation h * V.1.valuation t ^ D V
          ≤ V.1.valuation t ^ (-(M + (C.g : ℤ))) * V.1.valuation t ^ D V :=
            mul_le_mul_left hh _
        _ = V.1.valuation t ^ (-(M + (C.g : ℤ)) + D V) := (zpow_add₀ hx0.ne' _ _).symm
        _ ≤ V.1.valuation t ^ (-(N : ℤ)) := zpow_le_zpow_right_of_le_one₀ hx0 hx1 (by omega)
    · rw [if_neg hV0, neg_zero, zpow_zero]
      rw [if_neg hV0] at hh
      by_cases hVP : V ∈ Pol
      · rw [if_pos hVP] at hh
        have hneg := (Finset.mem_filter.1 hVP).2.1
        have hh' : V.1.valuation h ≤ V.1.valuation t ^ (-(D V)) := by
          have : -(0 - -D V) = -(D V) := by ring
          rw [this] at hh
          exact hh
        refine ⟨le_trans hh' (zpow_le_one₀ hx0 hx1 (by omega)), ?_⟩
        rw [map_mul, hfv]
        calc V.1.valuation h * V.1.valuation t ^ D V
            ≤ V.1.valuation t ^ (-(D V)) * V.1.valuation t ^ D V := mul_le_mul_left hh' _
          _ = 1 := by rw [← zpow_add₀ hx0.ne', neg_add_cancel, zpow_zero]
      · rw [if_neg hVP, sub_zero, neg_zero, zpow_zero] at hh
        have hDV : 0 ≤ D V := by
          by_contra hlt
          push_neg at hlt
          apply hVP
          rw [Finset.mem_filter]
          exact ⟨Finsupp.mem_support_iff.2 (by omega), hlt, hV0⟩
        refine ⟨hh, ?_⟩
        rw [map_mul, hfv]
        exact mul_le_one' hh (zpow_le_one₀ hx0 hx1 hDV)
  refine ⟨N, h * f, h, Submodule.subset_span (fun V t ht => (hkey V t ht).2),
    Subfield.mul_mem _ hhK hf, Submodule.subset_span (fun V t ht => (hkey V t ht).1), hhK, hh0, ?_⟩
  rw [mul_comm, mul_div_cancel_right₀ _ hh0]

end PadicSections.G.PointDivisorRatio
