import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.PoleDivisor

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.SpanGeneration PadicSections.G.SecondOrderCongruence

theorem localRingIsLocalizationOfSpan_holds : LocalRingIsLocalizationOfSpan := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, hg, hg1, -, -, -, -, -, -, -, hsp⟩ := hmd
  intro V h hh
  by_cases h0 : h = 0
  · refine ⟨0, 1, Submodule.zero_mem _, Submodule.subset_span ⟨one_mem _, V.1.one_mem⟩, ?_,
      by rw [h0, zero_mul]⟩
    have := C.placeValue_algebraMap₂ hF ‹_› V 1
    rwa [map_one] at this
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 h h0
  obtain ⟨t0, ht0⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have hDV : 0 ≤ D V := by
    have h1 := (V.1.valuation_le_one_iff h).2 hh
    rw [hD V t0 ht0, ← zpow_zero (V.1.valuation t0), PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht0] at h1
    exact h1
  have hEV : PoleDivisor₂ C D V = 0 := by
    rw [poleDivisor₂_apply]; exact max_eq_right (by omega)
  have hkN : (2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1 ≤
      2 * C.g * ((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hself := Int.self_le_toNat (2 * (C.g : ℤ) + B.HDiv.deg (PoleDivisor₂ C D))
  have hdeg : 2 * (C.g : ℤ) - 1 < B.HDiv.deg (C.nInf
      ((2 * C.g * ((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1) : ℕ) : ℤ) -
      PoleDivisor₂ C D) := by
    rw [PadicSections.G.RiemannRochInterpolation.deg_sub, Cv.nInf, deg_zsmul_single_one hF]
    have : (((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1 : ℕ) : ℤ) ≤
        ((2 * C.g * ((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1) : ℕ) : ℤ) := by
      exact_mod_cast hkN
    push_cast at this ⊢
    linarith
  generalize hNdef : 2 * C.g * ((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1) = N at hdeg
  have hXle : B.LSp (C.nInf N - PoleDivisor₂ C D) ≤ B.LSp (C.nInf N) :=
    mono (sub_le_self _ (poleDivisor₂_nonneg C D))
  by_cases hV : V = C.inf
  · obtain ⟨c₀, h1, h2⟩ := drop hF hg _ C.inf hdeg
    have hXi : (C.nInf N - PoleDivisor₂ C D) C.inf = N := by
      rw [Finsupp.coe_sub, Pi.sub_apply, nInf_apply_inf₂, ← hV, hEV, sub_zero]
    rw [hV] at ht0
    have hn := notin ht0 h1 h2
    rw [hXi] at hn
    have hv := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp h1) _ _ ht0
    rw [hXi] at hv
    have hc₀ := exact_ord hF ht0 (ne_zero_of_notin h2) hv hn
    obtain ⟨f, hf0, hfn, -, hvf⟩ := exists_rational_function_exact_pole_at_inf C hF hg hsp ht0 (2 * C.g) (by push_cast; linarith)
    have hvu : C.inf.1.valuation (f ^ ((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1))⁻¹ =
        C.inf.1.valuation t0 ^ (N : ℤ) := by
      rw [map_inv₀, map_pow, hvf, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← hNdef]
      congr 1; push_cast; ring
    have hu : ∀ g ∈ B.LSp (C.nInf N),
        (f ^ ((2 * C.g + B.HDiv.deg (PoleDivisor₂ C D)).toNat + 1))⁻¹ * g ∈ V.1 := by
      intro g hgL
      rw [hV]
      apply (C.inf.1.valuation_le_one_iff _).1
      have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp hgL) _ _ ht0
      rw [nInf_apply_inf₂] at this
      rw [map_mul, hvu]
      calc _ ≤ C.inf.1.valuation t0 ^ (N : ℤ) * C.inf.1.valuation t0 ^ (-(N : ℤ)) := by gcongr
        _ = 1 := by rw [← zpow_add₀ (B.Voc_unif_ne_zero _ ht0), add_neg_cancel, zpow_zero]
    refine exists_mul_eq_mem_span_regular_placeValue_eq_one C hF (hsp N) V (inv_mem (pow_mem hf0 _)) hu (hXle h1)
      (mul_mem_riemannRochSpace_nInf_of_sub_poleDivisor C hD N h1) ?_
    rw [hV, map_mul, hvu, hc₀, ← zpow_add₀ (B.Voc_unif_ne_zero _ ht0), add_neg_cancel, zpow_zero]
  · obtain ⟨c₀, h1, h2⟩ := drop hF hg _ V hdeg
    have hXV : (C.nInf N - PoleDivisor₂ C D) V = 0 := by
      rw [Finsupp.coe_sub, Pi.sub_apply, nInf_apply_of_ne₂ C hV, hEV, sub_zero]
    have hn := notin ht0 h1 h2
    rw [hXV, neg_zero] at hn
    have hv := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp h1) _ _ ht0
    rw [hXV, neg_zero] at hv
    have hc₀ := exact_ord hF ht0 (ne_zero_of_notin h2) hv hn
    have hu : ∀ g ∈ B.LSp (C.nInf N), 1 * g ∈ V.1 := by
      intro g hgL
      rw [one_mul]
      have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp hgL) _ _ ht0
      rw [nInf_apply_of_ne₂ C hV, neg_zero, zpow_zero] at this
      exact (V.1.valuation_le_one_iff _).1 this
    refine exists_mul_eq_mem_span_regular_placeValue_eq_one C hF (hsp N) V (one_mem _) hu (hXle h1) (mul_mem_riemannRochSpace_nInf_of_sub_poleDivisor C hD N h1) ?_
    rw [one_mul, hc₀, zpow_zero]

end PadicSections.G.ThetaVarieties
