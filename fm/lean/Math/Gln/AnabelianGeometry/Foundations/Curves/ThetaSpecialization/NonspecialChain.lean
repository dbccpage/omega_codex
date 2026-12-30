import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.NonspecialStep

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem pnt_nonneg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (V : C.CurvePlace₂) : (0 : C.Dv) ≤ C.pnt V := by
  unfold Cv.pnt; exact Finsupp.single_nonneg.2 zero_le_one

theorem thetaReductionAllDivisors_holds : ThetaReductionAllDivisors := by
  intro hJh completionFactA hPv hGn hAv p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ Ψ Φ₁ Q s u rd rp dΨ dB hFr hOv
    hRj hΨ hΦ₁ hQ1 hKey hdΨ hdB
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hΨ1, -, hΨ3⟩ := hJh p K k Ω hp hU C hC Ψ dΨ hdΨ
  obtain ⟨hB1, hB2, hB3⟩ := hJh p K k Ω hp hU C hC Φ₁ dB hdB
  have hfix := reduction_place_eq_self_of_rational hGn hPv p K k Ω hp hU C hC s u rd rp hOv hRj
  have hmapDomainFixed : Finsupp.mapDomain rp Φ.D₀ = Φ.D₀ :=
    mapDomain_divisor_eq_self rp _ (fun V hV => hfix V (hFr.1 V hV))
  have hns : ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → C.ℓ (Finsupp.mapDomain rp D) = 0 →
      s.SpecializesTo₂ (dΨ D / (Q D : Ω)) (dB (Finsupp.mapDomain rp D)) := by
    refine completionFactA p K k Ω hp hU C hC rp
      (fun D => s.SpecializesTo₂ (dΨ D / (Q D : Ω)) (dB (Finsupp.mapDomain rp D))) Φ.D₀ Φ.hdeg hfix ?_ ?_ ?_
    · rw [hmapDomainFixed]; exact Φ.hℓ
    · have a1 : dΨ Φ.D₀ = 1 := hΨ ▸ hΨ1
      have a2 : dB Φ.D₀ = 1 := hΦ₁ ▸ hB1
      show s.SpecializesTo₂ (dΨ Φ.D₀ / (Q Φ.D₀ : Ω)) (dB (Finsupp.mapDomain rp Φ.D₀))
      rw [hmapDomainFixed, a1, a2, hQ1]
      simpa using specializesTo_one s
    · intro Z V V' hZ hl hl' hP
      exact nonspecial_walk_step p K k Ω hp hU C hC s rp Ψ Φ₁ Q dΨ dB hKey hΨ3 hB2 hB3 Z V V' hZ hl hl' hP
  have hall : ∀ m : ℕ, ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → C.ℓ (Finsupp.mapDomain rp D) = m →
      s.SpecializesTo₂ (dΨ D / (Q D : Ω)) (dB (Finsupp.mapDomain rp D)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro D hD hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact hns D hD (hm.trans h0)
      · have hdE : B.HDiv.deg (Finsupp.mapDomain rp D) = (C.g : ℤ) - 1 := by
          rw [deg_mapDomain_divisor hC.1]; exact hD
        have hBz : dB (Finsupp.mapDomain rp D) = 0 := (hB2 _ hdE).2 (by omega)
        rw [hBz]
        obtain ⟨Q₀, hQ₀, hℓQ⟩ := exists_pt_ell_add_pnt_eq hAv p K k Ω hp hU C hC _ hdE (by omega)
        have hr0 := hfix Q₀ hQ₀
        have hZd : (D + C.pnt Q₀).deg = (C.g : ℤ) := by
          rw [DivisorDegreeRank.divisor_deg_add₁₁, Cv.pnt, DivisorDegreeRank.divisor_deg_single_eq_coeff hC.1]; omega
        have emd : Finsupp.mapDomain rp (D + C.pnt Q₀) = Finsupp.mapDomain rp D + C.pnt Q₀ := by
          rw [mapDomain_add_pnt, hr0]
        have eD : D + C.pnt Q₀ - C.pnt Q₀ = D := add_sub_cancel_right _ _
        obtain ⟨h, hRr⟩ := hΨ3 _ hZd
        by_cases hh0 : h = 0
        · have e0 : dΨ D = 0 := by
            rw [← eD, hRr.2 Q₀, hh0, laurentCoeff_zero_of_Md0 p K k Ω hp hU C hC (Ψ.ht Q₀)]; simp
          rw [e0, zero_div]; exact specializesTo_zero s
        · obtain ⟨μ, hμ, h'', hh''0, hh''L, hto⟩ := hKey dΨ _ h hZd hRr hh0
          rw [emd] at hh''L
          simp only [emd] at hto
          obtain ⟨V', hV', hn⟩ := exists_rationalPlace_notMem_sub_point hAv p K k Ω hp hU C hC _ h'' hh''L hh''0
          have hr' := hfix V' hV'
          have hD'd : (D + C.pnt Q₀ - C.pnt V').deg = (C.g : ℤ) - 1 := by
            rw [DivisorDegreeRank.divisor_deg_sub₁₀, hZd, Cv.pnt, DivisorDegreeRank.divisor_deg_single_eq_coeff hC.1]
          have emd' : Finsupp.mapDomain rp (D + C.pnt Q₀ - C.pnt V') =
              Finsupp.mapDomain rp D + C.pnt Q₀ - C.pnt V' := by
            rw [mapDomain_sub_pnt, emd, hr']
          have hfinE1 := (hC.2.1.1 (Finsupp.mapDomain rp D + C.pnt Q₀)).1
          have hlt : C.ℓ (Finsupp.mapDomain rp (D + C.pnt Q₀ - C.pnt V')) < m := by
            rw [emd', ← hm, ← hℓQ]
            unfold Cv.ℓ
            apply Submodule.finrank_lt_finrank_of_lt
            exact lt_of_le_of_ne (Cv.riemannRochSpace_LSp_mono (sub_le_self _ (pnt_nonneg C V')))
              (fun heq => hn (heq ▸ hh''L))
          have ih' := ih _ hlt _ hD'd rfl
          have hcf' : C.cf V' (Φ₁.t V') ((Finsupp.mapDomain rp D + C.pnt Q₀) V') h'' ≠ 0 :=
            fun h0 => hn ((mem_sub_point_iff_laurentCoeff_eq_zero p K k Ω hp hU C hC (Φ₁.ht V') hh''L).2 h0)
          have t1 := hto V'
          rw [hr'] at t1
          have hR0 := mul_ne_zero (sg_ne_zero₂ Φ₁ (Finsupp.mapDomain rp D + C.pnt Q₀) V') hcf'
          have hne := ne_zero_of_specializesTo s t1 hR0
          have hAD' := right_ne_zero_of_mul hne
          have tinv := specializesTo_mul₃ s ih' (specializesTo_inv s t1 hR0)
          rw [show ∀ a : Ω, a ≠ 0 → a * (μ * a)⁻¹ = μ⁻¹ from fun a ha => by field_simp] at tinv
          swap; · exact hAD'
          have hLeq : B.LSp (Finsupp.mapDomain rp D) = B.LSp (Finsupp.mapDomain rp D + C.pnt Q₀) := by
            apply Submodule.eq_of_le_of_finrank_eq
              (Cv.riemannRochSpace_LSp_mono (le_add_of_nonneg_right (pnt_nonneg C Q₀)))
            unfold Cv.ℓ at hℓQ; exact hℓQ.symm
          have hin : h'' ∈ B.LSp (Finsupp.mapDomain rp D + C.pnt Q₀ - C.pnt Q₀) := by
            rw [add_sub_cancel_right, hLeq]; exact hh''L
          have hcf0 := (mem_sub_point_iff_laurentCoeff_eq_zero p K k Ω hp hU C hC (Φ₁.ht Q₀) hh''L).1 hin
          have t0 := hto Q₀
          rw [hr0, hcf0, mul_zero, eD] at t0
          have := specializesTo_mul₃ s tinv t0
          rwa [mul_zero, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul] at this
  intro D hD
  exact hall _ D hD rfl

end PadicSections.G.ThetaVarieties
