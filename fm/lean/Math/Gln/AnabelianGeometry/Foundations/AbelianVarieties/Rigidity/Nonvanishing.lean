import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.LevelImages
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Rigidity.Specializations

noncomputable section

open Classical

namespace PadicSections.G.RigidityPeriodicFunction

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem del_red {T T' : ThetaVarietyData K Ω} (u : ThetaQuotientGroup T → ThetaQuotientGroup T')
    (hu : ∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X'))
    (hΛ : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ y ∈ T'.Λ, T'.red s y ∈ T'.Λ)
    (X Y : T.M) (D : T'.M) (hD : u (cl T (X + Y)) - u (cl T X) - u (cl T Y) = cl T' D)
    (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) :
    u (cl T (T.red s X + T.red s Y)) - u (cl T (T.red s X)) - u (cl T (T.red s Y)) =
      cl T' (T'.red s D) := by
  obtain ⟨Z1, h1⟩ := QuotientAddGroup.mk_surjective (u (cl T (X + Y)))
  obtain ⟨Z2, h2⟩ := QuotientAddGroup.mk_surjective (u (cl T X))
  obtain ⟨Z3, h3⟩ := QuotientAddGroup.mk_surjective (u (cl T Y))
  have e1 := hu _ _ h1.symm s hs
  have e2 := hu _ _ h2.symm s hs
  have e3 := hu _ _ h3.symm s hs
  rw [map_add] at e1
  rw [e1, e2, e3]
  rw [← h1, ← h2, ← h3] at hD
  have hm : Z1 - Z2 - Z3 - D ∈ T'.Λ := by
    rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub]
    exact hD
  have hr := hΛ s hs _ hm
  rw [map_sub, map_sub, map_sub] at hr
  show (QuotientAddGroup.mk _ : ThetaQuotientGroup T') - QuotientAddGroup.mk _ - QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_iff_sub_mem]
  exact hr

theorem gTo (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {n N : ℕ}
    (hn : 2 ≤ n) (ψ : Fin N → T.M → Ω) (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) n 0) (D : T.M)
    (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) :
    ∃ d d' : Ω, d ≠ 0 ∧ d' ≠ 0 ∧ ∀ j, s.SpecializesTo₂ (ψ j D / d) (ψ j (T.red s D) / d') := by
  have hC := (c0_of p K k Ω hp hU).1
  obtain ⟨B, hB, hsum, hne⟩ := exists_decomposition_denominator_ne_zero hp hU T hT (k0 K k Ω) hC n hn 0 {D, T.red s D}
    (fun σ _ => smul_zero σ)
  refine ⟨T.ThetaTranslateProduct B D, T.ThetaTranslateProduct B (T.red s D), hne _ (by simp), hne _ (by simp), fun j => ?_⟩
  exact ((hψ j) B hB hsum).2 s D hs (hne _ (by simp))

theorem gPer (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {n N : ℕ}
    (hn : 2 ≤ n) (ψ : Fin N → T.M → Ω) (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) n 0) (D : T.M)
    (hD : D ∈ T.Λ) : ∃ c : Ω, c ≠ 0 ∧ ∀ j, ψ j D = c * ψ j 0 := by
  have hC := (c0_of p K k Ω hp hU).1
  obtain ⟨B, hB, hsum, hne⟩ := exists_decomposition_denominator_ne_zero hp hU T hT (k0 K k Ω) hC n hn 0 {0, D}
    (fun σ _ => smul_zero σ)
  have h0 : T.ThetaTranslateProduct B 0 ≠ 0 := hne _ (by simp)
  have hD0 : T.ThetaTranslateProduct B D ≠ 0 := hne _ (by simp)
  refine ⟨T.ThetaTranslateProduct B D / T.ThetaTranslateProduct B 0, div_ne_zero hD0 h0, fun j => ?_⟩
  have h1 := (((hψ j) B hB hsum).1 0 h0).2.1 D hD
  simp only [zero_add] at h1
  rw [div_eq_div_iff hD0 h0] at h1
  rw [div_mul_eq_mul_div, eq_div_iff h0]
  linear_combination h1

theorem section_ne_zero_at_additivity_defect (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') {n N : ℕ} (hn : 2 ≤ n) (ψ : Fin N → T'.M → Ω)
    (hψ : ∀ j, ψ j ∈ T'.Sec (k0 K k Ω) n 0) (j₀ : Fin N) (hj0 : ψ j₀ 0 ≠ 0)
    (u : ThetaQuotientGroup T → ThetaQuotientGroup T')
    (hu : ∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X'))
    (hu0 : u 0 = 0) (L₀ : IntermediateField K Ω) (hL₀ : IsAlgClosedFiniteTrdeg L₀) (Y : T.M) (hY : T.Gen h L₀ Y)
    (X : T.M) (D : T'.M) (hD : u (cl T (X + Y)) - u (cl T X) - u (cl T Y) = cl T' D) :
    ψ j₀ D ≠ 0 := by
  have hk : k0 K k Ω ≤ L₀ := PadicSections.G.ThetaMultiplierRationality.k0_le hU L₀ hL₀
  obtain ⟨s, hsL, hsY, -⟩ := (hT.o6d L₀ hL₀ Y hY).2 0
  have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hΛ : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ y ∈ T'.Λ, T'.red s y ∈ T'.Λ :=
    fun s hs => (hT'.o8 s hs).1
  have hr := del_red u hu hΛ X Y D hD s hs
  rw [sub_zero] at hsY
  have e1 : cl T (T.red s X + T.red s Y) = cl T (T.red s X) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; simpa using hsY
  have e2 : cl T (T.red s Y) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hsY
  rw [e1, e2, hu0, sub_self, sub_zero] at hr
  have hRD : T'.red s D ∈ T'.Λ := (QuotientAddGroup.eq_zero_iff _).1 hr.symm
  obtain ⟨c, hc, hcj⟩ := gPer hp hU T' hT' hn ψ hψ _ hRD
  obtain ⟨d, d', hd, hd', hTo⟩ := gTo hp hU T' hT' hn ψ hψ D s hs
  intro h0
  have h1 := hTo j₀
  rw [h0, zero_div] at h1
  have h2 : s.SpecializesTo₂ 0 0 := ⟨s.w.zero_mem, by convert map_zero s.ρ; skip⟩
  have h3 := PadicSections.G.RigiditySpecializations.To_unique h2 h1
  rw [hcj j₀] at h3
  exact (div_ne_zero (mul_ne_zero hc hj0) hd') h3.symm

end PadicSections.G.RigidityPeriodicFunction
