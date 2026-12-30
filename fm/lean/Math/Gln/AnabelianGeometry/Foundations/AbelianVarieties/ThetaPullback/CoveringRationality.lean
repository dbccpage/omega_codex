import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.RationalRatio

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs

theorem isTorsionCoveringFamily_galois_smul {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {p h : ℕ} (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (m : ℕ) {ι : Type} (c : ι → T.M) (hcov : IsTorsionCoveringFamily k T m c) (σ : Ω ≃ₐ[K] Ω) :
    IsTorsionCoveringFamily k T m (fun i => σ • c i) := by
  have hσT : ∀ τ : Ω ≃ₐ[K] Ω, ∀ A ∈ T.TorsionPreimageSubgroup m, τ • A ∈ T.TorsionPreimageSubgroup m := by
    intro τ A hA
    show m • (τ • A) ∈ T.Λ
    have e := map_nsmul (DistribSMul.toAddMonoidHom T.M τ) m A
    simp only [DistribSMul.toAddMonoidHom_apply] at e
    rw [← e]
    exact (hT.o4 τ).1 _ hA
  refine ⟨fun x => ⟨hσT σ _ (hcov.1 x).1, fun τ hτ => ?_⟩, fun A hA => ?_⟩
  · have hτ' : ∀ a ∈ k0 K k Ω, (σ⁻¹ * τ * σ) a = a := by
      intro a ha
      simp only [AlgEquiv.mul_apply]
      rw [hτ _ (algEquiv_apply_mem_baseField hU σ ha), ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
    have := (hcov.1 x).2 (σ⁻¹ * τ * σ) hτ'
    calc τ • σ • c x = σ • ((σ⁻¹ * τ * σ) • c x) := by rw [← mul_smul, ← mul_smul]; group
      _ = σ • c x := by rw [this]
  · obtain ⟨x, hx⟩ := hcov.2 (σ⁻¹ • A) (hσT σ⁻¹ A hA)
    refine ⟨x, ?_⟩
    have := (hT.o4 σ).1 _ hx
    simpa [smul_sub] using this

theorem fx_galois_smul {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {p : ℕ} (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (σ : Ω ≃ₐ[K] Ω)
    {X : T.M} (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.IsFixedOverSubfield (k0 K k Ω) (σ • X) := by
  intro τ hτ
  have hτ' : ∀ a ∈ k0 K k Ω, (σ⁻¹ * τ * σ) a = a := by
    intro a ha
    simp only [AlgEquiv.mul_apply]
    rw [hτ _ (algEquiv_apply_mem_baseField hU σ ha), ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  have := hX (σ⁻¹ * τ * σ) hτ'
  calc τ • σ • X = σ • ((σ⁻¹ * τ * σ) • X) := by rw [← mul_smul, ← mul_smul]; group
    _ = σ • X := by rw [this]

theorem thetaRatiosStableUpToConstant_of_separate (hsep : ThetaSectionsSeparateJacobian) (hS0b : S0b) (hC0 : C0) (hQz : QuadraticProductRelation) : ThetaRatiosStableUpToConstant := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT m hm hpm ι _ c hcov σ j
  have hm2 : 2 ≤ m := by simp at hm; omega
  have hcovσ := isTorsionCoveringFamily_galois_smul hU hT m c hcov σ
  obtain ⟨hsec, -, -⟩ := hsep p K k Ω hp hU h T hT m hm hpm ι c hcov
  obtain ⟨hsec', -, -⟩ := hsep p K k Ω hp hU h T hT m hm hpm ι _ hcovσ
  have hpm' : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  obtain ⟨X₀, hX₀F, hX₀⟩ := hT.o11 (Finset.univ.image c) {(m : ℤ)} (by simpa using hpm')
  have hψ₀ : ∀ i, NormalizedThetaTranslate T m (c i) X₀ ≠ 0 := by
    intro i h0
    have := hX₀ (c i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (m : ℤ) (by simp)
    apply this
    unfold NormalizedThetaTranslate at h0
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · rw [natCast_zsmul, add_comm]; exact h1
    · exact absurd h1 (chix_ne_zero T _ _)
  have hψ₀' : ∀ i, NormalizedThetaTranslate T m (σ • c i) (σ • X₀) ≠ 0 := fun i =>
    (smul_psi hT σ m _ _).2 (hψ₀ i)
  refine ⟨fun i => (NormalizedThetaTranslate T m (σ • c i) (σ • X₀) / NormalizedThetaTranslate T m (σ • c j) (σ • X₀)) /
    σ (NormalizedThetaTranslate T m (c i) X₀ / NormalizedThetaTranslate T m (c j) X₀), fun i => ?_, fun X hX => ?_⟩
  · exact div_mem (normalizedThetaTranslate_div_mem hS0b hC0 hp hU hT m hm2 (hsec' i) (hsec' j)
      (fx_galois_smul hU σ hX₀F) (hψ₀' j))
      (algEquiv_apply_mem_baseField hU σ (normalizedThetaTranslate_div_mem hS0b hC0 hp hU hT m hm2 (hsec i) (hsec j) hX₀F
        (hψ₀ j)))
  refine ⟨(smul_psi hT σ m _ _).2 hX, fun i => ?_⟩
  obtain ⟨a, -, ha⟩ := hT.o11 {X, X₀} {1} (by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
  have haX : T.ϑ (X + a) ≠ 0 := by simpa using ha X (by simp) 1 (by simp)
  have haX₀ : T.ϑ (X₀ + a) ≠ 0 := by simpa using ha X₀ (by simp) 1 (by simp)
  obtain ⟨_, _, Qσ, _, hϑσ⟩ := hT.o4 σ
  have hσa : ∀ Y, T.ϑ (Y + a) ≠ 0 → T.ϑ (σ • Y + σ • a) ≠ 0 := by
    intro Y hY
    rw [← smul_add, hϑσ]
    exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero σ).2 hY)
  have hbi := (hcov.1 i).1
  have hbj := (hcov.1 j).1
  have hbi' := (hcovσ.1 i).1
  have hbj' := (hcovσ.1 j).1
  have rX := normalizedThetaTranslate_div_eq hT m hm2 hbi hbj X a haX hX
  have rX₀ := normalizedThetaTranslate_div_eq hT m hm2 hbi hbj X₀ a haX₀ (hψ₀ j)
  have rX' := normalizedThetaTranslate_div_eq hT m hm2 hbi' hbj' (σ • X) (σ • a) (hσa X haX)
    ((smul_psi hT σ m _ _).2 hX)
  have rX₀' := normalizedThetaTranslate_div_eq hT m hm2 hbi' hbj' (σ • X₀) (σ • a) (hσa X₀ haX₀) (hψ₀' j)
  have hB : (![σ • c i, σ • c j, σ • a] : Fin 3 → T.M) = fun l => σ • (![c i, c j, a] : Fin 3 → T.M) l := by
    funext l; fin_cases l <;> rfl
  have tl := gf_galois_equivariant_up_to_factor hQz hT σ (ThetaRatioExponent m) (thetaRatio_k2 m) ![c i, c j, a] X X₀
  rw [← hB] at tl
  have hG₀ : gf T (ThetaRatioExponent m) ![c i, c j, a] X₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at rX₀
    exact div_ne_zero (hψ₀ i) (hψ₀ j) rX₀
  have hD := thetaRatioExtraConstant_ne T m hbi hbj a
  beta_reduce at rX' rX₀' ⊢
  rw [rX₀, rX', rX₀', rX]
  simp only [map_mul]
  have hσG₀ : σ (gf T (ThetaRatioExponent m) ![c i, c j, a] X₀) ≠ 0 := (map_ne_zero σ).2 hG₀
  have hσD : σ (ThetaRatioExtraConstant T m hbi hbj a) ≠ 0 := (map_ne_zero σ).2 hD
  field_simp
  linear_combination (ThetaRatioExtraConstant T m hbi' hbj' (σ • a)) * tl

end PadicSections.G.Mv
