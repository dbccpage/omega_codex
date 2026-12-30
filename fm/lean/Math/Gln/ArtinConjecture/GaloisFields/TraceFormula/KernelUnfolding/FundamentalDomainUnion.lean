import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding

section gen
variable {G' : Type*} [Group G'] [TopologicalSpace G'] [ContinuousMul G'] [MeasurableSpace G']
  [OpensMeasurableSpace G'] [MeasurableMul G']

theorem meas_smul_of_mp (ν : Measure G') (ρ : G') (hρ : MeasurePreserving (fun x => ρ * x) ν ν) (S : Set G') :
    ν (ρ • S) = ν S := by
  have hemb : MeasurableEmbedding (fun x => ρ * x) := (MeasurableEquiv.mulLeft ρ).measurableEmbedding
  have hpre : (fun x => ρ * x) ⁻¹' (ρ • S) = S := by
    ext x; simp only [Set.mem_preimage]; exact Set.smul_mem_smul_set_iff
  calc ν (ρ • S) = (ν.map fun x => ρ * x) (ρ • S) := by rw [hρ.map_eq]
    _ = ν S := by rw [hemb.map_apply, hpre]

theorem nullMeas_smul_of_mp (ν : Measure G') (ρ : G') (hρ : MeasurePreserving (fun x => ρ * x) ν ν) (D : Set G')
    (hD : NullMeasurableSet D ν) : NullMeasurableSet (ρ • D) ν := by
  obtain ⟨t, htD, ht, hte⟩ := hD.exists_measurable_subset_ae_eq
  have h1 : NullMeasurableSet (ρ • t) ν := (ht.const_smul ρ).nullMeasurableSet
  refine h1.congr ?_
  rw [ae_eq_set]
  constructor
  · rw [← Set.smul_set_sdiff, meas_smul_of_mp ν ρ hρ]; exact (ae_eq_set.1 hte).1
  · rw [← Set.smul_set_sdiff, meas_smul_of_mp ν ρ hρ]; exact (ae_eq_set.1 hte).2

theorem unfold_gen (ν : Measure G') (R : Set G') [Countable R] (D : Set G')
    (hR : ∀ ρ ∈ R, MeasurePreserving (fun x => ρ * x) ν ν)
    (hD : NullMeasurableSet D ν)
    (hdisj : Pairwise fun ρ ρ' : R => AEDisjoint ν (ρ.1 • D) (ρ'.1 • D))
    (f : G' → ℂ) (hf : Continuous f)
    (hfin : ∫⁻ x in D, ∑' ρ : R, ‖f (ρ.1 * x)‖ₑ ∂ν < ⊤) :
    ∫ x in D, ∑' ρ : R, f (ρ.1 * x) ∂ν = ∫ x in ⋃ ρ : R, ρ.1 • D, f x ∂ν := by
  have hpre : ∀ ρ : R, (fun x => ρ.1 * x) ⁻¹' (ρ.1 • D) = D := fun ρ => by
    ext x; simp only [Set.mem_preimage]; exact Set.smul_mem_smul_set_iff
  have hemb : ∀ ρ : R, MeasurableEmbedding (fun x => ρ.1 * x) := fun ρ =>
    (MeasurableEquiv.mulLeft ρ.1).measurableEmbedding
  have hmeas : ∀ ρ : R, AEStronglyMeasurable (fun x => f (ρ.1 * x)) (ν.restrict D) := fun ρ =>
    (hf.comp (continuous_const_mul ρ.1)).aestronglyMeasurable
  have hone : ∀ ρ : R, ∫ x in D, f (ρ.1 * x) ∂ν = ∫ y in ρ.1 • D, f y ∂ν := fun ρ => by
    have := (hR ρ.1 ρ.2).setIntegral_preimage_emb (hemb ρ) f (ρ.1 • D)
    rwa [hpre] at this
  have honeL : ∀ ρ : R, ∫⁻ x in D, ‖f (ρ.1 * x)‖ₑ ∂ν = ∫⁻ y in ρ.1 • D, ‖f y‖ₑ ∂ν := fun ρ => by
    have := (hR ρ.1 ρ.2).setLIntegral_comp_preimage_emb (hemb ρ) (fun y => ‖f y‖ₑ) (ρ.1 • D)
    rwa [hpre] at this
  have hsumL : ∑' ρ : R, ∫⁻ x in D, ‖f (ρ.1 * x)‖ₑ ∂ν = ∫⁻ x in D, ∑' ρ : R, ‖f (ρ.1 * x)‖ₑ ∂ν :=
    (lintegral_tsum fun ρ => (hmeas ρ).enorm).symm
  have hint : IntegrableOn f (⋃ ρ : R, ρ.1 • D) ν := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    show ∫⁻ y in ⋃ ρ : R, ρ.1 • D, ‖f y‖ₑ ∂ν < ⊤
    calc ∫⁻ y in ⋃ ρ : R, ρ.1 • D, ‖f y‖ₑ ∂ν ≤ ∑' ρ : R, ∫⁻ y in ρ.1 • D, ‖f y‖ₑ ∂ν := lintegral_iUnion_le _ _
      _ = ∑' ρ : R, ∫⁻ x in D, ‖f (ρ.1 * x)‖ₑ ∂ν := by simp_rw [honeL]
      _ < ⊤ := by rw [hsumL]; exact hfin
  have h1 : ∫ x in D, ∑' ρ : R, f (ρ.1 * x) ∂ν = ∑' ρ : R, ∫ x in D, f (ρ.1 * x) ∂ν := by
    refine integral_tsum (fun ρ => hmeas ρ) ?_
    have : ∑' ρ : R, ∫⁻ x in D, ‖f (ρ.1 * x)‖ₑ ∂ν ≠ ⊤ := by rw [hsumL]; exact hfin.ne
    exact this
  have h2 : ∫ x in ⋃ ρ : R, ρ.1 • D, f x ∂ν = ∑' ρ : R, ∫ x in ρ.1 • D, f x ∂ν :=
    integral_iUnion_ae (s := fun ρ : R => ρ.1 • D) (fun ρ => nullMeas_smul_of_mp ν ρ.1 (hR ρ.1 ρ.2) D hD) hdisj hint
  rw [h1, h2]
  exact tsum_congr hone

theorem fd_union (μ : Measure G') [μ.IsMulLeftInvariant] (Γ H : Subgroup G') (hHΓ : H ≤ Γ) (R : Set G') [Countable R]
    (hRΓ : R ⊆ Γ) (hdec : ∀ γ ∈ Γ, ∃! ρ, ρ ∈ R ∧ ∃ h ∈ H, γ = h * ρ) (D : Set G') (hD : IsFundamentalDomain Γ D μ) :
    IsFundamentalDomain H (⋃ ρ : R, ρ.1 • D) μ where
  nullMeasurableSet := NullMeasurableSet.iUnion fun ρ =>
    nullMeas_smul_of_mp μ ρ.1 (measurePreserving_mul_left μ ρ.1) D hD.nullMeasurableSet
  ae_covers := by
    filter_upwards [hD.ae_covers] with x hx
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨ρ, ⟨hρR, h, hH, hdecomp⟩, -⟩ := hdec (γ⁻¹ : Γ).1 (γ⁻¹).2
    refine ⟨⟨h⁻¹, H.inv_mem hH⟩, Set.mem_iUnion.2 ⟨⟨ρ, hρR⟩, ?_⟩⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    have e : ρ⁻¹ * h⁻¹ = (γ : G') := by
      rw [← mul_inv_rev, ← hdecomp]; simp
    show ρ⁻¹ * (h⁻¹ * x) ∈ D
    rw [← mul_assoc, e]; exact hγ
  aedisjoint := by
    intro h₁ h₂ hne
    show AEDisjoint μ (h₁ • ⋃ ρ : R, ρ.1 • D) (h₂ • ⋃ ρ : R, ρ.1 • D)
    rw [Set.smul_set_iUnion, Set.smul_set_iUnion, AEDisjoint.iUnion_left_iff]
    intro ρ
    rw [AEDisjoint.iUnion_right_iff]
    intro ρ'
    let γ₁ : Γ := ⟨h₁.1 * ρ.1, Γ.mul_mem (hHΓ h₁.2) (hRΓ ρ.2)⟩
    let γ₂ : Γ := ⟨h₂.1 * ρ'.1, Γ.mul_mem (hHΓ h₂.2) (hRΓ ρ'.2)⟩
    have e1 : h₁ • (ρ.1 • D) = γ₁ • D := by
      show h₁.1 • (ρ.1 • D) = (h₁.1 * ρ.1) • D
      rw [smul_smul]
    have e2 : h₂ • (ρ'.1 • D) = γ₂ • D := by
      show h₂.1 • (ρ'.1 • D) = (h₂.1 * ρ'.1) • D
      rw [smul_smul]
    rw [e1, e2]
    refine hD.aedisjoint ?_
    intro heq
    have hv : h₁.1 * ρ.1 = h₂.1 * ρ'.1 := congrArg Subtype.val heq
    obtain ⟨ρ₀, -, huniq⟩ := hdec γ₁.1 γ₁.2
    have hρ : ρ.1 = ρ' := by
      have a1 := huniq ρ.1 ⟨ρ.2, h₁.1, h₁.2, rfl⟩
      have a2 := huniq ρ'.1 ⟨ρ'.2, h₂.1, h₂.2, hv⟩
      rw [a1, a2]
    apply hne
    apply Subtype.ext
    have := hv; rw [hρ] at this
    exact mul_right_cancel this
end gen
end ArtinGaloisProofs.MeanTestUnfolding
