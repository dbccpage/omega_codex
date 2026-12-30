import Mathlib
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeriodTestFunction

section gen
variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G'] [BorelSpace G']

theorem slide (μ : Measure G') (Γ : Subgroup G') [Countable Γ] (D A : Set G')
    (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ γ ∈ Γ, MeasurePreserving (fun x => γ * x) μ μ)
    (Z h : G') (hZ : MeasurePreserving (fun x => Z * x) μ μ) (hh : MeasurePreserving (fun x => x * h) μ μ)
    (hZc : ∀ γ ∈ Γ, Z * γ = γ * Z)
    (hA : ∀ γ ∈ Γ, ∀ x, γ * x ∈ A ↔ x ∈ A) (hAT : ∀ x, Z * x * h ∈ A ↔ x ∈ A)
    (f : G' → ℂ) (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) :
    ∫ x in D ∩ A, f (Z * x * h) ∂μ = ∫ x in D ∩ A, f x ∂μ := by
  let T : G' ≃ᵐ G' := (MeasurableEquiv.mulLeft Z).trans (MeasurableEquiv.mulRight h)
  have hTx : ∀ x, T x = Z * x * h := fun x => rfl
  have hT : MeasurePreserving T μ μ := hh.comp hZ
  have hsemi : ∀ γ : Γ, Function.Semiconj T.symm (fun x => γ • x) (fun x => γ • x) := by
    intro γ x
    apply T.injective
    rw [T.apply_symm_apply]
    show γ.1 * x = T (γ.1 * T.symm x)
    rw [hTx]
    have e : T (T.symm x) = x := T.apply_symm_apply x
    rw [hTx] at e
    symm
    calc Z * (γ.1 * T.symm x) * h = γ.1 * (Z * T.symm x * h) := by
          rw [← mul_assoc, hZc γ.1 γ.2, mul_assoc, mul_assoc, mul_assoc]
      _ = γ.1 * x := by rw [e]
  have hD' : IsFundamentalDomain Γ (T.symm ⁻¹' D) μ :=
    hD.preimage_of_equiv hT.symm.quasiMeasurePreserving Function.bijective_id hsemi
  have hpre : T ⁻¹' (T.symm ⁻¹' D ∩ A) = D ∩ A := by
    ext x
    show T.symm (T x) ∈ D ∧ T x ∈ A ↔ x ∈ D ∧ x ∈ A
    rw [T.symm_apply_apply, hTx, hAT]
  have step1 : ∫ x in D ∩ A, f (Z * x * h) ∂μ = ∫ x in T.symm ⁻¹' D ∩ A, f x ∂μ := by
    have := hT.setIntegral_preimage_emb T.measurableEmbedding f (T.symm ⁻¹' D ∩ A)
    rw [hpre] at this
    exact this
  let ν := μ.restrict A
  have hinv : SMulInvariantMeasure Γ G' ν := ⟨fun γ s hs => by
    have hm : MeasurableSet ((fun x => γ • x) ⁻¹' s) := (measurable_const_smul γ) hs
    show μ.restrict A _ = μ.restrict A s
    rw [Measure.restrict_apply hm, Measure.restrict_apply hs]
    have e : (fun x => γ • x) ⁻¹' s ∩ A = (fun x => γ.1 * x) ⁻¹' (s ∩ A) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Subgroup.smul_def, smul_eq_mul, hA γ.1 γ.2]
    rw [e]
    exact (hΓ γ.1 γ.2).measure_preimage_emb (MeasurableEquiv.mulLeft γ.1).measurableEmbedding _⟩
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have r1 : ∀ E : Set G', NullMeasurableSet E μ → ∫ x in E ∩ A, f x ∂μ = ∫ x in E, f x ∂ν := by
    intro E hE
    show _ = ∫ x, f x ∂((μ.restrict A).restrict E)
    rw [Measure.restrict_restrict₀ (hE.mono_ac hac)]
  rw [step1, r1 _ hD'.nullMeasurableSet, r1 _ hD.nullMeasurableSet]
  exact (hD'.mono hac).setIntegral_eq (hD.mono hac) fun γ x => by
    rw [Subgroup.smul_def, smul_eq_mul]; exact hf γ.1 γ.2 x
end gen
end ArtinGaloisProofs.PeriodTestFunction
