import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.LevelImages
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Divisibility
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Rigidity.Specializations

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem basePointFree_family_galois_proportional (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {n N : ℕ} {A : T.M} {ψ : Fin N → T.M → Ω} (hB : IsBasePointFreeFamily k T n A ψ) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (Y : T.M) : ∃ c : Ω, ∀ j, ψ j (σ • Y) = c * σ (ψ j Y) := by
  have hC := (c0_of p K k Ω hp hU).1
  obtain ⟨B, hBf, hsum, hne⟩ := exists_decomposition_denominator_ne_zero hp hU T hT (k0 K k Ω) hC n hB.1 A {Y, σ • Y} hB.2.1
  have h1 : T.ThetaTranslateProduct B Y ≠ 0 := hne _ (by simp)
  have h2 : T.ThetaTranslateProduct B (σ • Y) ≠ 0 := hne _ (by simp)
  have h3 : σ (T.ThetaTranslateProduct B Y) ≠ 0 := (map_ne_zero σ).2 h1
  refine ⟨T.ThetaTranslateProduct B (σ • Y) / σ (T.ThetaTranslateProduct B Y), fun j => ?_⟩
  have hR := (((hB.2.2.1 j) B hBf hsum).1 Y h1).2.2 σ hσ
  simp only [map_div₀] at hR
  rw [div_eq_div_iff h2 h3] at hR
  field_simp
  linear_combination hR

theorem proportional_reduction_of_proportional (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {n n₀ N : ℕ} {A A₀ : T.M} {ψ ψ₀ : Fin N → T.M → Ω} (hB : IsBasePointFreeFamily k T n A ψ) (hB₀ : IsBasePointFreeFamily k T n₀ A₀ ψ₀)
    (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (X Y : T.M) (b : Ω) (hb : ∀ j, ψ j Y = b * ψ₀ j X) :
    ∃ c : Ω, ∀ j, ψ j (T.red s Y) = c * ψ₀ j (T.red s X) := by
  have hC := (c0_of p K k Ω hp hU).1
  obtain ⟨B, hBf, hsum, hne⟩ :=
    exists_decomposition_denominator_ne_zero hp hU T hT (k0 K k Ω) hC n hB.1 A {Y, T.red s Y} hB.2.1
  obtain ⟨B₀, hBf₀, hsum₀, hne₀⟩ :=
    exists_decomposition_denominator_ne_zero hp hU T hT (k0 K k Ω) hC n₀ hB₀.1 A₀ {X, T.red s X} hB₀.2.1
  have d1 : T.ThetaTranslateProduct B Y ≠ 0 := hne _ (by simp)
  have d2 : T.ThetaTranslateProduct B (T.red s Y) ≠ 0 := hne _ (by simp)
  have e1 : T.ThetaTranslateProduct B₀ X ≠ 0 := hne₀ _ (by simp)
  have e2 : T.ThetaTranslateProduct B₀ (T.red s X) ≠ 0 := hne₀ _ (by simp)
  have tY : ∀ j, s.SpecializesTo₂ (ψ j Y / T.ThetaTranslateProduct B Y) (ψ j (T.red s Y) / T.ThetaTranslateProduct B (T.red s Y)) := fun j =>
    ((hB.2.2.1 j) B hBf hsum).2 s Y hs d2
  have tX : ∀ j, s.SpecializesTo₂ (ψ₀ j X / T.ThetaTranslateProduct B₀ X) (ψ₀ j (T.red s X) / T.ThetaTranslateProduct B₀ (T.red s X)) := fun j =>
    ((hB₀.2.2.1 j) B₀ hBf₀ hsum₀).2 s X hs e2
  set β : Ω := b * T.ThetaTranslateProduct B₀ X / T.ThetaTranslateProduct B Y with hβ
  have hg : ∀ j, ψ j Y / T.ThetaTranslateProduct B Y = β * (ψ₀ j X / T.ThetaTranslateProduct B₀ X) := by
    intro j; rw [hb j, hβ]; field_simp
  obtain ⟨j₁, hj₁⟩ := hB.2.2.2 (T.red s Y)
  obtain ⟨j₂, hj₂⟩ := hB₀.2.2.2 (T.red s X)
  by_cases hw : β ∈ s.w
  · refine ⟨T.ThetaTranslateProduct B (T.red s Y) * s.ρ ⟨β, hw⟩ / T.ThetaTranslateProduct B₀ (T.red s X), fun j => ?_⟩
    have h1 := PadicSections.G.RigiditySpecializations.To_mul (⟨hw, rfl⟩ : s.SpecializesTo₂ β (s.ρ ⟨β, hw⟩)) (tX j)
    rw [← hg j] at h1
    have h2 := PadicSections.G.RigiditySpecializations.To_unique (tY j) h1
    rw [div_eq_iff d2] at h2
    rw [h2]; field_simp
  · exfalso
    have hwi : β⁻¹ ∈ s.w := (s.w.mem_or_inv_mem β).resolve_left hw
    have hβ0 : β ≠ 0 := by
      intro h0; apply hw; rw [h0]; exact s.w.zero_mem
    have hρ : s.ρ ⟨β⁻¹, hwi⟩ = 0 := by
      by_contra hne0
      have hu : IsUnit (s.ρ ⟨β⁻¹, hwi⟩) := isUnit_iff_ne_zero.2 hne0
      haveI := s.loc
      have hu' : IsUnit (⟨β⁻¹, hwi⟩ : s.w) := isUnit_of_map_unit s.ρ _ hu
      obtain ⟨v, hv⟩ := hu'.exists_right_inv
      have hv' : (β⁻¹ : Ω) * (v : Ω) = 1 := by
        have := congrArg (fun z : s.w => (z : Ω)) hv
        simpa using this
      have hvb : (v : Ω) = β := by
        rw [inv_mul_eq_one₀ hβ0] at hv'
        exact hv'.symm
      exact hw (hvb ▸ v.2)
    have hg' : ψ₀ j₂ X / T.ThetaTranslateProduct B₀ X = β⁻¹ * (ψ j₂ Y / T.ThetaTranslateProduct B Y) := by
      rw [hg j₂]; field_simp
    have h1 := PadicSections.G.RigiditySpecializations.To_mul (⟨hwi, rfl⟩ : s.SpecializesTo₂ β⁻¹ (s.ρ ⟨β⁻¹, hwi⟩)) (tY j₂)
    rw [← hg', hρ, zero_mul] at h1
    have h2 := PadicSections.G.RigiditySpecializations.To_unique (tX j₂) h1
    rw [div_eq_zero_iff] at h2
    rcases h2 with h | h
    · exact hj₂ h
    · exact e2 h

theorem basePointFree_translate_of_galoisFixed (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (hS0c : S0c) {n N : ℕ} {A : T.M} {ψ : Fin N → T.M → Ω} (hB : IsBasePointFreeFamily k T n A ψ) (c : T.M)
    (hc : T.IsFixedOverSubfield (k0 K k Ω) c) : IsBasePointFreeFamily k T n (A + n • c) (fun j X => ψ j (X + c)) := by
  have hC := (c0_of p K k Ω hp hU).1
  have hS := (hS0c p K k Ω hp hU h T hT (k0 K k Ω) hC).1
  refine ⟨hB.1, PadicSections.G.ThetaMultiplierRationality.isRationalPoint_add hB.2.1 (PadicSections.G.ThetaMultiplierRationality.isRationalPoint_nsmul hc n), fun j => ?_, fun X => ?_⟩
  · exact (hS n A c (ψ j) hB.1 hB.2.1 hc (hB.2.2.1 j)).1
  · exact hB.2.2.2 (X + c)

theorem exists_Fx_add_of_smul_sub_mem_Tn (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {ν : ℕ} (hpν : ¬ p ∣ ν) (Z : T.M)
    (hZ : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → σ • Z - Z ∈ T.TorsionPreimageSubgroup ν) :
    ∃ y ∈ T.Λ, T.IsFixedOverSubfield (k0 K k Ω) (Z + y) := by
  have hC0 := c0_of p K k Ω hp hU
  have hC := hC0.1
  have hfix := (hC0.2.1 (k0 K k Ω) hC).2
  have : IsAlgClosed (k0 K k Ω) := hC.1
  have hfl1 : T.fl (ν • Z) ≤ k0 K k Ω := by
    intro a ha
    apply hfix
    intro σ hσ
    refine hT.o5f (ν • Z) σ ?_ a ha
    have h1 := hZ σ hσ
    have h2 : σ • (ν • Z) - ν • Z = ν • (σ • Z - Z) := by rw [smul_sub, smul_comm]
    rw [h2]; exact h1
  have hfl : T.fl Z ≤ k0 K k Ω := by
    intro a ha
    have hs := hT.o12 ν hpν Z a ha
    have hal : IsAlgebraic (T.fl (ν • Z)) a := hs.isIntegral.isAlgebraic
    have hal2 := PadicSections.G.ZarhinThetaJacobians.isAlgebraic_of_intermediateField_le₄ _ _ hfl1 a hal
    exact PadicSections.G.ThetaMultiplierRationality.mem_of_int _ hal2.isIntegral
  exact hT.o6b _ hC Z hfl

end PadicSections.G.ZarhinThetaJacobians
