import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ReductionOfQuotient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem reductions_agree_on_functionsOver {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (E : IntermediateField K Ω) {s₁ s₂ : Sp Ω}
    {u₁ u₂ : ValuationSubring C.F} {rd₁ : u₁ →+* C.F} {rd₂ : u₂ →+* C.F} {rp₁ rp₂ : C.CurvePlace₂ → C.CurvePlace₂}
    (hR₁ : C.IsCurveReductionAlong (k0 K k Ω) s₁ u₁ rd₁ rp₁) (hR₂ : C.IsCurveReductionAlong (k0 K k Ω) s₂ u₂ rd₂ rp₂)
    (hTo : ∀ a ∈ E, ∀ b, s₁.SpecializesTo₂ a b ↔ s₂.SpecializesTo₂ a b) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver E) :
    (f ∈ u₁ ↔ f ∈ u₂) ∧ ∀ (h₁ : f ∈ u₁) (h₂ : f ∈ u₂), rd₁ ⟨f, h₁⟩ = rd₂ ⟨f, h₂⟩ := by
  have hTo' : ∀ a ∈ E, ∀ b, s₂.SpecializesTo₂ a b ↔ s₁.SpecializesTo₂ a b := fun a ha b => (hTo a ha b).symm
  obtain ⟨N, M, hN, hM, hM0, rfl⟩ := exists_isFiniteCombination_eq_div C E ⊥ hf
  by_cases hN0 : N = 0
  · subst hN0
    simp only [zero_div]
    refine ⟨⟨fun _ => zero_mem _, fun _ => zero_mem _⟩, fun h₁ h₂ => ?_⟩
    have e1 : (⟨0, h₁⟩ : u₁) = 0 := rfl
    have e2 : (⟨0, h₂⟩ : u₂) = 0 := rfl
    rw [e1, e2, map_zero, map_zero]
  obtain ⟨cN, hcN, hcN0, N', hN₁, hN₂, eN, huN₁, huN₂, erN⟩ :=
    combination_eq_const_mul_unit hp hU hC E hR₁ hR₂ hTo hN hN0
  obtain ⟨cM, hcM, hcM0, M', hM₁, hM₂, eM, huM₁, huM₂, erM⟩ :=
    combination_eq_const_mul_unit hp hU hC E hR₁ hR₂ hTo hM hM0
  set c := cN / cM with hc
  have hcE : c ∈ E := div_mem hcN hcM
  have hM'0 : M' ≠ 0 := by rintro rfl; exact hM0 (by rw [eM, mul_zero])
  have hfe : N / M = algebraMap Ω C.F c * N' * M'⁻¹ := by
    rw [eN, eM, hc, map_div₀]
    have : algebraMap Ω C.F cM ≠ 0 := (map_ne_zero _).mpr hcM0
    field_simp
  have hmem : ∀ {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂},
      C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ∀ (hN' : N' ∈ u) (hM' : M' ∈ u), IsUnit (⟨N', hN'⟩ : u) →
      IsUnit (⟨M', hM'⟩ : u) → (N / M ∈ u ↔ c ∈ s.w) := by
    intro s u rd rp hR hN' hM' hNu hMu
    rw [← algebraMap_mem_reduction_iff hR c]
    obtain ⟨hNi, -⟩ := reduction_inv₂ (rd := rd) hN' hNu
    obtain ⟨hMi, -⟩ := reduction_inv₂ (rd := rd) hM' hMu
    constructor
    · intro h
      have : algebraMap Ω C.F c = N / M * M' * N'⁻¹ := by
        rw [hfe]
        have hN'0 : N' ≠ 0 := by rintro rfl; exact hN0 (by rw [eN, mul_zero])
        field_simp
      rw [this]; exact mul_mem (mul_mem h hM') hNi
    · intro h
      rw [hfe]; exact mul_mem (mul_mem h hN') hMi
  have hiff : N / M ∈ u₁ ↔ N / M ∈ u₂ := by
    rw [hmem hR₁ hN₁ hM₁ huN₁ huM₁, hmem hR₂ hN₂ hM₂ huN₂ huM₂]
    exact ⟨fun h => (specialization_residue_eq_of_to_iff hTo hcE h).1, fun h => (specialization_residue_eq_of_to_iff hTo' hcE h).1⟩
  refine ⟨hiff, fun h₁ h₂ => ?_⟩
  have hc₁ : c ∈ s₁.w := (hmem hR₁ hN₁ hM₁ huN₁ huM₁).mp h₁
  obtain ⟨hc₂, eρ⟩ := specialization_residue_eq_of_to_iff hTo hcE hc₁
  obtain ⟨hh₁, v₁⟩ := reduction_const_mul_div hR₁ hc₁ hN₁ hM₁ huM₁ hfe
  obtain ⟨hh₂, v₂⟩ := reduction_const_mul_div hR₂ hc₂ hN₂ hM₂ huM₂ hfe
  rw [show (⟨N / M, h₁⟩ : u₁) = ⟨N / M, hh₁⟩ from rfl, v₁,
    show (⟨N / M, h₂⟩ : u₂) = ⟨N / M, hh₂⟩ from rfl, v₂, eρ, erN, erM]

end PadicSections.G.Mv
