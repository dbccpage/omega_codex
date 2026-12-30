import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.NormalizedCombination

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem combination_eq_const_mul_unit (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (E : IntermediateField K Ω) {s₁ s₂ : Sp Ω} {u₁ u₂ : ValuationSubring C.F} {rd₁ : u₁ →+* C.F}
    {rd₂ : u₂ →+* C.F} {rp₁ rp₂ : C.CurvePlace₂ → C.CurvePlace₂} (hR₁ : C.IsCurveReductionAlong (k0 K k Ω) s₁ u₁ rd₁ rp₁)
    (hR₂ : C.IsCurveReductionAlong (k0 K k Ω) s₂ u₂ rd₂ rp₂) (hTo : ∀ a ∈ E, ∀ b, s₁.SpecializesTo₂ a b ↔ s₂.SpecializesTo₂ a b)
    {y : C.F} (hy : IsFiniteCombination C E ⊥ y) (hy0 : y ≠ 0) :
    ∃ c ∈ E, c ≠ 0 ∧ ∃ (y' : C.F) (h₁ : y' ∈ u₁) (h₂ : y' ∈ u₂), y = algebraMap Ω C.F c * y' ∧
      IsUnit (⟨y', h₁⟩ : u₁) ∧ IsUnit (⟨y', h₂⟩ : u₂) ∧ rd₁ ⟨y', h₁⟩ = rd₂ ⟨y', h₂⟩ := by
  obtain ⟨ι, _, a, x, ha, hx, rfl⟩ := hy
  obtain ⟨ι', _, a', x', ha', hx', hli, heq⟩ :=
    exists_linearIndependent_sum_smul_eq placeDivisorFirstStatement_holds hp hU C hC E ⊥ bot_le _ ι rfl a x ha hx
  rw [heq] at hy0 ⊢
  have hex : ∃ i, a' i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hy0 (by simp [hno])
  obtain ⟨j, hj0, hjw⟩ := exists_div_mem_valuationSubring s₁.w a' hex
  set b : ι' → Ω := fun i => a' i / a' j with hb
  have hbE : ∀ i, b i ∈ E := fun i => div_mem (ha' i) (ha' j)
  have hb₁ : ∀ i, b i ∈ s₁.w := hjw
  have hb₂ : ∀ i, b i ∈ s₂.w := fun i => (specialization_residue_eq_of_to_iff hTo (hbE i) (hb₁ i)).1
  have hbj : b j = 1 := div_self hj0
  have hx0 : ∀ i, x' i ∈ C.F₀ := fun i => functionsOver_bot_le_baseFunctionField₂ C hC (hx' i)
  obtain ⟨h₁, e₁, hu₁⟩ := normalized_combination_isUnit hR₁ b x' hx0 hli hb₁ j hbj
  obtain ⟨h₂, e₂, hu₂⟩ := normalized_combination_isUnit hR₂ b x' hx0 hli hb₂ j hbj
  refine ⟨a' j, ha' j, hj0, _, h₁, h₂, ?_, hu₁, hu₂, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
    congr 2
    rw [hb]; field_simp
  · rw [e₁, e₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(specialization_residue_eq_of_to_iff hTo (hbE i) (hb₁ i)).2]

theorem algebraMap_mem_reduction_iff {C : Cv K Ω} {L0 : IntermediateField K Ω} {s : Sp Ω}
    {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp)
    (c : Ω) : algebraMap Ω C.F c ∈ u ↔ c ∈ s.w := by
  rw [← hR.1]; rfl

theorem reduction_const_mul_div {C : Cv K Ω} {L0 : IntermediateField K Ω} {s : Sp Ω}
    {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp)
    {c : Ω} (hc : c ∈ s.w) {N' M' : C.F} (hN : N' ∈ u) (hM : M' ∈ u) (hMu : IsUnit (⟨M', hM⟩ : u))
    {f : C.F} (hf : f = algebraMap Ω C.F c * N' * M'⁻¹) :
    ∃ h : f ∈ u, rd ⟨f, h⟩ = algebraMap Ω C.F (s.ρ ⟨c, hc⟩) * rd ⟨N', hN⟩ * (rd ⟨M', hM⟩)⁻¹ := by
  obtain ⟨hc', ec⟩ := hR.2.2.1 c hc
  obtain ⟨hMi, eMi⟩ := reduction_inv₂ (rd := rd) hM hMu
  have hfu : f ∈ u := hf ▸ mul_mem (mul_mem hc' hN) hMi
  refine ⟨hfu, ?_⟩
  have : (⟨f, hfu⟩ : u) = ⟨_, hc'⟩ * ⟨N', hN⟩ * ⟨M'⁻¹, hMi⟩ := Subtype.ext (by simp [hf])
  rw [this, map_mul, map_mul, ec, eMi]

end

end PadicSections.G.Mv
