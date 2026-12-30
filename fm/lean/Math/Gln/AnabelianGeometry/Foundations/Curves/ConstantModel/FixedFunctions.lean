import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedSpan

noncomputable section

open Classical

namespace PadicSections.G.LiftFixedField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LiftFixedSpan

theorem fix : PadicSections.G.ConstantModelReduction.Fix := by
  intro p k Ω _ _ _ hp hU C hC f hf
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have htr := hU.2.2.2
  have hF0 : ∀ z ∈ C.F₀, z ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun z hz => Subfield.subset_closure (Or.inl hz)
  suffices hf0 : f ∈ C.F₀ from hF0 f hf0
  set S := Algebra.adjoin Ω (C.F₀ : Set C.F) with hS
  have hfT : f ∈ C.FunctionSubfieldOver ⊤ := by rw [hC.2.2.2.2.1]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 hfT
  have hle : Subring.closure ((C.F₀ : Set C.F) ∪
      algebraMap Ω C.F '' ((⊤ : IntermediateField k Ω) : Set Ω)) ≤ S.toSubring := by
    apply Subring.closure_le.2
    rintro z (hz | ⟨w, _, rfl⟩)
    · exact Algebra.subset_adjoin hz
    · exact Subalgebra.algebraMap_mem _ w
  have haS : a ∈ S := hle ha
  have hbS : b ∈ S := hle hb
  by_cases hb0 : b = 0
  · rw [← hab, hb0, div_zero]
    exact C.F₀.zero_mem
  have hfb : f * b ∈ S := by rw [← hab, div_mul_cancel₀ _ hb0]; exact haS
  let P : ℕ → Prop := fun n => ∃ b' : C.F, b' ≠ 0 ∧ f * b' ∈ S ∧
    ∃ (μ : Fin n → Ω) (d : Fin n → C.F), (∀ i, d i ∈ C.F₀) ∧ b' = ∑ i, μ i • d i
  have hex : ∃ n, P n := by
    obtain ⟨n, μ, d, hd, hbe⟩ := rep_of_mem C hbS
    exact ⟨n, b, hb0, hfb, μ, d, hd, hbe⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ P m := fun m hm => Nat.find_min hex hm
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hspec
    obtain ⟨b', hb'0, _, μ, d, _, hbe⟩ := hspec
    exact hb'0 (by rw [hbe]; simp)
  rw [hm] at hspec
  have hPm : ¬ P m := hmin m (by omega)
  obtain ⟨b', hb'0, hfb', μ, d, hd, hbe⟩ := hspec
  have hμ0 : μ 0 ≠ 0 := by
    intro h0
    apply hPm
    refine ⟨b', hb'0, hfb', fun i => μ i.succ, fun i => d i.succ, fun i => hd _, ?_⟩
    rw [hbe, Fin.sum_univ_succ, h0, zero_smul, zero_add]
  set μ' : Fin (m + 1) → Ω := fun i => (μ 0)⁻¹ * μ i with hμ'
  set b₁ : C.F := ∑ i, μ' i • d i with hb₁
  have hb₁e : b₁ = (μ 0)⁻¹ • b' := by
    rw [hbe, Finset.smul_sum, hb₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hμ', mul_smul]
  have hb₁0 : b₁ ≠ 0 := by
    rw [hb₁e]
    exact smul_ne_zero (inv_ne_zero hμ0) hb'0
  have hfb₁ : f * b₁ ∈ S := by
    rw [hb₁e, mul_smul_comm]
    exact Subalgebra.smul_mem _ hfb' _
  have hμ'0 : μ' 0 = 1 := by rw [hμ']; exact inv_mul_cancel₀ hμ0
  have hb₁fix : ∀ σ : Ω ≃ₐ[k] Ω, (C.lift σ).σ b₁ = b₁ := by
    intro σ
    by_contra hne
    apply hPm
    refine ⟨(C.lift σ).σ b₁ - b₁, sub_ne_zero.2 hne, ?_, fun i => σ (μ' i.succ) - μ' i.succ,
      fun i => d i.succ, fun i => hd _, ?_⟩
    · have h1 : (C.lift σ).σ (f * b₁) = f * (C.lift σ).σ b₁ := by rw [map_mul, hf σ]
      rw [mul_sub, ← h1]
      exact Subalgebra.sub_mem _ (lift_mem C hC σ hfb₁) hfb₁
    · rw [hb₁, act C hC σ μ' d hd, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, hμ'0, map_one,
        ← sub_smul, sub_self, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul]
  have hb₁S : b₁ ∈ S := by rw [hb₁]; exact mem_of_rep C μ' d hd
  have hb₁F : b₁ ∈ C.F₀ := fix_span C hC htr hb₁S hb₁fix
  have ha₁F : f * b₁ ∈ C.F₀ := fix_span C hC htr hfb₁ (fun σ => by rw [map_mul, hf σ, hb₁fix σ])
  have : f = (f * b₁) / b₁ := by rw [mul_div_cancel_right₀ _ hb₁0]
  rw [this]
  exact C.F₀.div_mem ha₁F hb₁F

theorem partB : PadicSections.G.ConstantModelReduction.PartB := PadicSections.G.ConstantModelOfFixedField.partB_of_fix fix

end PadicSections.G.LiftFixedField
