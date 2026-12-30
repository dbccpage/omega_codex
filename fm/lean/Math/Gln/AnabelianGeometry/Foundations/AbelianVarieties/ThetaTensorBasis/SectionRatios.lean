import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.Part01
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedElements.AdditiveClosure

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaQuotientRationality

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

def SectionRatioValues (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (a₀ : T.M) : Set Ω :=
  {x | ∃ (n : ℕ) (A : T.M) (f g : T.M → Ω), 2 ≤ n ∧ T.IsFixedOverSubfield L A ∧ f ∈ T.Sec L n A ∧ g ∈ T.Sec L n A ∧
    g a₀ ≠ 0 ∧ x = f a₀ / g a₀}

theorem fx_add_point {L : IntermediateField K Ω} {x y : T.M} (hx : T.IsFixedOverSubfield L x) (hy : T.IsFixedOverSubfield L y) :
    T.IsFixedOverSubfield L (x + y) := fun σ hσ => by rw [smul_add, hx σ hσ, hy σ hσ]

theorem one_sec (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (a₀ : T.M) :
    ∃ (n : ℕ) (A : T.M) (g : T.M → Ω), 2 ≤ n ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ g ∈ T.Sec (k0 K k Ω) n A ∧ g a₀ ≠ 0 := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hS := Products₂.s0a p K k Ω hp hU h T hT _ hk
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := by intro σ _; exact smul_zero _
  obtain ⟨B, hB, hsum, hne⟩ := hS.2.2.2 2 0 {a₀} le_rfl h0
  exact ⟨2, 0, T.ThetaTranslateProduct B, le_rfl, h0, hsum ▸ hS.1 2 B le_rfl hB, hne a₀ (Finset.mem_singleton_self _)⟩

theorem mul_mem_sectionRatioValues (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {a₀ x y : Ω} {b : T.M}
    (hx : x ∈ SectionRatioValues T (k0 K k Ω) b) (hy : y ∈ SectionRatioValues T (k0 K k Ω) b) : x * y ∈ SectionRatioValues T (k0 K k Ω) b := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hS := Products₂.s0a p K k Ω hp hU h T hT _ hk
  obtain ⟨n, A, f, g, hn, hA, hf, hg, hg0, rfl⟩ := hx
  obtain ⟨n', A', f', g', hn', hA', hf', hg', hg0', rfl⟩ := hy
  refine ⟨n + n', A + A', f * f', g * g', by omega, fx_add_point hA hA',
    hS.2.1 n n' A A' f f' hn hn' hA hA' hf hf', hS.2.1 n n' A A' g g' hn hn' hA hA' hg hg',
    by simp [hg0, hg0'], ?_⟩
  simp only [Pi.mul_apply]
  field_simp

theorem add_mem_sectionRatioValues (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {x y : Ω} {b : T.M}
    (hx : x ∈ SectionRatioValues T (k0 K k Ω) b) (hy : y ∈ SectionRatioValues T (k0 K k Ω) b) : x + y ∈ SectionRatioValues T (k0 K k Ω) b := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hS := Products₂.s0a p K k Ω hp hU h T hT _ hk
  obtain ⟨n, A, f, g, hn, hA, hf, hg, hg0, rfl⟩ := hx
  obtain ⟨n', A', f', g', hn', hA', hf', hg', hg0', rfl⟩ := hy
  have h1 := hS.2.1 n n' A A' f g' hn hn' hA hA' hf hg'
  have h2 := hS.2.1 n n' A A' g f' hn hn' hA hA' hg hf'
  refine ⟨n + n', A + A', fun X => (f * g') X + (g * f') X, g * g', by omega, fx_add_point hA hA',
    add_mem_sections T h1 h2, hS.2.1 n n' A A' g g' hn hn' hA hA' hg hg', by simp [hg0, hg0'], ?_⟩
  simp only [Pi.mul_apply]
  field_simp

theorem const_mem_sectionRatioValues (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (b : T.M) {c : Ω}
    (hc : c ∈ k0 K k Ω) : c ∈ SectionRatioValues T (k0 K k Ω) b := by
  obtain ⟨n, A, g, hn, hA, hg, hg0⟩ := one_sec hp hU hT b
  refine ⟨n, A, fun X => c * g X, g, hn, hA, const_mul_mem_sec T c hc hg, hg, hg0, ?_⟩
  field_simp

theorem inv_mem_sectionRatioValues {x : Ω} {b : T.M} (h0 : (0 : Ω) ∈ SectionRatioValues T (k0 K k Ω) b) (hx : x ∈ SectionRatioValues T (k0 K k Ω) b) :
    x⁻¹ ∈ SectionRatioValues T (k0 K k Ω) b := by
  obtain ⟨n, A, f, g, hn, hA, hf, hg, hg0, rfl⟩ := hx
  by_cases hf0 : f b = 0
  · rw [hf0, zero_div, inv_zero]; exact h0
  · exact ⟨n, A, g, f, hn, hA, hg, hf, hf0, by rw [inv_div]⟩

theorem qa_subset_sectionRatio_values (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (b : T.M) :
    ∀ x ∈ SectionRatioField₂ (k0 K k Ω) T b, x ∈ SectionRatioValues T (k0 K k Ω) b := by
  let S : IntermediateField K Ω :=
    { carrier := SectionRatioValues T (k0 K k Ω) b
      mul_mem' := fun hx hy => mul_mem_sectionRatioValues (a₀ := 0) hp hU hT hx hy
      one_mem' := const_mem_sectionRatioValues hp hU hT b (one_mem _)
      add_mem' := fun hx hy => add_mem_sectionRatioValues hp hU hT hx hy
      zero_mem' := const_mem_sectionRatioValues hp hU hT b (zero_mem _)
      algebraMap_mem' := fun c => const_mem_sectionRatioValues hp hU hT b (IntermediateField.algebraMap_mem _ c)
      inv_mem' := fun x hx => inv_mem_sectionRatioValues (const_mem_sectionRatioValues hp hU hT b (zero_mem _)) hx }
  have hle : SectionRatioField₂ (k0 K k Ω) T b ≤ S := by
    unfold SectionRatioField₂
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨n, A, f, f', hn, hA, hf, hf', hne, rfl⟩)
    · exact const_mem_sectionRatioValues hp hU hT b hx
    · exact ⟨n, A, f, f', hn, hA, hf, hf', hne, rfl⟩
  exact fun x hx => hle hx

theorem qf_statement_holds : ThetaTensorBasisPart01.CommonDenominatorSection := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT a₀ _ ι _ ρ hρ
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hS := Products₂.s0a p K k Ω hp hU h T hT _ hk
  have main : ∀ s : Finset ι, ∃ (n : ℕ) (A : T.M) (g : T.M → Ω) (f : ι → T.M → Ω), 2 ≤ n ∧
      T.IsFixedOverSubfield (k0 K k Ω) A ∧ g ∈ T.Sec (k0 K k Ω) n A ∧ g a₀ ≠ 0 ∧
      ∀ i ∈ s, f i ∈ T.Sec (k0 K k Ω) n A ∧ ρ i = f i a₀ / g a₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨n, A, g, hn, hA, hg, hg0⟩ := one_sec hp hU hT a₀
      exact ⟨n, A, g, fun _ => g, hn, hA, hg, hg0, by simp⟩
    | insert j s hj ih =>
      obtain ⟨n, A, g, f, hn, hA, hg, hg0, hf⟩ := ih
      obtain ⟨n', A', fj, gj, hn', hA', hfj, hgj, hgj0, hρj⟩ := qa_subset_sectionRatio_values hp hU hT a₀ _ (hρ j)
      refine ⟨n + n', A + A', g * gj, fun i => if i = j then g * fj else f i * gj, by omega,
        fx_add_point hA hA', hS.2.1 n n' A A' g gj hn hn' hA hA' hg hgj, by simp [hg0, hgj0], ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · refine ⟨by simpa using hS.2.1 n n' A A' g fj hn hn' hA hA' hg hfj, ?_⟩
        simp only [ite_true, Pi.mul_apply, hρj]
        field_simp
      · have hne : i ≠ j := fun e => hj (e ▸ hi')
        refine ⟨by simpa [hne] using hS.2.1 n n' A A' (f i) gj hn hn' hA hA' (hf i hi').1 hgj, ?_⟩
        simp only [if_neg hne, Pi.mul_apply, (hf i hi').2]
        field_simp
  obtain ⟨n, A, g, f, hn, hA, hg, hg0, hf⟩ := main Finset.univ
  exact ⟨n, A, g, f, hn, hA, hg, hg0, fun i => hf i (Finset.mem_univ i)⟩

end ThetaQuotientRationality

end PadicSections.G.Mv
