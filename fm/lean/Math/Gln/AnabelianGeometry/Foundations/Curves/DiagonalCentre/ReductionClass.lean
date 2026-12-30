import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TwistedReductionFixed
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.ThetaTranslates

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem specialization_to_unique {Ω : Type} [Field Ω] (s : Sp Ω) {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') :
    b = b' := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  rw [← hb, ← hb']

theorem reduction_sub_mem_lattice_of_section_values {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hPs : ThetaFunctionFourthStatement) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (Y Z : T.M)
    (H : ∀ (n : ℕ) (B : Fin n → T.M), (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) → ∑ i, B i = 0 → T.ThetaTranslateProduct B Y ≠ 0 →
      T.ThetaTranslateProduct B Z ≠ 0 → ∀ f ∈ T.Sec (k0 K k Ω) n 0, s.SpecializesTo₂ (f Y / T.ThetaTranslateProduct B Y) (f Z / T.ThetaTranslateProduct B Z)) :
    T.red s Y - Z ∈ T.Λ := by
  obtain ⟨m, hm, hpm⟩ : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
    by_cases h2 : p = 2
    · subst h2; exact ⟨3, by simp, by norm_num⟩
    · refine ⟨2, by simp, fun hd => h2 ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
  obtain ⟨N, ψ, hψ, -, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hm2 : 2 ≤ m ^ 2 := by
    have : 2 ≤ m := by rcases Finset.mem_insert.1 hm with rfl | hm' <;> simp_all
    nlinarith
  obtain ⟨B, hB, hsum, hD⟩ := exists_translates_sum_zero_theta_ne_zero hp hT {Y, Z, T.red s Y} (m ^ 2) hm2
  have hDY : T.ThetaTranslateProduct B Y ≠ 0 := hD Y (by simp)
  have hDZ : T.ThetaTranslateProduct B Z ≠ 0 := hD Z (by simp)
  have hDr : T.ThetaTranslateProduct B (T.red s Y) ≠ 0 := hD _ (by simp)
  refine hsep Z (T.red s Y) (T.ThetaTranslateProduct B (T.red s Y) / T.ThetaTranslateProduct B Z) fun j => ?_
  have hR := ((hψ j) B hB hsum).2 s Y hs hDr
  have hH := H (m ^ 2) B hB hsum hDY hDZ (ψ j) (hψ j)
  have e := specialization_to_unique s hR hH
  field_simp at e
  rw [div_mul_eq_mul_div, eq_div_iff hDZ]
  linear_combination e

theorem reductionAtTwistedSpecialization_of (hPs : ThetaFunctionFourthStatement) : ReductionAtTwistedSpecialization := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT s σ Y hs hσ
  refine reduction_sub_mem_lattice_of_section_values hp hU hT hPs (TwistedSpecialization s σ) (twistedSpecialization_ov s σ _ hs hσ) Y (T.red s (σ • Y)) ?_
  intro n B hB hsum hDY hDZ f hf
  have hRg := hf B hB hsum
  rw [twistedSpecialization_to_iff]
  have e1 : σ (f Y / T.ThetaTranslateProduct B Y) = f (σ • Y) / T.ThetaTranslateProduct B (σ • Y) := ((hRg.1 Y hDY).2.2 σ hσ).symm
  rw [e1]
  exact hRg.2 s (σ • Y) hs hDZ

end PadicSections.G
