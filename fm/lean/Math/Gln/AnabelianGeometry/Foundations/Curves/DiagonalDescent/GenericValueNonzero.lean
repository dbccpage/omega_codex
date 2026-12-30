import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ExponentUniqueness

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem specialization_sub {Ω : Type} [Field Ω] (s : Sp Ω) {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a - a') (b - b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  refine ⟨sub_mem ha ha', ?_⟩
  have : (⟨a - a', sub_mem ha ha'⟩ : s.w) = ⟨a, ha⟩ - ⟨a', ha'⟩ := rfl
  rw [this, map_sub]

theorem specialization_div_pow_cases {Ω : Type} [Field Ω] (s : Sp Ω) {δ ψ c : Ω} (hδw : δ ∈ s.w) (hδ0 : δ ≠ 0)
    (hδr : s.SpecializesTo₂ δ 0) {j' : ℤ} (hj' : s.SpecializesTo₂ (ψ / δ ^ j') c) (hc : c ≠ 0) (j : ℕ) (hψ : ψ / δ ^ j ∈ s.w) :
    ∃ n : ℕ, j' = n ∧ j ≤ n ∧ (j < n → s.SpecializesTo₂ (ψ / δ ^ j) 0 ∧ ψ / δ ^ (j + 1) ∈ s.w) ∧
      (n = j → s.SpecializesTo₂ (ψ / δ ^ j) c) := by
  by_cases hlt : j' < (j : ℤ)
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (j : ℤ) = j' + ((m + 1 : ℕ) : ℤ) := ⟨((j : ℤ) - j' - 1).toNat, by omega⟩
    have hpow : δ ^ j = δ ^ j' * δ ^ (m + 1) := by
      rw [← zpow_natCast δ j, hm, zpow_add₀ hδ0, zpow_natCast]
    have hj0 : δ ^ j' ≠ 0 := zpow_ne_zero _ hδ0
    have e : ψ / δ ^ j' = ψ / δ ^ j * δ ^ (m + 1) := by
      rw [hpow]; field_simp
    have h1 : s.SpecializesTo₂ (ψ / δ ^ j) (s.ρ ⟨_, hψ⟩) := ⟨hψ, rfl⟩
    have h2 := PadicSections.G.SpecializationOfTerms.to_mul s h1 (PadicSections.G.SpecializationOfTerms.to_pow s hδr (m + 1))
    rw [← e, zero_pow (Nat.succ_ne_zero m), mul_zero] at h2
    exact hc (PadicSections.G.SpecializationOfTerms.to_uniq s hj' h2)
  · push Not at hlt
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j' = n := ⟨j'.toNat, by omega⟩
    have hjn : j ≤ n := by exact_mod_cast hlt
    rw [zpow_natCast] at hj'
    refine ⟨n, rfl, hjn, fun hjlt => ?_, fun hnj => by subst hnj; exact hj'⟩
    have hd0 : δ ^ j ≠ 0 := pow_ne_zero _ hδ0
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = j + (r + 1) := ⟨n - j - 1, by omega⟩
    have e1 : ψ / δ ^ j = ψ / δ ^ (j + (r + 1)) * δ ^ (r + 1) := by
      rw [pow_add]; field_simp
    have e2 : ψ / δ ^ (j + 1) = ψ / δ ^ (j + (r + 1)) * δ ^ r := by
      rw [show j + (r + 1) = (j + 1) + r by omega, pow_add]; field_simp; ring
    refine ⟨?_, ?_⟩
    · have h2 := PadicSections.G.SpecializationOfTerms.to_mul s hj' (PadicSections.G.SpecializationOfTerms.to_pow s hδr (r + 1))
      rw [← e1, zero_pow (Nat.succ_ne_zero r), mul_zero] at h2
      exact h2
    · rw [e2]; exact mul_mem hj'.1 (pow_mem hδw _)

theorem value_ne_zero_at_genericPoint {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hcj : C.HasLaurentCoefficients)
    (hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t) (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P)
    (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) (hf0 : f ≠ 0) : C.vl P f ≠ 0 := by
  intro h0
  have hs := PadicSections.G.valuation_sub_value_lt_one_of_uniformizer C hcj hun P (PadicSections.G.mem_place_of_genericPoint C L P hP f hf)
  rw [h0, map_zero, sub_zero, valuation_eq_one_at_genericPoint₂ C L P hP f hf hf0] at hs
  exact lt_irrefl _ hs

end PadicSections.G.Mv
