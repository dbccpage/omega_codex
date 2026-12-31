import Mathlib

noncomputable section
namespace PadicSections
namespace G

theorem map_mem_valuationSubring_of_isIntegral {L T M : Type} [Field L] [Field T] [Field M] [Algebra L T]
    (W : ValuationSubring M) (g : L →+* M) (hg : ∀ a, g a ∈ W) (io : T →+* M)
    (hio : ∀ a, io (algebraMap L T a) = g a) (y : T) (hy : IsIntegral L y) : io y ∈ W := by
  classical
  let g' : L →+* W := g.codRestrict W.toSubring hg
  obtain ⟨p, hpm, hpy⟩ := hy
  have hint : IsIntegral W (io y) := by
    refine ⟨p.map g', hpm.map g', ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap W M).comp g' = io.comp (algebraMap L T) := by
      ext a; simp [g', hio]
    rw [this, ← Polynomial.hom_eval₂, hpy, map_zero]
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]; exact w.2

theorem valuation_lt_one_iff_mem_and_mul_ne_one {E : Type} [Field E] (W : ValuationSubring E) (x : E) :
    W.valuation x < 1 ↔ x ∈ W ∧ ∀ y ∈ W, x * y ≠ 1 := by
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff x).1 h.le, fun y hy hxy => ?_⟩
    have h1 := (W.valuation_le_one_iff y).2 hy
    have : W.valuation x * W.valuation y = 1 := by rw [← map_mul, hxy, map_one]
    have h2 : W.valuation x * W.valuation y < 1 :=
      lt_of_lt_of_le (mul_lt_one_of_lt_of_le h h1) le_rfl
    exact absurd this (ne_of_lt h2)
  · rintro ⟨hx, hne⟩
    have h1 := (W.valuation_le_one_iff x).2 hx
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have hx0 : x ≠ 0 := by rintro rfl; simp at h
      have hi : x⁻¹ ∈ W := by
        rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]
      exact hne _ hi (mul_inv_cancel₀ hx0)

theorem valuation_comap_equiv_lt_one_iff {E E' : Type} [Field E] [Field E'] (e : E ≃+* E')
    (W : ValuationSubring E') (x : E) :
    (W.comap e.toRingHom).valuation x < 1 ↔ W.valuation (e x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_mul_ne_one, valuation_lt_one_iff_mem_and_mul_ne_one]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy hxy => hne (e.symm y) ?_ ?_⟩
    · show e.toRingHom (e.symm y) ∈ W
      simpa using hy
    · apply e.injective; simpa using hxy
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy hxy => hne (e y) hy ?_⟩
    rw [← map_mul, hxy, map_one]

theorem valuationSubring_eq_of_le_of_lt_one {E : Type} [Field E] (V V' : ValuationSubring E) (h : V ≤ V')
    (hm : ∀ x, V.valuation x < 1 → V'.valuation x < 1) : V = V' := by
  apply le_antisymm h
  intro x hx
  by_contra hxV
  have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
  have hi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
  have h1 : V.valuation x⁻¹ < 1 := by
    rw [valuation_lt_one_iff_mem_and_mul_ne_one]
    refine ⟨hi, fun y hy hxy => hxV ?_⟩
    have : y = x := by
      field_simp at hxy
      rw [← hxy]
    rw [← this]; exact hy
  have h2 := (valuation_lt_one_iff_mem_and_mul_ne_one V' x⁻¹).1 (hm _ h1)
  exact h2.2 x hx (inv_mul_cancel₀ hx0)

end G
end PadicSections
