import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_mem_and_eq_zero_or_inv_notMem {T : Type} [Field T] (W : ValuationSubring T) (b : T) :
    W.valuation b < 1 ↔ b ∈ W ∧ (b = 0 ∨ b⁻¹ ∉ W) := by
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff b).1 h.le, ?_⟩
    by_cases hb : b = 0
    · exact Or.inl hb
    · right
      intro hinv
      have h1 := (W.valuation_le_one_iff _).2 hinv
      rw [map_inv₀] at h1
      have hb0 : W.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
      have : 1 ≤ W.valuation b := (inv_le_one₀ (zero_lt_iff.2 hb0)).1 h1
      exact absurd h (not_lt.2 this)
  · rintro ⟨hW, h0 | hinv⟩
    · subst h0; simp
    · have hle := (W.valuation_le_one_iff b).2 hW
      refine lt_of_le_of_ne hle fun heq => hinv ?_
      apply (W.valuation_le_one_iff _).1
      rw [map_inv₀, heq, inv_one]

theorem valuation_ringHom_lt_one_iff_of_stable {T : Type} [Field T] (W : ValuationSubring T) (x : T →+* T)
    (hx : ∀ b, x b ∈ W ↔ b ∈ W) (b : T) : W.valuation (x b) < 1 ↔ W.valuation b < 1 := by
  rw [valuation_lt_one_iff_mem_and_eq_zero_or_inv_notMem, valuation_lt_one_iff_mem_and_eq_zero_or_inv_notMem, hx, ← map_inv₀, hx, map_eq_zero]

theorem eq_one_of_inertia_apply_unit_eq_mul {K T : Type} [Field K] [Field T] (κ : K →+* T) (W : ValuationSubring T)
    (x : T →+* T) (hx : ∀ b, x b ∈ W ↔ b ∈ W) (hκ : ∀ c, κ c ∈ W) (hxκ : ∀ c, x (κ c) = κ c)
    (u : T) (d ε : K) (hu : W.valuation u = 1) (hud : W.valuation (u - κ d) < 1)
    (hxu : x u = κ ε * u) : ε = 1 := by
  by_contra hne
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hu] at hud
    exact lt_irrefl _ hud
  have h1 : W.valuation (x (u - κ d)) < 1 := (valuation_ringHom_lt_one_iff_of_stable W x hx _).2 hud
  rw [map_sub, hxu, hxκ] at h1
  have h2 : W.valuation (κ ε * (u - κ d)) < 1 := by
    rw [map_mul]
    calc W.valuation (κ ε) * W.valuation (u - κ d) ≤ 1 * W.valuation (u - κ d) :=
          mul_le_mul_left ((W.valuation_le_one_iff _).2 (hκ ε)) _
      _ = W.valuation (u - κ d) := one_mul _
      _ < 1 := hud
  have h3 : W.valuation (κ (d * (1 - ε))) < 1 := by
    have : κ (d * (1 - ε)) = (κ ε * (u - κ d)) - (κ ε * u - κ d) := by
      rw [map_mul, map_sub, map_one]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  have hc : d * (1 - ε) ≠ 0 := mul_ne_zero hd (sub_ne_zero.2 (Ne.symm hne))
  have h4 : W.valuation (κ (d * (1 - ε))) = 1 := by
    apply le_antisymm ((W.valuation_le_one_iff _).2 (hκ _))
    have hinv := (W.valuation_le_one_iff _).2 (hκ (d * (1 - ε))⁻¹)
    rw [map_inv₀, map_inv₀] at hinv
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero κ).2 hc)))).1 hinv
  rw [h4] at h3
  exact lt_irrefl _ h3

theorem exists_valuation_sub_primitiveRoot_pow_lt_one {K T : Type} [Field K] [Field T] (κ : K →+* T) (W : ValuationSubring T)
    (l : ℕ) (hl : 0 < l) (ζ : K) (hζ : IsPrimitiveRoot ζ l) (w : T)
    (h : W.valuation (w ^ l - 1) < 1) : ∃ i : ℕ, W.valuation (w - κ (ζ ^ i)) < 1 := by
  classical
  have hζ' : IsPrimitiveRoot (κ ζ) l := hζ.map_of_injective κ.injective
  have hprod := congrArg (Polynomial.eval w) (Polynomial.X_pow_sub_one_eq_prod hl hζ')
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at hprod
  rw [hprod, map_prod] at h
  by_contra hno
  push Not at hno
  have hall : ∀ μ ∈ Polynomial.nthRootsFinset l (1 : T), 1 ≤ W.valuation (w - μ) := by
    intro μ hμ
    rw [Polynomial.mem_nthRootsFinset hl] at hμ
    have : NeZero l := ⟨hl.ne'⟩
    obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hμ
    rw [← hi, ← map_pow]
    exact hno i
  exact absurd h (not_lt.2 (Finset.one_le_prod' hall))

end G
end PadicSections
