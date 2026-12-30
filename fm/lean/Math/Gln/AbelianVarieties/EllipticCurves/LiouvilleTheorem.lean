import Mathlib

namespace Map

theorem map_add_of_generic {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A → B)
    (hφ : (Set.range φ).Infinite) (h : ∀ a b, φ a ≠ φ b → φ a ≠ -φ b → φ (a + b) = φ a + φ b)
    (a b : A) : φ (a + b) = φ a + φ b := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hφ.exists_notMem_finite
    (Set.toFinite {φ a, -φ a, φ b - φ a, -φ b - φ a, φ (a + b), -φ (a + b)})
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, eq_sub_iff_add_eq] at ht
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ht
  have e := h t a h₁ h₂
  apply add_left_cancel (a := φ t)
  rw [← h t _ h₅ h₆, ← add_assoc, h _ b (e ▸ h₃) (e ▸ h₄), e, add_assoc]

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_pole {x : F} (hx : Transcendental K x) :
    ∃ O : ValuationSubring F, O.valuation.IsTrivialOn K ∧ 1 < O.valuation x := by
  obtain ⟨O, hO, hxO⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure K F).toSubring) (x := x) fun h => hx (IsIntegral.isAlgebraic h)
  have h (c : K) : O.valuation (algebraMap K F c) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (hO isIntegral_algebraMap)
  refine ⟨O, ⟨fun c hc => (h c).antisymm ?_⟩, not_le.1 (mt (O.valuation_le_one_iff _).1 hxO)⟩
  have := h c⁻¹
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff])] at this

theorem eq_zero_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    [v.IsTrivialOn K] {f : F} (hf : IsAlgebraic K f) (h : v f < 1) : f = 0 :=
  of_not_not fun h0 => Valuation.transcendental_of_ne_one K f h0 h.ne hf

end Map
