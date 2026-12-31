import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields

theorem valuation_eq_one_of_pow_eq_one₁₅ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {n : ℕ} (hn : V.valuation n = 1) {a : Ω} (ha : a ^ n = 1) :
    V.valuation a = 1 := by
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  have : V.valuation a ^ n = 1 := by rw [← map_pow, ha, map_one]
  exact (pow_eq_one_iff_left h0).1 this

theorem eq_one_of_pow_eq_one_of_valuation_sub_one_lt₃ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {n : ℕ} (hn : V.valuation n = 1) {a : Ω} (ha : a ^ n = 1)
    (h : V.valuation (a - 1) < 1) : a = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range n, a ^ i = 0 := by
    have := mul_geom_sum a n
    rw [ha, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hv := valuation_eq_one_of_pow_eq_one₁₅ V hn ha
  have hi : ∀ i : ℕ, V.valuation (a ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : a ^ (i + 1) - 1 = a * (a ^ i - 1) + (a - 1) := by ring
      rw [this]
      exact Valuation.map_add_lt _ (by rwa [map_mul, hv, one_mul]) h
  have : V.valuation (∑ i ∈ Finset.range n, (a ^ i - 1)) < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ => hi i
  rw [Finset.sum_sub_distrib, hs] at this
  simp [hn] at this

theorem eq_of_pow_eq_one_of_valuation_sub_lt_one₃ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {n : ℕ} (hn : V.valuation n = 1) {a b : Ω} (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h : V.valuation (b - a) < 1) : b = a := by
  have hv := valuation_eq_one_of_pow_eq_one₁₅ V hn ha
  have a0 : a ≠ 0 := by rintro rfl; simp at hv
  have : b / a = 1 := eq_one_of_pow_eq_one_of_valuation_sub_one_lt₃ V hn (by rw [div_pow, ha, hb, div_one]) (by
    rw [show b / a - 1 = (b - a) / a by field_simp, map_div₀, hv, div_one]; exact h)
  exact (div_eq_one_iff_eq a0).1 this

def TM' : Prop := ∀ (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (n : ℕ) (g σ : Ω ≃+* Ω), V.valuation (n : Ω) = 1 →
  (∀ x ∈ V, V.valuation (g x - x) < 1) → (∀ x, V.valuation (σ x) = V.valuation x) →
  (∀ a : Ω, a ^ n = 1 → g a = a) ∧
  ∀ r a b : Ω, r ≠ 0 → a ^ n = 1 → b ^ n = 1 → g r = a * r → (σ.symm.trans (g.trans σ)) r = b * r → b = σ a

example : TM' ↔ TM :=
  ⟨fun h Ω _ V g σ n r a b h1 h2 h3 => ⟨(h Ω V n g σ h1 h2 h3).1 a, (h Ω V n g σ h1 h2 h3).2 r a b⟩,
   fun h Ω _ V n g σ h1 h2 h3 => ⟨fun a => (h Ω V g σ n 0 a 0 h1 h2 h3).1, fun r a b => (h Ω V g σ n r a b h1 h2 h3).2⟩⟩

theorem tm : TM := by
  intro Ω _ V g σ n r a b hn hg hσ
  refine ⟨fun ha => eq_of_pow_eq_one_of_valuation_sub_lt_one₃ V hn ha (by rw [← map_pow, ha, map_one]) (hg a ((V.valuation_le_one_iff a).1 (valuation_eq_one_of_pow_eq_one₁₅ V hn ha).le)), ?_⟩
  intro r0 ha hb h1 h2
  have vr : V.valuation r ≠ 0 := by simpa using r0
  obtain ⟨u, hu⟩ : ∃ u, σ.symm r = u * r := ⟨σ.symm r / r, by field_simp⟩
  have vu : V.valuation u = 1 := by
    have := hσ (σ.symm r)
    rw [σ.apply_symm_apply, hu, map_mul] at this
    exact (mul_eq_right₀ vr).1 this.symm
  have hgu := hg u ((V.valuation_le_one_iff u).1 vu.le)
  have e : g u * a = σ.symm b * u := by
    have := congrArg σ.symm h2
    rw [σ.symm_apply_apply, map_mul, hu, map_mul, h1] at this
    apply mul_right_cancel₀ r0
    linear_combination this
  have : σ.symm b = a := by
    refine eq_of_pow_eq_one_of_valuation_sub_lt_one₃ V hn ha (by rw [← map_pow, hb, map_one]) ?_
    have h3 : (σ.symm b - a) * u = (g u - u) * a := by linear_combination -e
    have h4 := congrArg V.valuation h3
    rw [map_mul, map_mul, vu, valuation_eq_one_of_pow_eq_one₁₅ V hn ha, mul_one, mul_one] at h4
    rwa [h4]
  rw [← this, σ.apply_symm_apply]

end FinitelyGeneratedFields
end ProPGrothendieck
