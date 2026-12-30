import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.WildInertia

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
variable {k : Type} [Field k] [CharZero k] {O : ValuationSubring (Kb k)}

theorem valuation_mul_sub_mul_lt_one₂ {x y z w : Kb k} (hx : O.valuation x ≤ 1) (hw : O.valuation w ≤ 1)
    (h1 : O.valuation (x - y) < 1) (h2 : O.valuation (z - w) < 1) : O.valuation (x * z - y * w) < 1 := by
  have e : x * z - y * w = x * (z - w) + w * (x - y) := by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right hx zero_le h2
  · exact mul_lt_one_of_nonneg_of_lt_one_right hw zero_le h1

theorem E_trans {x z : Kb k} (y : Kb k) (h1 : O.valuation (x - y) < 1) (h2 : O.valuation (y - z) < 1) :
    O.valuation (x - z) < 1 := by
  have := Valuation.map_add_lt _ h1 h2
  rwa [sub_add_sub_cancel] at this

theorem valuation_pow_sub_pow_lt_one₆ {x y : Kb k} (hx : O.valuation x ≤ 1) (hy : O.valuation y ≤ 1)
    (h : O.valuation (x - y) < 1) (n : ℕ) : O.valuation (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_lt_one₂ (by rw [map_pow]; exact pow_le_one₀ zero_le hx) hy ih h

theorem valuation_apply_div_eq_one_of_mem_decomposition {σ : AbsGaloisGroup₂ k} (hσ : σ ∈ Dec O) {a : Kb k} (ha : a ≠ 0) : O.valuation (σ a / a) = 1 := by
  rw [map_div₀, valuation_apply_eq_of_mem_decomposition hσ, div_self ((Valuation.ne_zero_iff _).2 ha)]

theorem valuation_apply_sub_lt_one_of_mem_inertia {τ : AbsGaloisGroup₂ k} (hτ : τ ∈ Inr O) {z : Kb k} (hz : O.valuation z ≤ 1) : O.valuation (τ z - z) < 1 :=
  hτ.2 z ((O.valuation_le_one_iff z).1 hz)

theorem inertia_quotient_congr_of_valuation_eq {τ : AbsGaloisGroup₂ k} (hτ : τ ∈ Inr O) {a b : Kb k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : O.valuation b = O.valuation a) : O.valuation (τ b / b - τ a / a) < 1 := by
  have h1 : O.valuation (b / a) = 1 := by rw [map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 ha)]
  have h2 : τ a ≠ 0 := by simpa using ha
  have e : τ b / b - τ a / a = (τ (b / a) - b / a) * (τ a / a) / (b / a) := by
    rw [map_div₀]
    field_simp
  rw [e, map_div₀, map_mul, h1, valuation_apply_div_eq_one_of_mem_decomposition hτ.1 ha, mul_one, div_one]
  exact valuation_apply_sub_lt_one_of_mem_inertia hτ h1.le

theorem inertia_quotient_pow_congr {τ : AbsGaloisGroup₂ k} (hτ : τ ∈ Inr O) {a : Kb k} (ha : a ≠ 0) (n : ℕ) :
    O.valuation ((τ ^ n) a / a - (τ a / a) ^ n) < 1 := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    have h1 := valuation_apply_div_eq_one_of_mem_decomposition ((Dec O).pow_mem hτ.1 n) ha
    have h2 : τ a ≠ 0 := by simpa using ha
    have e : (τ ^ (n + 1)) a / a = τ ((τ ^ n) a / a) * (τ a / a) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_div₀]
      field_simp
    rw [e, pow_succ]
    refine valuation_mul_sub_mul_lt_one₂ (by rw [valuation_apply_eq_of_mem_decomposition hτ.1, h1]) (valuation_apply_div_eq_one_of_mem_decomposition hτ.1 ha).le (E_trans _ (valuation_apply_sub_lt_one_of_mem_inertia hτ h1.le) ih) (by simp)

theorem conj_mem_inertia_of_mem_decomposition {φ τ : AbsGaloisGroup₂ k} (hφ : φ ∈ Dec O) (hτ : τ ∈ Inr O) : φ * τ * φ⁻¹ ∈ Inr O := by
  refine ⟨(Dec O).mul_mem ((Dec O).mul_mem hφ hτ.1) ((Dec O).inv_mem hφ), fun z hz => ?_⟩
  have e : (φ * τ * φ⁻¹) z - z = φ (τ (φ⁻¹ z) - φ⁻¹ z) := by
    rw [map_sub]
    congr 1
    exact (φ.apply_symm_apply z).symm
  rw [O.mem_nonunits_iff, e, valuation_apply_eq_of_mem_decomposition hφ]
  exact hτ.2 _ (((Dec O).inv_mem hφ z).1 hz)

theorem isWildInertiaElement_frobenius_conj_mul_pow_inv {q : ℕ} {φ τ : AbsGaloisGroup₂ k} (hφ : φ ∈ Dec O) (hf : ∀ z ∈ O, O.valuation (φ z - z ^ q) < 1)
    (hτ : τ ∈ Inr O) : isWildInertiaElement₂ O (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) := by
  have key : ∀ a : Kb k, a ≠ 0 → O.valuation ((φ * τ * φ⁻¹) a / a - (τ ^ q) a / a) < 1 := by
    intro a ha
    have hb : φ⁻¹ a ≠ 0 := by simpa using ha
    have h1 := valuation_apply_div_eq_one_of_mem_decomposition hτ.1 hb
    have e : (φ * τ * φ⁻¹) a / a = φ (τ (φ⁻¹ a) / φ⁻¹ a) := by
      rw [map_div₀]
      congr 1
      exact (φ.apply_symm_apply a).symm
    rw [e]
    refine E_trans _ (hf _ ((O.valuation_le_one_iff _).1 h1.le)) (E_trans ((τ a / a) ^ q) ?_ ?_)
    · exact valuation_pow_sub_pow_lt_one₆ h1.le (valuation_apply_div_eq_one_of_mem_decomposition hτ.1 ha).le (inertia_quotient_congr_of_valuation_eq hτ ha hb (valuation_apply_eq_of_mem_decomposition ((Dec O).inv_mem hφ) a)) q
    · rw [Valuation.map_sub_swap]
      exact inertia_quotient_pow_congr hτ ha q
  intro a ha
  have hb : (τ ^ q)⁻¹ a ≠ 0 := by simpa using ha
  have h1 := key _ hb
  have e : (τ ^ q) ((τ ^ q)⁻¹ a) = a := (τ ^ q).apply_symm_apply a
  rw [e, ← sub_div, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hb),
    valuation_apply_eq_of_mem_decomposition ((Dec O).inv_mem ((Dec O).pow_mem hτ.1 q))] at h1
  exact h1

end AbsoluteGrothendieck.ThricePuncturedLine
