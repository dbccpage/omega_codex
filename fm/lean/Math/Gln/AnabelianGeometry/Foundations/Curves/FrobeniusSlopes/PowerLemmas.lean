import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.PowerStatement

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (V : PadicSections.B.HPlace K F)

theorem qPw_exists_small : ∃ a : F, a ≠ 0 ∧ V.1.valuation a < 1 := by
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h; push_neg at h; exact V.2.2 (eq_top_iff.2 fun a _ => h a)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
  have h1 : 1 < V.1.valuation a := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
  rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1

theorem qPw_unif_ne_zero {u : F} (hu : PadicSections.B.IsUnif V u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha0, ha⟩ := qPw_exists_small V
  have := hu.2 a ha
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact ha0 this

theorem qPw_unif_val_ne_zero {u : F} (hu : PadicSections.B.IsUnif V u) : V.1.valuation u ≠ 0 := by
  rw [Ne, Valuation.zero_iff]; exact qPw_unif_ne_zero V hu

theorem qPw_unif_eq {u u' : F} (hu : PadicSections.B.IsUnif V u) (hu' : PadicSections.B.IsUnif V u') : V.1.valuation u = V.1.valuation u' :=
  le_antisymm (hu'.2 u hu.1) (hu.2 u' hu'.1)

theorem qPw_zpow_le_iff {u : F} (hu : PadicSections.B.IsUnif V u) (a b : ℤ) : V.1.valuation u ^ a ≤ V.1.valuation u ^ b ↔ b ≤ a := by
  have h0 : V.1.valuation u ≠ 0 := qPw_unif_val_ne_zero V hu
  have h1 : V.1.valuation u < 1 := hu.1
  constructor
  · intro h
    by_contra hab; push_neg at hab
    have : V.1.valuation u ^ b < V.1.valuation u ^ a := by
      have hpos : 0 < V.1.valuation u := zero_lt_iff.2 h0
      exact zpow_lt_zpow_right_of_lt_one₀ hpos h1 hab
    exact absurd h (not_le.2 this)
  · intro h
    have hpos : 0 < V.1.valuation u := zero_lt_iff.2 h0
    exact zpow_le_zpow_right_of_le_one₀ hpos h1.le h

theorem og_iff_le_of_valuation_eq_zpow {u f : F} {D : ℤ} (hu : PadicSections.B.IsUnif V u) (hf : V.1.valuation f = V.1.valuation u ^ D) (n : ℤ) : FunctionFieldLFunctionRoots₂.Og V f n ↔ n ≤ D := by
  constructor
  · intro h; have := h u hu; rw [hf] at this; exact (qPw_zpow_le_iff V hu _ _).1 this
  · intro h t ht; rw [hf, ← qPw_unif_eq V hu ht]; exact (qPw_zpow_le_iff V hu _ _).2 h

theorem og_mul_add {f g : F} {a b : ℤ} (hf : FunctionFieldLFunctionRoots₂.Og V f a) (hg : FunctionFieldLFunctionRoots₂.Og V g b) : FunctionFieldLFunctionRoots₂.Og V (f * g) (a + b) := by
  intro t ht
  rw [map_mul, zpow_add₀ (qPw_unif_val_ne_zero V ht)]
  exact mul_le_mul' (hf t ht) (hg t ht)

theorem inL_of_mem_riemannRochSpace₃ {D : PadicSections.B.HDiv K F} {s : F} (hs : s ∈ PadicSections.B.LSp D) : PadicSections.B.InL D s := by
  unfold PadicSections.B.LSp at hs
  induction hs using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t _; simp
  | add x y _ _ hx hy => intro V t ht; exact (V.1.valuation.map_add x y).trans (max_le (hx V t ht) (hy V t ht))
  | smul a x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap K F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
    exact (mul_le_of_le_one_left' hc).trans (hx V t ht)

end

end FrobeniusSlopes
end G
end PadicSections
