import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

section Gen
variable {F : Type*} [Field F] (A : ValuationSubring F)

theorem valuation_le_iff_mul_inv_mem₃ {a b : F} (hb : b ≠ 0) :
    A.valuation a ≤ A.valuation b ↔ a * b⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
  have h0 : 0 < A.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  rw [mul_inv_le_iff₀ h0, one_mul]

theorem valuation_lt_one_iff_mem_and_inv_not_mem₅ {a : F} (ha : a ≠ 0) :
    A.valuation a < 1 ↔ a ∈ A ∧ a⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < A.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
  rw [inv_le_one₀ h0]
  constructor
  · intro h; exact ⟨h.le, not_le.2 h⟩
  · rintro ⟨_, h2⟩; exact not_le.1 h2

theorem valuation_le_zpow_iff_mul_zpow_neg_mem {a b : F} (hb : b ≠ 0) (m : ℤ) :
    A.valuation a ≤ A.valuation b ^ m ↔ a * b ^ (-m) ∈ A := by
  rw [← map_zpow₀, valuation_le_iff_mul_inv_mem₃ A (zpow_ne_zero m hb), zpow_neg]

end Gen

section Pl
universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem place_exists_not_mem (V : B.HPlace K F) : ∃ a : F, a ∉ V.1 := by
  by_contra h
  push Not at h
  exact V.2.2 (eq_top_iff.2 fun a _ => h a)

theorem uniformizer_ne_zero₆ {V : B.HPlace K F} {t : F} (ht : B.IsUnif V t) : t ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := place_exists_not_mem V
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have hi : a⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem a).resolve_left ha
  have hlt : V.1.valuation a⁻¹ < 1 :=
    (valuation_lt_one_iff_mem_and_inv_not_mem₅ V.1 (inv_ne_zero ha0)).2 ⟨hi, by rwa [inv_inv]⟩
  have := ht.2 _ hlt
  rw [h0, map_zero] at this
  exact (inv_ne_zero ha0) ((Valuation.zero_iff _).1 (le_antisymm this bot_le))

theorem valuation_eq_of_uniformizers {V : B.HPlace K F} {t t' : F} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem inRiemannRoch_iff_mul_uniformizer_zpow_mem (u : B.HPlace K F → F) (hu : ∀ V, B.IsUnif V (u V)) (D : B.HDiv K F) (f : F) :
    B.InL D f ↔ ∀ V, f * u V ^ (D V) ∈ V.1 := by
  constructor
  · intro h V
    have := (valuation_le_zpow_iff_mul_zpow_neg_mem V.1 (uniformizer_ne_zero₆ (hu V)) _).1 (h V (u V) (hu V))
    rwa [neg_neg] at this
  · intro h V t ht
    rw [valuation_eq_of_uniformizers ht (hu V), valuation_le_zpow_iff_mul_zpow_neg_mem V.1 (uniformizer_ne_zero₆ (hu V)), neg_neg]
    exact h V

def poleBoundSubmodule (D : B.HDiv K F) : Submodule K F where
  carrier := {f | B.InL D f}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun {a b} ha hb V t ht =>
    le_trans (V.1.valuation.map_add a b) (max_le (ha V t ht) (hb V t ht))
  smul_mem' := fun c a ha V t ht => by
    simp only [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

theorem mem_riemannRochSpace_iff₄ (D : B.HDiv K F) (f : F) : f ∈ B.LSp D ↔ B.InL D f := by
  have : B.LSp D = poleBoundSubmodule D := Submodule.span_eq (poleBoundSubmodule D)
  rw [this]; rfl

end Pl

end G
end PadicSections
