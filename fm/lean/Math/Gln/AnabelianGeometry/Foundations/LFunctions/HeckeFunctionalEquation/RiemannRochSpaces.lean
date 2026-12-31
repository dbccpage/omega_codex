import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_unif_pos₂ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) :
    0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem valuation_unif_zpow_le_iff₅ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  (zpow_right_strictAnti₀ (valuation_unif_pos₂ ht) ht.1).le_iff_ge

theorem valuation_unif_zpow_inj₃ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m = V.1.valuation t ^ n ↔ m = n :=
  (zpow_right_strictAnti₀ (valuation_unif_pos₂ ht) ht.1).injective.eq_iff

theorem isDivOf_unique_of_exists_unif₂ (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {a : K}
    {D E : B.HDiv ka K} (hD : B.IsDivOf ka K a D) (hE : B.IsDivOf ka K a E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have := (hD V t ht).symm.trans (hE V t ht)
  exact (valuation_unif_zpow_inj₃ ht _ _).1 this

def chosenDivisor (a : K) : B.HDiv ka K :=
  if h : ∃ D : B.HDiv ka K, B.IsDivOf ka K a D then h.choose else 0

theorem isDivOf_chosenDivisor (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {a : K}
    (ha : a ≠ 0) : B.IsDivOf ka K a (chosenDivisor (ka := ka) a) := by
  have h := hd a ha
  unfold chosenDivisor
  rw [dif_pos h]
  exact h.choose_spec

theorem isDivOf_mul₁₀ {a b : K} {D E : B.HDiv ka K} (ha : B.IsDivOf ka K a D)
    (hb : B.IsDivOf ka K b E) : B.IsDivOf ka K (a * b) (D + E) := by
  intro V t ht
  rw [map_mul, ha V t ht, hb V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₁₁ {a : K} {D : B.HDiv ka K} (ha : B.IsDivOf ka K a D) :
    B.IsDivOf ka K a⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, ha V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_zpow₅ {a : K} {D : B.HDiv ka K} (ha : B.IsDivOf ka K a D) (n : ℤ) :
    B.IsDivOf ka K (a ^ n) (n • D) := by
  intro V t ht
  rw [map_zpow₀, ha V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

theorem valuation_algebraMap_const_eq_one₁₂ (V : B.HPlace ka K) {c : ka} (hc : c ≠ 0) :
    V.1.valuation (algebraMap ka K c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < V.1.valuation (algebraMap ka K c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem inL_iff_nonneg_add (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {a : K}
    {E : B.HDiv ka K} (hE : B.IsDivOf ka K a E) (D : B.HDiv ka K) :
    B.InL D a ↔ 0 ≤ E + D := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hu V
    have := h V t ht
    rw [hE V t ht, valuation_unif_zpow_le_iff₅ ht] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
    omega
  · intro h V t ht
    rw [hE V t ht, valuation_unif_zpow_le_iff₅ ht]
    have := h V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this
    omega

def riemannRochSubmodule₂ (D : B.HDiv ka K) : Submodule ka K where
  carrier := {a | B.InL D a}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun {a b} ha hb V t ht => by
    simp only [Set.mem_ofPred_eq] at *
    exact (V.1.valuation.map_add _ _).trans (max_le (ha V t ht) (hb V t ht))
  smul_mem' := fun c a ha V t ht => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    have hc : V.1.valuation (algebraMap ka K c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

theorem riemannRochSpace_eq_riemannRochSubmodule (D : B.HDiv ka K) : B.LSp D = riemannRochSubmodule₂ D := by
  unfold B.LSp
  exact Submodule.span_eq (riemannRochSubmodule₂ D)

theorem mem_riemannRochSpace_iff_inL₄ (D : B.HDiv ka K) (a : K) : a ∈ B.LSp D ↔ B.InL D a := by
  rw [riemannRochSpace_eq_riemannRochSubmodule]; rfl

theorem inL_mono₃ {D D' : B.HDiv ka K} (h : D ≤ D') {a : K} (ha : B.InL D a) :
    B.InL D' a := by
  intro V t ht
  refine (ha V t ht).trans ?_
  rw [valuation_unif_zpow_le_iff₅ ht]
  have := h V
  omega

theorem one_mem_riemannRochSpace_zero : (1 : K) ∈ B.LSp (0 : B.HDiv ka K) := by
  rw [mem_riemannRochSpace_iff_inL₄]
  intro V t ht
  simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
