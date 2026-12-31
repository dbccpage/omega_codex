import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem zero_lt_valuation_of_isUnif (V : HPlace K F) {t : F} (ht : IsUnif V t) :
    0 < V.1.valuation t := by
  rcases eq_or_ne (V.1.valuation t) 0 with h | h
  · exact absurd h (Voc_unif_ne_zero V ht)
  · exact zero_lt_iff.2 h

theorem valuation_uniformizer_zpow_le_iff₃ (V : HPlace K F) {t : F} (ht : IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_valuation_of_isUnif V ht) ht.1

theorem inL_zero₃ (D : HDiv K F) : InL D (0 : F) := fun V t _ => by simp

theorem inL_add₅ (D : HDiv K F) {f g : F} (hf : InL D f) (hg : InL D g) : InL D (f + g) :=
  fun V t ht => (V.1.valuation.map_add f g).trans (max_le (hf V t ht) (hg V t ht))

theorem inL_smul₂ (D : HDiv K F) (c : K) {f : F} (hf : InL D f) : InL D (c • f) :=
  fun V t ht => by
    rw [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (hf V t ht)

theorem inL_of_mem_LSp₂ {D : HDiv K F} {f : F} (hf : f ∈ LSp D) : InL D f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact inL_zero₃ D
  | add x y _ _ hx hy => exact inL_add₅ D hx hy
  | smul c x _ hx => exact inL_smul₂ D c hx

theorem mem_of_InL {D : HDiv K F} {f : F} (hf : InL D f) : f ∈ LSp D :=
  Submodule.subset_span hf

theorem one_InL {D : HDiv K F} (hD : 0 ≤ D) : InL D (1 : F) := fun V t ht => by
  rw [map_one]
  have h0 : -(D V) ≤ 0 := neg_nonpos.2 (hD V)
  have := (valuation_uniformizer_zpow_le_iff₃ V ht 0 (-(D V))).2 h0
  simpa using this

end V
end PadicSections

namespace PadicSections
namespace V

open B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem const_of_finrank {D : HDiv K F} (hD : 0 ≤ D) (h1 : Module.finrank K (LSp D) = 1)
    {f : F} (hf : f ∈ LSp D) : ∃ c : K, f = algebraMap K F c := by
  have : FiniteDimensional K (LSp D) := Module.finite_of_finrank_eq_succ h1
  have hle : K ∙ (1 : F) ≤ LSp D :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_of_InL (one_InL hD))
  have hr : Module.finrank K (K ∙ (1 : F)) = 1 := finrank_span_singleton one_ne_zero
  have heq : K ∙ (1 : F) = LSp D := Submodule.eq_of_le_of_finrank_eq hle (by rw [hr, h1])
  rw [← heq, Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩

theorem place_valuation_algebraMap_eq_one₂₆ (V : HPlace K F) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) := h3.symm
    _ ≤ V.1.valuation (algebraMap K F c) * 1 := by gcongr
    _ = _ := mul_one _

theorem divisor_eq_zero_of_isDivOf_const (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {c : K} (hc : c ≠ 0)
    {N : HDiv K F} (hN : IsDivOf K F (algebraMap K F c) N) : N = 0 := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := hN V t ht
  rw [place_valuation_algebraMap_eq_one₂₆ V hc] at h
  have h0 : V.1.valuation t ^ (N V) = V.1.valuation t ^ (0 : ℤ) := by rw [← h, zpow_zero]
  have a := (valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 h0.le
  have b := (valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 h0.ge
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem le_of_InL (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {f : F} {P D : HDiv K F}
    (hP : IsDivOf K F f P) (hf : InL D f) : 0 ≤ P + D := by
  intro V
  obtain ⟨t, ht⟩ := hu V
  have h := hf V t ht
  rw [hP V t ht, valuation_uniformizer_zpow_le_iff₃ V ht] at h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
  omega

theorem InL_of_le {f : F} {P D : HDiv K F} (hP : IsDivOf K F f P) (hle : 0 ≤ P + D) :
    InL D f := by
  intro V t ht
  rw [hP V t ht, valuation_uniformizer_zpow_le_iff₃ V ht]
  have := hle V
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this
  omega

end V
end PadicSections
