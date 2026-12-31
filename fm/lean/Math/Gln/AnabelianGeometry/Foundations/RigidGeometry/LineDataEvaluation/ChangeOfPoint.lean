import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.G.LocalCurveModels
section A
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem const_series_mem_A (s : ℂ_[l]) : C.c s ∈ C.A := by
  rw [(C.ft _).1]; intro j n
  have hco : ∀ p, po (C.co (C.c s)) p = 0 := by
    intro p; simp only [po, C.cs]
    rw [if_neg (by omega)]
  simp only [hco, zero_mul]
  convert hasSum_zero using 1
  rw [C.cs, C.cs]; split_ifs <;> simp_all

theorem norm_const_series_le (s : ℂ_[l]) : ‖C.c s‖ ≤ ‖s‖ := by
  rw [C.nr _ _ (norm_nonneg s)]
  intro j i; rw [C.cs]; split_ifs <;> simp

end A

section B
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem inverse_chord_slope_mul_eq {x₀ y₀ x₁ y₁ la : ℂ_[l]} (h0 : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - la)) (h1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la))
    (hy : y₁ + y₀ ≠ 0) :
    (x₁ - x₀) / (y₁ + y₀) * (y₁ + y₀) = x₁ - x₀ ∧
    (x₁ - x₀) / (y₁ + y₀) * (x₁ ^ 2 + x₁ * x₀ + x₀ ^ 2 - (1 + la) * (x₁ + x₀) + la) = y₁ - y₀ := by
  have k1 : (x₁ - x₀) / (y₁ + y₀) * (y₁ + y₀) = x₁ - x₀ := div_mul_cancel₀ _ hy
  refine ⟨k1, mul_right_cancel₀ hy ?_⟩
  linear_combination (x₁ ^ 2 + x₁ * x₀ + x₀ ^ 2 - (1 + la) * (x₁ + x₀) + la) * k1 - h1 + h0

theorem changeOfPoint_mul_generator {x y a b : K} {x₀ y₀ x₁ y₁ la : ℂ_[l]} (hc : y ^ 2 = x * (x - 1) * (x - C.c la))
    (h0 : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - la)) (h1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la)) (hy : y₁ + y₀ ≠ 0)
    (ha : (x - C.c x₀) * a = 1) (hb : (x - C.c x₁) * b = 1) :
    (1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * a) * ((y + C.c y₁) * b) =
      (y + C.c y₀) * a - C.c ((x₁ - x₀) / (y₁ + y₀)) * (x + C.c (x₀ + x₁ - 1 - la)) := by
  obtain ⟨k1, k2⟩ := inverse_chord_slope_mul_eq h0 h1 hy
  set μ := (x₁ - x₀) / (y₁ + y₀)
  have k1' := congrArg C.c k1
  have k2' := congrArg C.c k2
  have h1' := congrArg C.c h1
  simp only [map_mul, map_add, map_sub, map_pow, map_one] at k1' k2' h1' ⊢
  have hE : (x - C.c x₀ - C.c μ * (y + C.c y₀)) * (y + C.c y₁) - (y + C.c y₀) * (x - C.c x₁) +
      C.c μ * (x + (C.c x₀ + C.c x₁ - 1 - C.c la)) * (x - C.c x₀) * (x - C.c x₁) = 0 := by
    linear_combination (-C.c μ) * hc + (-x + C.c x₁) * k2' + (-y - C.c y₁) * k1' + C.c μ * h1'
  linear_combination (a * b) * hE + (-b * (y + C.c y₁) - C.c μ * (x + (C.c x₀ + C.c x₁ - 1 - C.c la)) * b * (x - C.c x₁)) * ha +
    (a * (y + C.c y₀) - C.c μ * (x + (C.c x₀ + C.c x₁ - 1 - C.c la))) * hb

end B

section C
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem norm_inverse_chord_slope_lt_one {x₀ y₀ x₁ y₁ : ℂ_[l]} (hy : ‖y₁ + y₀‖ = 1) (hd : ‖x₁ - x₀‖ < 1) : ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1 := by
  rw [norm_div, hy, div_one]; exact hd

theorem span_changeOfPoint_mul_generators {x y a b : K} {x₀ y₀ x₁ y₁ la : ℂ_[l]} (hxA : x ∈ C.A) (hx : ‖x‖ ≤ 1) (hc : y ^ 2 = x * (x - 1) * (x - C.c la))
    (h0 : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - la)) (h1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - la)) (hy : ‖y₁ + y₀‖ = 1)
    (hd : ‖x₁ - x₀‖ < 1) (hx0 : ‖x₀‖ ≤ 1) (hx1 : ‖x₁‖ ≤ 1) (hla : ‖la‖ ≤ 1)
    (ha : (x - C.c x₀) * a = 1) (hb : (x - C.c x₁) * b = 1) :
    Submodule.span C.A (Set.range ![1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * a,
        (1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * a) * ((y + C.c y₁) * b)]) =
      Submodule.span C.A (Set.range ![1, (y + C.c y₀) * a]) := by
  have : IsUltrametricDist K := C.um.1
  have : IsUltrametricDist ℂ_[l] := C.ul.1
  have hsm : ∀ u v : ℂ_[l], ‖u - v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
    rw [sub_eq_add_neg, ← norm_neg v]; exact IsUltrametricDist.norm_add_le_max _ _
  have hy0 : y₁ + y₀ ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hid := changeOfPoint_mul_generator C hc h0 h1 hy0 ha hb
  set μ := (x₁ - x₀) / (y₁ + y₀)
  have hμ : ‖μ‖ < 1 := norm_inverse_chord_slope_lt_one hy hd
  have hs : ‖x₀ + x₁ - 1 - la‖ ≤ 1 := by
    refine (hsm _ _).trans (max_le ?_ hla)
    refine (hsm _ _).trans (max_le ?_ (by simp))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx0 hx1)
  have hL : ‖x + C.c (x₀ + x₁ - 1 - la)‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ((norm_const_series_le C _).trans hs))
  have hM : ∀ i j, (!![0, -C.c μ; -(C.c μ * (x + C.c (x₀ + x₁ - 1 - la))), 0] : Matrix (Fin 2) (Fin 2) K) i j ∈ C.toCe.A ∧
      ‖(!![0, -C.c μ; -(C.c μ * (x + C.c (x₀ + x₁ - 1 - la))), 0] : Matrix (Fin 2) (Fin 2) K) i j‖ < 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨zero_mem _, by simp⟩
    · refine ⟨neg_mem (const_series_mem_A C μ), ?_⟩
      show ‖(-C.c μ : K)‖ < 1
      rw [norm_neg]; exact (norm_const_series_le C μ).trans_lt hμ
    · refine ⟨neg_mem (mul_mem (const_series_mem_A C μ) (add_mem hxA (const_series_mem_A C _))), ?_⟩
      show ‖(-(C.c μ * (x + C.c (x₀ + x₁ - 1 - la))) : K)‖ < 1
      rw [norm_neg]
      calc ‖C.c μ * (x + C.c (x₀ + x₁ - 1 - la))‖ ≤ ‖C.c μ‖ * ‖x + C.c (x₀ + x₁ - 1 - la)‖ := norm_mul_le _ _
        _ ≤ ‖μ‖ * 1 := mul_le_mul (norm_const_series_le C μ) hL (norm_nonneg _) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hμ
    · exact ⟨zero_mem _, by simp⟩
  rw [← span_one_add_matrix_eq_span C.toCe ![1, (y + C.c y₀) * a] _ hM]
  congr 2
  funext i
  fin_cases i
  · simp [Fin.sum_univ_two]; ring
  · simp [Fin.sum_univ_two]; rw [hid]; simp only [map_add, map_sub, map_neg, map_one]; ring

theorem principalUnit_changeOfPoint {y a : K} {x₀ y₀ x₁ y₁ : ℂ_[l]} (hy : ‖y₁ + y₀‖ = 1) (hd : ‖x₁ - x₀‖ < 1) (hg : ‖(y + C.c y₀) * a‖ ≤ 1) :
    U1 (1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * a) := by
  unfold U1
  have : 1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * a - 1 = -(C.c ((x₁ - x₀) / (y₁ + y₀)) * ((y + C.c y₀) * a)) := by ring
  rw [this, norm_neg]
  calc _ ≤ ‖C.c ((x₁ - x₀) / (y₁ + y₀))‖ * ‖(y + C.c y₀) * a‖ := norm_mul_le _ _
    _ ≤ ‖(x₁ - x₀) / (y₁ + y₀)‖ * 1 := mul_le_mul (norm_const_series_le C _) hg (norm_nonneg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact norm_inverse_chord_slope_lt_one hy hd

end C
end PadicSections.G.LocalCurveModels.Q
