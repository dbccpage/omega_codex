import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem fract_div_eq_emod_div_of_level_dvd (M' M'' r : ℕ) (hM'' : 0 < M'') (hr : M'' = M' * r) (x e : ℤ)
    (he : x * r ≡ e [ZMOD (M'' : ℤ)]) :
    Int.fract ((x : ℚ) / (M' : ℚ)) = ((e % (M'' : ℤ) : ℤ) : ℚ) / (M'' : ℚ) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hM'0 : M' ≠ 0 := by rintro rfl; simp at hr; omega
  have h1 : (x : ℚ) / (M' : ℚ) = ((x * r : ℤ) : ℚ) / ((M'' : ℕ) : ℚ) := by
    rw [hr]; push_cast
    field_simp
  rw [h1, Int.fract_div_intCast_eq_div_intCast_mod, he]

theorem sum_le_of_injective_of_sum_le_mul {ι κ : Type*} (T : Finset ι) (T' : Finset κ) (φ : ι → κ) (hinj : Set.InjOn φ T)
    (F : ι → ℚ) (G : κ → ℕ) (M c : ℕ) (hM : 0 < M)
    (hF : ∀ w ∈ T, φ w ∈ T' → F w = (G (φ w) : ℚ) / M) (hF0 : ∀ w ∈ T, φ w ∉ T' → F w = 0)
    (hG : ∑ z ∈ T', G z ≤ M * c) : ∑ w ∈ T, F w ≤ c := by
  classical
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have h1 : ∑ w ∈ T, F w = ∑ w ∈ T.filter (fun w => φ w ∈ T'), (G (φ w) : ℚ) / M := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun w => φ w ∈ T')]
    have h0 : ∑ w ∈ T.filter (fun w => ¬ φ w ∈ T'), F w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.mem_filter] at hw
      exact hF0 w hw.1 hw.2
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_filter] at hw
    exact hF w hw.1 hw.2
  have h2 : ∑ w ∈ T.filter (fun w => φ w ∈ T'), (G (φ w) : ℚ) = ∑ z ∈ (T.filter (fun w => φ w ∈ T')).image φ, (G z : ℚ) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have h3 : ∑ z ∈ (T.filter (fun w => φ w ∈ T')).image φ, (G z : ℚ) ≤ ∑ z ∈ T', (G z : ℚ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hw).2
  have h4 : ∑ z ∈ T', (G z : ℚ) ≤ (M : ℚ) * c := by exact_mod_cast hG
  rw [h1, ← Finset.sum_div, div_le_iff₀ hMq, h2]
  linarith

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
