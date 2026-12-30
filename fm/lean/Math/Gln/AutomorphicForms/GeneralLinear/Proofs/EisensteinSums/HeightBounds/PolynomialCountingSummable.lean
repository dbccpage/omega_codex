import Mathlib

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightCounting

theorem cnt_sum {ι : Type} (f : ι → ℝ) (C : ℝ) (A : ℕ) (h1 : ∀ x, 1 ≤ f x)
    (hc : ∀ m : ℕ, 1 ≤ m → ∃ s : Finset ι, (s.card : ℝ) ≤ C * (m : ℝ) ^ A ∧ ∀ x, f x ≤ m → x ∈ s) :
    Summable fun x => (f x ^ (A + 2))⁻¹ := by
  have hC : 0 ≤ C := by
    obtain ⟨s, hs, -⟩ := hc 1 le_rfl
    have : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    simpa using this.trans hs
  have hg : Summable fun m : ℕ => C * 2 ^ (A + 2) * ((m : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.2 (by norm_num)).mul_left _
  have hg0 : ∀ m : ℕ, 0 ≤ C * 2 ^ (A + 2) * ((m : ℝ) ^ 2)⁻¹ := fun m => by positivity
  have hf0 : ∀ x, 0 < f x := fun x => zero_lt_one.trans_le (h1 x)
  refine summable_of_sum_le (c := ∑' m : ℕ, C * 2 ^ (A + 2) * ((m : ℝ) ^ 2)⁻¹)
    (fun x => inv_nonneg.2 (pow_nonneg (hf0 x).le _)) fun u => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image fun x => ⌈f x⌉₊) (g := fun x => ⌈f x⌉₊)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine le_trans (Finset.sum_le_sum fun m hm => ?_) (hg.sum_le_tsum _ fun m _ => hg0 m)
  obtain ⟨x0, -, hx0⟩ := Finset.mem_image.1 hm
  have hm1 : 1 ≤ m := by
    rw [← hx0]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (hf0 x0)).ne'
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨s, hs, hs'⟩ := hc m hm1
  have hsub : u.filter (fun x => ⌈f x⌉₊ = m) ⊆ s := fun x hx => by
    have := (Finset.mem_filter.1 hx).2
    exact hs' x (this ▸ Nat.le_ceil _)
  have hterm : ∀ x ∈ u.filter (fun x => ⌈f x⌉₊ = m), (f x ^ (A + 2))⁻¹ ≤ 2 ^ (A + 2) * ((m : ℝ) ^ (A + 2))⁻¹ := fun x hx => by
    have e := (Finset.mem_filter.1 hx).2
    have h2 : (m : ℝ) < f x + 1 := e ▸ Nat.ceil_lt_add_one (hf0 x).le
    have h3 : (m : ℝ) / 2 ≤ f x := by linarith [h1 x]
    have h4 : ((m : ℝ) / 2) ^ (A + 2) ≤ f x ^ (A + 2) := pow_le_pow_left₀ (by positivity) h3 _
    calc (f x ^ (A + 2))⁻¹ ≤ (((m : ℝ) / 2) ^ (A + 2))⁻¹ := inv_anti₀ (by positivity) h4
      _ = 2 ^ (A + 2) * ((m : ℝ) ^ (A + 2))⁻¹ := by rw [div_pow]; field_simp
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((u.filter (fun x => ⌈f x⌉₊ = m)).card : ℝ) ≤ C * (m : ℝ) ^ A :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hs
  calc _ ≤ C * (m : ℝ) ^ A * (2 ^ (A + 2) * ((m : ℝ) ^ (A + 2))⁻¹) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * 2 ^ (A + 2) * ((m : ℝ) ^ 2)⁻¹ := by rw [pow_add (m : ℝ)]; field_simp

end GeneralLinearForms.Proofs₂.HeightCounting
