import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.StripExponentialBound

def PolyStrip (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), ∀ u : ℂ, a ≤ u.re → u.re ≤ b → ‖f u‖ ≤ C * (1 + |u.im|) ^ n

theorem polyStrip_mul {f g : ℂ → ℂ} {a b : ℝ} (hf : PolyStrip f a b) (hg : PolyStrip g a b) :
    PolyStrip (fun u => f u * g u) a b := by
  obtain ⟨C₁, n₁, h₁⟩ := hf
  obtain ⟨C₂, n₂, h₂⟩ := hg
  refine ⟨max C₁ 0 * max C₂ 0, n₁ + n₂, fun u ha hb => ?_⟩
  have hy : 0 ≤ 1 + |u.im| := by positivity
  rw [norm_mul, pow_add]
  calc ‖f u‖ * ‖g u‖ ≤ (max C₁ 0 * (1 + |u.im|) ^ n₁) * (max C₂ 0 * (1 + |u.im|) ^ n₂) := by
        apply mul_le_mul
        · exact (h₁ u ha hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy _))
        · exact (h₂ u ha hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy _))
        · exact norm_nonneg _
        · exact mul_nonneg (le_max_right _ _) (pow_nonneg hy _)
    _ = _ := by ring

theorem polyStrip_const (c : ℂ) (a b : ℝ) : PolyStrip (fun _ => c) a b :=
  ⟨‖c‖, 0, fun u _ _ => by simp⟩

theorem polyStrip_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {a b : ℝ}
    (h : ∀ i ∈ s, PolyStrip (f i) a b) : PolyStrip (fun u => ∏ i ∈ s, f i u) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyStrip_const 1 a b
  | insert j s hj ih =>
    have e : (fun u => ∏ i ∈ insert j s, f i u) = fun u => f j u * ∏ i ∈ s, f i u := by
      funext u; rw [Finset.prod_insert hj]
    rw [e]
    exact polyStrip_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polyStrip_of_bd {f : ℂ → ℂ} {a b : ℝ} (h : ∃ C : ℝ, ∀ u : ℂ, a ≤ u.re → ‖f u‖ ≤ C) :
    PolyStrip f a b := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, 0, fun u ha _ => by simpa using hC u ha⟩

theorem polyStrip_shift {E : ℂ → ℂ}
    (hE : ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * (1 + |s.im|) ^ N)
    (a b : ℝ) : PolyStrip (fun u => E (1 / 2 + u)) a b := by
  obtain ⟨C, N, h⟩ := hE (1 / 2 + a) (1 / 2 + b)
  refine ⟨C, N, fun u ha hb => ?_⟩
  have := h (1 / 2 + u) (by simp; linarith) (by simp; linarith)
  simpa using this

theorem polyStrip_of_mul {G H P : ℂ → ℂ} (hG : Continuous G) (hPG : ∀ u, P u * G u = H u) {T₀ : ℝ}
    (hP : ∀ u : ℂ, T₀ ≤ |u.im| → 1 ≤ ‖P u‖) {a b : ℝ} (hH : PolyStrip H a b) : PolyStrip G a b := by
  obtain ⟨C, n, hC⟩ := hH
  have hK : IsCompact (Set.Icc a b ×ℂ Set.Icc (-T₀) T₀) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max (max C M) 0, n, fun u ha hb => ?_⟩
  have hy : 1 ≤ (1 + |u.im|) ^ n := one_le_pow₀ (by linarith [abs_nonneg u.im])
  by_cases ht : T₀ ≤ |u.im|
  · have h1 : ‖G u‖ ≤ ‖H u‖ := by
      rw [← hPG u, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (hP u ht)
    exact h1.trans ((hC u ha hb).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
  · rw [not_le] at ht
    have hu : u ∈ Set.Icc a b ×ℂ Set.Icc (-T₀) T₀ := by
      refine ⟨⟨ha, hb⟩, ?_⟩
      rw [abs_lt] at ht
      exact ⟨ht.1.le, ht.2.le⟩
    have h2 := hM u hu
    calc ‖G u‖ ≤ max (max C M) 0 := h2.trans ((le_max_right _ _).trans (le_max_left _ _))
      _ ≤ max (max C M) 0 * (1 + |u.im|) ^ n := le_mul_of_one_le_right (le_max_right _ _) hy

end ArtinGaloisProofs.StripExponentialBound
