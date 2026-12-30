import Mathlib
section
open Filter Topology
noncomputable section
namespace TwistedTraceFormula
def AbsAsm : Prop := ∀ (J K : ℕ → ℝ → ℂ) (G S : ℕ → ℂ) (η η' α β C₁ C₂ : ℝ) (k : ℕ),
  0 < η → 0 ≤ η' → η' < η → 0 ≤ β →
  (∀ m, ∀ᶠ T in atTop, K m T = G m) →
  (∀ m, Tendsto (fun T => J m T - K m T) atTop (𝓝 0)) →
  (∀ (m : ℕ) (T T' : ℝ), β * ((m : ℝ) + 1) ≤ T → T ≤ T' → ‖J m T - J m T'‖ ≤ C₁ * Real.exp (α * m) * Real.exp (-T)) →
  (∀ (m : ℕ) (T : ℝ), β * ((m : ℝ) + 1) ≤ T → ‖J m T - S m‖ ≤ C₁ * Real.exp (α * m) * Real.exp (-T) + C₂ * (1 + T) ^ k * η' ^ m) →
  ∃ C : ℝ, ∀ m : ℕ, ‖G m - S m‖ ≤ C * η ^ m
end TwistedTraceFormula
end
end
section

open Filter Topology
noncomputable section
namespace TwistedTraceFormula

theorem absAsm_polyGeom (k : ℕ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ((m : ℝ) + 1) ^ k * r ^ m ≤ B := by
  set s : ℝ := (r + 1) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hrs : r ≤ s := by rw [hs]; linarith
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (r := s) (by rw [abs_of_pos hs0]; exact hs1)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max (B / s) 0, le_max_right _ _, fun m => le_trans ?_ (le_max_left _ _)⟩
  have hm : (((m + 1 : ℕ) : ℝ)) ^ k * s ^ (m + 1) ≤ B := hB ⟨m, rfl⟩
  push_cast at hm
  rw [le_div_iff₀ hs0]
  calc ((m : ℝ) + 1) ^ k * r ^ m * s ≤ ((m : ℝ) + 1) ^ k * s ^ m * s := by
        gcongr
    _ = ((m : ℝ) + 1) ^ k * s ^ (m + 1) := by rw [pow_succ]; ring
    _ ≤ B := hm

theorem absAsm : AbsAsm := by
  intro J K G S η η' α β C₁ C₂ k hη h0 hlt hβ hK hJK hC hS
  have hlim : ∀ m, Tendsto (J m) atTop (𝓝 (G m)) := by
    intro m
    have h : Tendsto (fun T => (J m T - K m T) + K m T) atTop (𝓝 (0 + G m)) :=
      (hJK m).add (tendsto_const_nhds.congr' ((hK m).mono fun T h => h.symm))
    simpa using h
  have hG : ∀ (m : ℕ) (T : ℝ), β * ((m : ℝ) + 1) ≤ T →
      ‖J m T - G m‖ ≤ C₁ * Real.exp (α * m) * Real.exp (-T) := by
    intro m T hT
    exact le_of_tendsto ((tendsto_const_nhds.sub (hlim m)).norm)
      ((eventually_ge_atTop T).mono fun T' h => hC m T T' hT h)
  set A : ℝ := max β (max 0 (α - Real.log η)) with hA
  have hAβ : β ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAα : α - Real.log η ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨B, hB0, hB⟩ := absAsm_polyGeom k (η' / η) (div_nonneg h0 hη.le)
    ((div_lt_one hη).2 hlt)
  refine ⟨2 * max C₁ 0 + max C₂ 0 * ((1 + A) ^ k * B), fun m => ?_⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set T : ℝ := A * ((m : ℝ) + 1) with hTdef
  have hT : β * ((m : ℝ) + 1) ≤ T := mul_le_mul_of_nonneg_right hAβ (by linarith)
  have hT0 : 0 ≤ T := mul_nonneg hA0 (by linarith)
  have hηm : 0 ≤ η ^ m := by positivity
  set E : ℝ := Real.exp (α * m) * Real.exp (-T) with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ η ^ m := by
    have h1 : η ^ m = Real.exp (Real.log η * m) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hη]
    rw [h1, hE, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (α - Real.log η) * m ≤ A * m := mul_le_mul_of_nonneg_right hAα hm0
    rw [hTdef]
    nlinarith
  set F : ℝ := (1 + T) ^ k * η' ^ m with hF
  have hF0 : 0 ≤ F := by positivity
  have hF1 : F ≤ (1 + A) ^ k * B * η ^ m := by
    have h1 : 1 + T ≤ (1 + A) * ((m : ℝ) + 1) := by rw [hTdef]; nlinarith
    have h2 : η' ^ m = (η' / η) ^ m * η ^ m := by
      rw [← mul_pow, div_mul_cancel₀ _ hη.ne']
    have h3 : (1 + T) ^ k ≤ (1 + A) ^ k * ((m : ℝ) + 1) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 k
    have hr : 0 ≤ (η' / η) ^ m := pow_nonneg (div_nonneg h0 hη.le) m
    calc F ≤ ((1 + A) ^ k * ((m : ℝ) + 1) ^ k) * η' ^ m := by
          rw [hF]; exact mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 m)
      _ = (1 + A) ^ k * (((m : ℝ) + 1) ^ k * (η' / η) ^ m) * η ^ m := by rw [h2]; ring
      _ ≤ (1 + A) ^ k * B * η ^ m := by
          have := hB m
          gcongr
  have hJG := hG m T hT
  have hJS := hS m T hT
  have htri : ‖G m - S m‖ ≤ ‖J m T - G m‖ + ‖J m T - S m‖ := by
    have : G m - S m = -(J m T - G m) + (J m T - S m) := by ring
    rw [this]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  have hc1 : C₁ * E ≤ max C₁ 0 * η ^ m :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0).trans
      (mul_le_mul_of_nonneg_left hE1 (le_max_right _ _))
  have hc2 : C₂ * F ≤ max C₂ 0 * ((1 + A) ^ k * B * η ^ m) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hF0).trans
      (mul_le_mul_of_nonneg_left hF1 (le_max_right _ _))
  have e1 : C₁ * Real.exp (α * m) * Real.exp (-T) = C₁ * E := by rw [hE]; ring
  have e2 : C₂ * (1 + T) ^ k * η' ^ m = C₂ * F := by rw [hF]; ring
  rw [e1] at hJG
  rw [e1, e2] at hJS
  calc ‖G m - S m‖ ≤ C₁ * E + (C₁ * E + C₂ * F) := htri.trans (add_le_add hJG hJS)
    _ ≤ max C₁ 0 * η ^ m + (max C₁ 0 * η ^ m + max C₂ 0 * ((1 + A) ^ k * B * η ^ m)) := by
        linarith
    _ = (2 * max C₁ 0 + max C₂ 0 * ((1 + A) ^ k * B)) * η ^ m := by ring

end TwistedTraceFormula

end
end
