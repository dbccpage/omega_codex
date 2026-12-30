import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.FactorEstimates

open Matrix

namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

open Classical in
theorem norm_block_mul_sub_one_le (p : Fin N → Prop) (hp : ∀ a b, a ≤ b → p b → p a)
    (v g σ : Matrix (Fin N) (Fin N) 𝕜) (e : ℝ)
    (hv : ∀ a b, b ≤ a → v a b = if a = b then 1 else 0)
    (hh : ∀ a b, ¬ p b → g a b = if a = b then 1 else 0)
    (h2 : σ = v * g) (he : 0 ≤ e) (he1 : e ≤ 1) (hσ : ∀ a b, ‖(σ - 1) a b‖ ≤ e) (hN : N * e ≤ 1 / 2) :
    (∀ a b, ¬ p a → p b → ‖g a b‖ ≤ 2 * (N * e)) ∧
      ∀ a b, ‖(v * (Matrix.of fun a b => if p a then g a b else if a = b then 1 else 0) - 1) a b‖
        ≤ e + 4 * (N * e) := by
  have c1 : ∀ a b, ¬ p b → σ a b = v a b := by
    intro a b hb
    rw [h2, Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [hh b b hb, if_pos rfl, mul_one]
    · intro l _ hl; rw [hh l b hb, if_neg hl, mul_zero]
    · simp
  have c2 : ∀ a b, a ≠ b → ‖σ a b‖ ≤ e := by
    intro a b hab
    have := hσ a b
    rwa [Matrix.sub_apply, Matrix.one_apply, if_neg hab, sub_zero] at this
  have c3 : ∀ a b, ‖σ a b‖ ≤ 2 := by
    intro a b
    have := hσ a b
    rw [Matrix.sub_apply] at this
    have h4 : ‖(1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    calc ‖σ a b‖ = ‖(σ a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b) + (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ := by simp
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have key : ∀ b, p b → ∑ l, (if p l then 0 else ‖g l b‖) ≤ 2 * (N * e) := by
    intro b hb
    obtain ⟨w, hw⟩ : ∃ w : Fin N → ℝ, w = fun l => if p l then 0 else ‖g l b‖ := ⟨_, rfl⟩
    have hw0 : ∀ l, 0 ≤ w l := fun l => by rw [hw]; dsimp only; split_ifs <;> positivity
    have hS0 : 0 ≤ ∑ l, w l := Finset.sum_nonneg fun l _ => hw0 l
    have hwa : ∀ a, w a ≤ e + e * ∑ l, w l := by
      intro a
      by_cases ha : p a
      · have : w a = 0 := by rw [hw]; simp [ha]
        rw [this]; positivity
      · have hab : a ≠ b := fun h => ha (h ▸ hb)
        have h5 : σ a b = g a b + ∑ l ∈ Finset.univ.erase a, v a l * g l b := by
          rw [h2, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hv a a le_rfl,
            if_pos rfl, one_mul]
        have h6 : g a b = σ a b - ∑ l ∈ Finset.univ.erase a, v a l * g l b := by rw [h5]; ring
        have h7 : ∀ l ∈ Finset.univ.erase a, ‖v a l * g l b‖ ≤ e * w l := by
          intro l hl
          have hla : l ≠ a := (Finset.mem_erase.1 hl).1
          rcases lt_or_gt_of_ne hla with h8 | h8
          · rw [hv a l h8.le, if_neg hla.symm, zero_mul, norm_zero]; exact mul_nonneg he (hw0 l)
          · have hl' : ¬ p l := fun h9 => ha (hp a l h8.le h9)
            have : w l = ‖g l b‖ := by rw [hw]; simp [hl']
            rw [norm_mul, ← c1 a l hl', this]
            exact mul_le_mul_of_nonneg_right (c2 a l hla.symm) (norm_nonneg _)
        calc w a = ‖g a b‖ := by rw [hw]; simp [ha]
          _ ≤ ‖σ a b‖ + ∑ l ∈ Finset.univ.erase a, ‖v a l * g l b‖ := by
              rw [h6]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
          _ ≤ e + ∑ l ∈ Finset.univ.erase a, e * w l :=
              add_le_add (c2 a b hab) (Finset.sum_le_sum h7)
          _ ≤ e + ∑ l, e * w l := by
              gcongr
              · exact fun l _ _ => mul_nonneg he (hw0 l)
              · exact Finset.erase_subset _ _
          _ = _ := by rw [Finset.mul_sum]
    have h9 : ∑ l, w l ≤ 2 * (N * e) := by
      refine absorb hS0 hN ?_
      have := sum_le_card hwa
      linarith [this, mul_assoc (N : ℝ) e (∑ l, w l), mul_add (N : ℝ) e (e * ∑ l, w l)]
    rwa [hw] at h9
  refine ⟨fun a b ha hb => ?_, fun a b => ?_⟩
  · have := Finset.single_le_sum (f := fun l => if p l then 0 else ‖g l b‖)
      (fun l _ => by split_ifs <;> positivity) (Finset.mem_univ a)
    simp only [if_neg ha] at this
    exact this.trans (key b hb)
  · have h5 : (v * (Matrix.of fun a b => if p a then g a b else if a = b then 1 else 0) - 1) a b
        = (σ - 1) a b + ∑ l, v a l * ((if p l then g l b else if l = b then 1 else 0) - g l b) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, h2, Matrix.mul_apply, Matrix.mul_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, Matrix.of_apply]; ring
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add (hσ a b) ?_)
    by_cases hb : p b
    · refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ l, 2 * (if p l then 0 else ‖g l b‖) := Finset.sum_le_sum fun l _ => ?_
        _ ≤ _ := by rw [← Finset.mul_sum]; linarith [key b hb]
      by_cases hl : p l
      · simp [hl]
      · have hlb : l ≠ b := fun h => hl (h ▸ hb)
        simp only [if_neg hl, if_neg hlb, zero_sub, norm_mul, norm_neg]
        rw [← c1 a l hl]; gcongr; exact c3 a l
    · rw [Finset.sum_eq_zero]
      · simp; positivity
      · intro l _
        by_cases hl : p l
        · simp [hl]
        · simp [hl, hh l b hb]

open Classical in
theorem near (N : ℕ) (η : ℝ) (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin N → Prop, (∀ a b, a ≤ b → p b → p a) →
    ∀ u v g σ : Matrix (Fin N) (Fin N) 𝕜, (∀ a b, b ≤ a → u a b = if a = b then 1 else 0) →
    (∀ a b, b ≤ a → v a b = if a = b then 1 else 0) → u * v = 1 →
    (∀ a b, ¬ p b → g a b = if a = b then 1 else 0) →
    (∀ a b, p a → p b → a ≠ b → ∑ l, g a l * star (g b l) = 0) → g = u * σ → (∀ a b, ‖(σ - 1) a b‖ ≤ ε) →
    (∀ a b, ‖(u - 1) a b‖ ≤ η) ∧ ∀ a b, ‖(g - 1) a b‖ ≤ η := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨η₁, hη₁, h1η, h11⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ η ∧ η₁ ≤ 1 :=
    ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨η₁ / ((1 + 4 * N) * (1 + 4 * (N * (N + 2)))), by positivity, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = η₁ / ((1 + 4 * N) * (1 + 4 * (N * (N + 2)))) := ⟨_, rfl⟩
  rw [← he]
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨e', he'⟩ : ∃ e' : ℝ, e' = e + 4 * (N * e) := ⟨_, rfl⟩
  have hk : e' + 4 * (N * ((N + 2) * e')) = η₁ := by rw [he', he]; field_simp
  have he'0 : 0 ≤ e' := by rw [he']; positivity
  have hq : 0 ≤ N * ((N + 2) * e') := by positivity
  have hq' : 0 ≤ N * e := by positivity
  intro p hp u v g σ hu hv huv hh hO hg hσ
  have hvu : v * u = 1 := mul_eq_one_comm.1 huv
  have h2 : σ = v * g := by rw [hg, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
  obtain ⟨a1, a2⟩ := norm_block_mul_sub_one_le p hp v g σ e hv hh h2 he0.le (by linarith) hσ (by linarith)
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin N) (Fin N) 𝕜,
    H = Matrix.of fun a b => if p a then g a b else if a = b then 1 else 0 := ⟨_, rfl⟩
  rw [← hH, ← he'] at a2
  have hHo : ∀ a b, a ≠ b → (H * Hᴴ) a b = 0 := by
    intro a b hab
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, hH, Matrix.of_apply]
    by_cases ha : p a <;> by_cases hb : p b
    · simpa [ha, hb] using hO a b ha hb hab
    · simp [ha, hb, hh a b hb, hab]
    · simp [ha, hb, hh b a ha, Ne.symm hab]
    · simp [ha, hb, hab]
  obtain ⟨b1, b2⟩ := norm_factors_sub_one_le u v H (v * H) e' hu (fun a b hab => by rw [hv a b hab.le, if_neg hab.ne'])
    hHo (by rw [← Matrix.mul_assoc, huv, Matrix.one_mul]) rfl he'0 (by linarith) a2 (by linarith)
  refine ⟨fun a b => (b1 a b).trans (by linarith), fun a b => ?_⟩
  by_cases ha : p a
  · have : (g - 1) a b = (H - 1) a b := by simp [hH, ha]
    rw [this]; exact (b2 a b).trans (by linarith)
  · by_cases hb : p b
    · have hab : a ≠ b := fun h => ha (h ▸ hb)
      rw [Matrix.sub_apply, Matrix.one_apply, if_neg hab, sub_zero]
      exact (a1 a b ha hb).trans (by linarith)
    · rw [Matrix.sub_apply, Matrix.one_apply, hh a b hb, sub_self, norm_zero]; exact hη.le

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
