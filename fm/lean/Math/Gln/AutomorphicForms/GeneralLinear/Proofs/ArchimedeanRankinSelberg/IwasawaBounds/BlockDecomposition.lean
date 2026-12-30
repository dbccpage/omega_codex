import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.IwasawaBounds.RowScaling

open Matrix
noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {m : ℕ} {X y o : GL (Fin n) 𝕜} {x τ : Fin n → 𝕜ˣ} {ρ : ℝ}

theorem mono {c e K : ℕ} (hc : c ≤ K) (he : e ≤ K) {ρ : ℝ} (hρ : 1 ≤ ρ) : (c : ℝ) * ρ ^ e ≤ K * ρ ^ K := by
  have h1 : (c : ℝ) ≤ K := by exact_mod_cast hc
  have h2 : ρ ^ e ≤ ρ ^ K := pow_le_pow_right₀ hρ he
  have h3 : 0 ≤ ρ ^ e := by positivity
  exact mul_le_mul h1 h2 h3 (Nat.cast_nonneg _)

theorem TorusHeightSetup.two (S : TorusHeightSetup m X y o x τ ρ) {H : ℝ} (hH : hgt (x⁻¹ * τ) ≤ H) (l : Fin n) : ‖(τ l).val‖ ≤ H * ‖(x l).val‖ ∧ ‖(x l).val‖ ≤ H * ‖(τ l).val‖ := by
  have h1 := (max_norm_inv_norm_le_hgt (x⁻¹ * τ) l).trans hH
  have e : ‖((x⁻¹ * τ) l).val‖ = ‖(x l).val‖⁻¹ * ‖(τ l).val‖ := by simp
  rw [e] at h1
  have hx : 0 < ‖(x l).val‖ := norm_pos_iff.2 (x l).ne_zero
  have ht : 0 < ‖(τ l).val‖ := norm_pos_iff.2 (τ l).ne_zero
  constructor
  · have := (le_max_left _ _).trans h1
    rwa [inv_mul_le_iff₀ hx, mul_comm] at this
  · have := (le_max_right _ _).trans h1
    rw [mul_inv, inv_inv, mul_comm, inv_mul_le_iff₀ ht, mul_comm] at this
    exact this

theorem main : ArchimedeanWhittakerIntegrals.LowerTriangularMinorBound → ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors → ArchimedeanWhittakerIntegrals.St_cc → ArchimedeanWhittakerIntegrals.IwasawaHeightBound → BlockMatrixCyclicConjugation → IwasawaMaximalMinorBound → IwasawaBlockEntryBound := by
  intro _ hB hc hiw hxs hG 𝕜 _ n r hr
  obtain ⟨K0, hK0⟩ := hiw 𝕜 n
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = K0 * n.factorial ^ K0 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, c2 = c1 * c1 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℕ, e1 = n * n * K0 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = n * n := ⟨_, rfl⟩
  refine ⟨c2 + c1 + n.factorial + K0 + 2 * e1 + n + 1 + E + 2 * K0, fun t Y y o τ ρ hy ho heq hρ hst => ?_⟩
  generalize hK : c2 + c1 + n.factorial + K0 + 2 * e1 + n + 1 + E + 2 * K0 = K
  set X : GL (Fin n) 𝕜 := sg n ^ r * hY (dg t) Y * (sg n ^ r)⁻¹ with hX
  have hent := hxs 𝕜 n r hr (dg t) Y
  rw [← hX] at hent
  let x : Fin n → 𝕜ˣ := fun l => if h : n - r ≤ l.val then t ⟨l.val - (n - r), by have := l.isLt; omega⟩ else 1
  have S : TorusHeightSetup (n - r) X y o x τ ρ := by
    refine ⟨by omega, hy, ho, heq, hρ, hst, fun a => ?_, fun a b hab h => ?_, fun l hl => dif_neg (by omega)⟩
    · rw [hent]
      by_cases ha : n - r ≤ a.val
      · have hx : x a = t ⟨a.val - (n - r), by have := a.isLt; omega⟩ := dif_pos ha
        rw [dif_pos ha, dif_pos ha, hx]; exact Matrix.diagonal_apply_eq _ _
      · have hx : x a = 1 := dif_neg ha
        rw [dif_neg ha, if_pos rfl, hx]; rfl
    · rw [hent]
      by_cases ha : n - r ≤ a.val
      · by_cases hb : n - r ≤ b.val
        · rw [dif_pos ha, dif_pos hb]
          have : (⟨a.val - (n - r), by have := a.isLt; omega⟩ : Fin r) ≠ ⟨b.val - (n - r), by have := b.isLt; omega⟩ := by
            rw [Ne, Fin.ext_iff]; simp only; rw [Ne, Fin.ext_iff] at hab; omega
          exact Matrix.diagonal_apply_ne _ this
        · rw [dif_pos ha, dif_neg hb, dif_neg (by omega)]
      · rw [dif_neg ha, if_neg hab]
  have hxt : ∀ i : Fin r, x ⟨n - r + i.val, by have := i.isLt; omega⟩ = t i := fun i => by
    simp only [x]; rw [dif_pos (by simp)]; congr 1; apply Fin.ext; simp
  have hC1 : (1 : ℝ) ≤ n.factorial * ρ ^ (n * n) := by
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
    have h2 : (1 : ℝ) ≤ ρ ^ (n * n) := one_le_pow₀ hρ
    nlinarith
  have hH := hK0 _ _ o (x⁻¹ * τ) _ hC1 S.uy' ho S.dec (S.H hB hc hG)
  have hHe : (K0 : ℝ) * ((n.factorial : ℝ) * ρ ^ (n * n)) ^ K0 = (c1 : ℝ) * ρ ^ e1 := by
    rw [hc1, he1, mul_pow, ← pow_mul]; push_cast; ring
  rw [hHe] at hH
  have h2 := S.two hH
  have hρ0 : 0 < ρ := by linarith
  refine ⟨fun i _ => ?_, fun i j hij => ?_, fun a k => ?_, ?_⟩
  · have h3 := (h2 ⟨n - r + i.val, by have := i.isLt; omega⟩).1
    have h4 := S.inv_le hB ⟨n - r + i.val, by have := i.isLt; omega⟩
    rw [hxt] at h3
    have ht : 0 < ‖(t i).val‖ := norm_pos_iff.2 (t i).ne_zero
    have hτ : 0 < ‖(τ ⟨n - r + i.val, by have := i.isLt; omega⟩).val‖ := norm_pos_iff.2 (τ _).ne_zero
    have h5 : ‖(t i).val‖⁻¹ ≤ (c1 : ℝ) * ρ ^ e1 * ‖(τ ⟨n - r + i.val, by have := i.isLt; omega⟩).val‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hτ, inv_mul_le_iff₀ ht, mul_comm]
      exact h3
    have h6 : ρ ^ (n - r + i.val) ≤ ρ ^ n := pow_le_pow_right₀ hρ (by have := i.isLt; omega)
    calc _ ≤ (c1 : ℝ) * ρ ^ e1 * ρ ^ n := h5.trans (by gcongr; exact h4.trans h6)
      _ = (c1 : ℝ) * ρ ^ (e1 + n) := by rw [pow_add]; ring
      _ ≤ _ := mono (by omega) (by omega) hρ
  · have h3 := (h2 ⟨n - r + i.val, by have := i.isLt; omega⟩).2
    have h4 := (h2 ⟨n - r + j.val, by have := j.isLt; omega⟩).1
    have h5 := hst ⟨n - r + i.val, by have := i.isLt; omega⟩ ⟨n - r + j.val, by have := j.isLt; omega⟩ (by simp only; omega)
    rw [hxt] at h3 h4
    calc _ ≤ (c1 : ℝ) * ρ ^ e1 * (ρ * ((c1 : ℝ) * ρ ^ e1 * ‖(t j).val‖)) := h3.trans (by gcongr; exact h5.trans (by gcongr))
      _ = ((c2 : ℕ) : ℝ) * ρ ^ (2 * e1 + 1) * ‖(t j).val‖ := by rw [hc2]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mono (c := c2) (e := 2 * e1 + 1) (K := K) (by omega) (by omega) hρ) (norm_nonneg _)
  · have h3 := S.ent hB hc hG ⟨n - r + a.val, by have := a.isLt; omega⟩ ⟨k.val + 1, by have := k.isLt; omega⟩ (by simp) (by simp only; have := k.isLt; omega)
    rw [hxt, hent, dif_pos (by simp), dif_neg (by simp only; have := k.isLt; omega), dif_pos (by simp)] at h3
    have e : Y ⟨n - r + a.val - (n - r), by have := a.isLt; omega⟩ ⟨k.val + 1 - 1, by have := k.isLt; omega⟩ = Y a k := by
      congr 1 <;> apply Fin.ext <;> simp
    rw [e, ← hE] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (mono (c := n.factorial) (e := E) (K := K) (by omega) (by omega) hρ) (norm_nonneg _))
  · have hb := S.bnX (hgt t) (1 + ‖Y‖) (fun l => ?_) (one_le_height₆ t) (by have := norm_nonneg Y; linarith) (fun a b hab => ?_)
    · have hh : (1 : ℝ) ≤ hgt t * (1 + ‖Y‖) := by
        have := one_le_height₆ t; have := norm_nonneg Y; nlinarith
      have h5 := hK0 X y o τ _ (one_le_pow₀ hh) hy ho heq hb
      rw [← pow_mul] at h5
      exact h5.trans (mono (by omega) (by omega) hh)
    · by_cases h : n - r ≤ l.val
      · simp only [x, dif_pos h]
        exact ⟨(le_max_left _ _).trans (max_norm_inv_norm_le_hgt t _), (le_max_right _ _).trans (max_norm_inv_norm_le_hgt t _)⟩
      · simp only [x, dif_neg h]
        simpa using one_le_height₆ t
    · have hY0 := norm_nonneg Y
      by_cases h : n - r ≤ a.val ∧ 0 < b.val ∧ b.val < n - r
      · rw [hent, dif_pos h.1, dif_neg (by omega), dif_pos h.2.1]
        exact ((norm_le_pi_norm (Y _) _).trans (norm_le_pi_norm Y _)).trans (by linarith)
      · rw [S.zz a b hab h]; simp; linarith

end GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
