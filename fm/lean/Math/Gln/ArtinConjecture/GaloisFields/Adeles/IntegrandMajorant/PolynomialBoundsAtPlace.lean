import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.ComplexPlaceCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Finset
open scoped Classical Nat
noncomputable section
namespace ArtinGaloisProofs.MajorantArchimedeanBound

theorem place_le (N : ℕ) : ∃ C : ℝ, ∃ e : ℕ, 1 ≤ C ∧ ∀ (r : ℕ) (h : 2 * r ≤ N) (a : Matrix (Fin r) (Fin r) ℂ)
    (u s : Matrix (Fin N) (Fin N) ℂ), ComplexPlaceRelations N r h a u s → 1 ≤ ArtinGalois.KA.entrywiseNorm s →
    ‖a.det‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ e ∧
    ‖a.det‖ * (1 + ∑ i : Fin N, ∑ c : Fin N, if i.val < r then ‖u i c‖ else 0) ≤ C * ArtinGalois.KA.entrywiseNorm s ^ e ∧
    ArtinGalois.KA.entrywiseNorm a + ArtinGalois.KA.entrywiseNorm a⁻¹ ≤ C * (ArtinGalois.KA.entrywiseNorm s * (1 + ‖a.det‖⁻¹)) ^ e ∧
    ∀ i j, 1 + ‖u i j‖ ≤ C * (ArtinGalois.KA.entrywiseNorm s * (1 + ‖a.det‖⁻¹)) ^ e := by
  let P : Polynomial ℝ := Polynomial.X
  let H : Polynomial ℝ := Polynomial.C (N ! : ℝ) * P ^ N
  let B₁ : Polynomial ℝ := Polynomial.C (N : ℝ) * H * P
  let F : Polynomial ℝ := P + Polynomial.C (N : ℝ) * (P * (P * B₁)) + 3
  let U : Polynomial ℝ := 2 * (Polynomial.C (N ! : ℝ) * F ^ N)
  let B₄ : Polynomial ℝ := Polynomial.C (N : ℝ) * (Polynomial.C (N : ℝ) * U * P) * H
  let G : Polynomial ℝ := H + Polynomial.C ((N : ℝ) ^ 2) * (B₁ + P + P * H) + P * B₁ + U + P * B₄ + 2
  obtain ⟨C, e, hC, hG⟩ := eval_le G
  refine ⟨C, e, hC, fun r h a u s hp hS => ?_⟩
  set S := ArtinGalois.KA.entrywiseNorm s with hSdef
  set d := ‖a.det‖ with hddef
  have hd : 0 < d := norm_pos_iff.2 hp.det
  have hq : 1 ≤ 1 + d⁻¹ := le_add_of_nonneg_right (by positivity)
  set X := S * (1 + d⁻¹) with hXdef
  have hSX : S ≤ X := le_mul_of_one_le_right (by linarith) hq
  have hqX : 1 + d⁻¹ ≤ X := le_mul_of_one_le_left (by linarith) hS
  have hX : 1 ≤ X := hS.trans hSX
  have hs : ∀ i j, ‖s i j‖ ≤ S := fun i j => norm_entry_le_mnorm s i j
  have hsX : ∀ i j, ‖s i j‖ ≤ X := fun i j => (hs i j).trans hSX
  have div_d : ∀ {x B : ℝ}, 0 ≤ B → d * x ≤ B → x ≤ X * B := by
    intro x B hB hx
    have h1 : x ≤ d⁻¹ * B := by rwa [le_inv_mul_iff₀ hd]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hB)
  have ev : ∀ Y : ℝ, 1 ≤ Y → 0 ≤ H.eval Y ∧ 0 ≤ B₁.eval Y ∧ 1 ≤ F.eval Y ∧ 0 ≤ U.eval Y ∧ 0 ≤ B₄.eval Y := by
    intro Y hY
    have : 0 ≤ Y := by linarith
    have hF : 1 ≤ F.eval Y := by
      simp only [F, B₁, H, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_ofNat]
      have : 0 ≤ (N : ℝ) * (Y * (Y * ((N : ℝ) * ((N ! : ℝ) * Y ^ N) * Y))) := by positivity
      linarith
    have : 0 ≤ F.eval Y := by linarith
    refine ⟨?_, ?_, hF, ?_, ?_⟩ <;>
      simp only [B₄, U, B₁, H, P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_ofNat] <;> positivity
  have eG : ∀ Y, G.eval Y = H.eval Y + (N : ℝ) ^ 2 * (B₁.eval Y + Y + Y * H.eval Y) + Y * B₁.eval Y + U.eval Y +
      Y * B₄.eval Y + 2 := fun Y => by simp [G, P]
  have hfirst : ∀ Y, 1 ≤ Y → (∀ i j, ‖s i j‖ ≤ Y) → ∀ c j, d * ‖u (pc h c) j‖ ≤ B₁.eval Y := fun Y hY hsY c j => by
    simpa [B₁, H, P] using hp.first_le hY hsY c j
  have hT : ∀ c j, ‖u (pc h c) j‖ ≤ X * B₁.eval X := fun c j =>
    div_d (ev X hX).2.1 (hfirst X hX hsX c j)
  have hf : ∀ i j, ‖fm N r h u s i j‖ ≤ F.eval X := fun i j => by
    have e1 : F.eval X = X + (N : ℝ) * (X * (X * B₁.eval X)) + 3 := by simp [F, P]
    have h0 : 0 ≤ (N : ℝ) * (X * (X * B₁.eval X)) := by
      have := (ev X hX).2.1
      positivity
    simp only [fm, of_apply]
    split_ifs with c1 c2 c2
    all_goals try rw [add_zero]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
      have : ‖∑ c, s i (pc h c) * star (u (pc h c) j)‖ ≤ (N : ℝ) * (X * (X * B₁.eval X)) := by
        refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ => (norm_mul _ _).trans_le
          (mul_le_mul (hsX _ _) ((norm_star _).trans_le (hT c j)) (norm_nonneg _) (by linarith))).trans ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ N by omega))
          (by have := (ev X hX).2.1; positivity)
      linarith [hsX i j]
    · refine (norm_sub_le _ _).trans ?_
      have : ‖∑ c, s i (pc h c) * star (u (pc h c) j)‖ ≤ (N : ℝ) * (X * (X * B₁.eval X)) := by
        refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ => (norm_mul _ _).trans_le
          (mul_le_mul (hsX _ _) ((norm_star _).trans_le (hT c j)) (norm_nonneg _) (by linarith))).trans ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ N by omega))
          (by have := (ev X hX).2.1; positivity)
      linarith [hsX i j]
    · rw [Complex.norm_ofNat]; linarith
    · rw [norm_zero]; linarith
  have hU : ∀ i j, ‖um' N r u i j‖ ≤ U.eval X := fun i j => by
    simpa [U] using hp.mid_le (ev X hX).2.2.1 hf i j
  obtain ⟨hH0, hB0, hF1, hU0, hB40⟩ := ev X hX
  have hA : ∀ p q, ‖a p q‖ ≤ S := fun p q => by rw [← norm_star, ← hp.corner (h := h)]; exact hs _ _
  have hN : r ≤ N := by omega
  refine ⟨?_, ?_, ?_, fun i j => ?_⟩
  · refine le_trans ?_ (hG S hS)
    obtain ⟨h0, h1, -, h3, h4⟩ := ev S hS
    have := det_le' hN a hS hA
    rw [eG]
    have e1 : H.eval S = N ! * S ^ N := by simp [H, P]
    have : 0 ≤ (N : ℝ) ^ 2 * (B₁.eval S + S + S * H.eval S) + S * B₁.eval S + S * B₄.eval S := by positivity
    linarith
  · refine le_trans ?_ (hG S hS)
    obtain ⟨h0, h1, -, h3, h4⟩ := ev S hS
    have hdH : d ≤ H.eval S := by simpa [H, P] using det_le' hN a hS hA
    have hsum : d * (∑ i : Fin N, ∑ c : Fin N, if i.val < r then ‖u i c‖ else 0) ≤ (N : ℝ) ^ 2 * B₁.eval S := by
      simp only [mul_sum]
      calc _ ≤ ∑ _i : Fin N, ∑ _c : Fin N, B₁.eval S := by
            refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
            split_ifs with hi
            · exact hfirst S hS hs ⟨i.val, hi⟩ c
            · simpa using h1
        _ = _ := by simp; ring
    have : 0 ≤ (N : ℝ) ^ 2 * (S + S * H.eval S) + S * B₁.eval S + S * B₄.eval S := by positivity
    rw [eG, mul_add, mul_one]
    linarith
  · refine le_trans ?_ (hG X hX)
    rw [eG]
    have h1 := mnorm_le_sq_mul hN a (Q := X) (by linarith) fun p q => (hA p q).trans hSX
    have h2 := mnorm_le_sq_mul hN a⁻¹ (Q := X * H.eval X) (by positivity) fun p q => by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv]
      exact mul_le_mul (by linarith) (by simpa [H, P] using adj_le hN a hX (fun p q => (hA p q).trans hSX) p q)
        (norm_nonneg _) (by linarith)
    have : 0 ≤ (N : ℝ) ^ 2 * B₁.eval X + X * B₁.eval X + X * B₄.eval X := by positivity
    linarith
  · refine le_trans ?_ (hG X hX)
    rw [eG]
    have h0 : 0 ≤ (N : ℝ) ^ 2 * (B₁.eval X + X + X * H.eval X) := by positivity
    have h4 : 0 ≤ X * B₄.eval X := by positivity
    have h5 : 0 ≤ X * B₁.eval X := by positivity
    suffices ‖u i j‖ ≤ 1 + X * B₁.eval X + U.eval X + X * B₄.eval X by linarith
    by_cases hij : i = j
    · subst hij; rw [hp.diag, norm_one]; linarith
    by_cases hc : i < j ∧ r ≤ j.val ∧ i.val < N - r
    · by_cases hir : i.val < r
      · have := hT ⟨i.val, hir⟩ j
        change ‖u i j‖ ≤ _ at this
        linarith
      · by_cases hjt : j.val < N - r
        · have := hU i j
          simp only [um', of_apply, not_lt.1 hir, hc.2.1, hc.2.2, hjt, and_self, if_true] at this
          linarith
        · have e : j = pt h ⟨j.val - (N - r), by omega⟩ := Fin.ext (by simp only [pt]; omega)
          rw [e]
          have := div_d hB40 (x := ‖u i (pt h ⟨j.val - (N - r), by omega⟩)‖)
            (by simpa [B₄, H, P] using hp.y_le hX hsX hU0 hU ⟨not_lt.1 hir, hc.2.2⟩ ⟨j.val - (N - r), by omega⟩)
          linarith
    · rw [hp.zero i j hij hc, norm_zero]; linarith

end ArtinGaloisProofs.MajorantArchimedeanBound
