import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.MinkowskiShortFrame
import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.SymplecticBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.ApproximationErrorCred

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_reduced (g : ℕ) : ∃ C : ℕ, ∀ (k : Mat ℝ (g + g)) (y : ℝ), IsSymplecticMatrix k → 2 ≤ y →
    (∀ l : Fin (g + g) → ℤ, l ≠ 0 → 1 ≤ y * ‖k *ᵥ zr l‖) →
    ∃ b : Mat ℤ (g + g), IsSymplecticMatrix b ∧ nm (k * b.map (↑)) ≤ y ^ C := by
  obtain ⟨C1, hC1⟩ := exists_short_frame (g + g)
  obtain ⟨C2, hC2⟩ := exists_symplectic_basis g
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = nm (StandardAlternatingMatrix₂ ℝ g) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ matrixNorm_nonneg₅ _
  obtain ⟨C1', hC1'⟩ : ∃ C1' : ℝ, C1' = max C1 1 := ⟨_, rfl⟩
  have hC1'1 : 1 ≤ C1' := hC1' ▸ le_max_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = D * C1' ^ 2 + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith [sq_nonneg C1']
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (C1' * M ^ C2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨a + (g + g) * (1 + 2 * C2), ?_⟩
  intro k y hk hy hl
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hdetE : (StandardAlternatingMatrix₂ ℝ g).det ≠ 0 := by
    have := (isSymplectic_symplecticForm (S := ℝ) (g := g)).isUnit
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  have hdet : |k.det| = 1 := by
    have h1 := congrArg Matrix.det hk
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    have h2 : k.det * k.det = 1 := by
      have : (k.det * k.det - 1) * (StandardAlternatingMatrix₂ ℝ g).det = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hdetE
    rcases mul_self_eq_one_iff.mp h2 with h | h <;> simp [h]
  obtain ⟨v, hv0, hvn⟩ := hC1 k y hdet hy1 hl
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = y ^ (g + g) := ⟨_, rfl⟩
  have hY : (1 : ℝ) ≤ Y := hYd ▸ one_le_pow₀ hy1
  have hW1 : nm (k * v.map (Int.cast : ℤ → ℝ)) ≤ C1' * Y := by
    rw [hYd]
    exact le_trans hvn (mul_le_mul_of_nonneg_right (hC1' ▸ le_max_left _ _) (by positivity))
  have hW0 : 0 ≤ nm (k * v.map (Int.cast : ℤ → ℝ)) := matrixNorm_nonneg₅ _
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = D * (C1' * Y) ^ 2 + 2 := ⟨_, rfl⟩
  have hH2 : 2 ≤ H := by
    have : 0 ≤ D * (C1' * Y) ^ 2 := by positivity
    rw [hH]; linarith
  have hcast : ∀ i j, (((vᵀ * StandardAlternatingMatrix₂ ℤ g * v) i j : ℤ) : ℝ) =
      ((k * v.map (Int.cast : ℤ → ℝ))ᵀ * StandardAlternatingMatrix₂ ℝ g * (k * v.map (Int.cast : ℤ → ℝ))) i j := by
    intro i j
    have e1 : (vᵀ * StandardAlternatingMatrix₂ ℤ g * v).map (Int.castRingHom ℝ) =
        (v.map (Int.cast : ℤ → ℝ))ᵀ * StandardAlternatingMatrix₂ ℝ g * v.map (Int.cast : ℤ → ℝ) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, symplecticForm_map]; rfl
    have e2 : (k * v.map (Int.cast : ℤ → ℝ))ᵀ * StandardAlternatingMatrix₂ ℝ g * (k * v.map (Int.cast : ℤ → ℝ)) =
        (v.map (Int.cast : ℤ → ℝ))ᵀ * (kᵀ * StandardAlternatingMatrix₂ ℝ g * k) * v.map (Int.cast : ℤ → ℝ) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e2, hk, ← e1]; rfl
  have hent : ∀ i j, |(((vᵀ * StandardAlternatingMatrix₂ ℤ g * v) i j : ℤ) : ℝ)| ≤ H := by
    intro i j
    rw [hcast]
    have := norm_entry_le_matrixNorm₂ ((k * v.map (Int.cast : ℤ → ℝ))ᵀ * StandardAlternatingMatrix₂ ℝ g * (k * v.map (Int.cast : ℤ → ℝ))) i j
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    calc nm ((k * v.map (Int.cast : ℤ → ℝ))ᵀ * StandardAlternatingMatrix₂ ℝ g * (k * v.map (Int.cast : ℤ → ℝ)))
        ≤ nm ((k * v.map (Int.cast : ℤ → ℝ))ᵀ * StandardAlternatingMatrix₂ ℝ g) * nm (k * v.map (Int.cast : ℤ → ℝ)) := matrixNorm_mul_le₄ _ _
      _ ≤ (nm (k * v.map (Int.cast : ℤ → ℝ))ᵀ * D) * nm (k * v.map (Int.cast : ℤ → ℝ)) :=
          mul_le_mul_of_nonneg_right (hD ▸ matrixNorm_mul_le₄ _ _) hW0
      _ = D * nm (k * v.map (Int.cast : ℤ → ℝ)) ^ 2 := by rw [matrixNorm_transpose]; ring
      _ ≤ D * (C1' * Y) ^ 2 := by gcongr
      _ ≤ H := by rw [hH]; linarith
  obtain ⟨b, c, hb, hbc, hc⟩ :=
    hC2 (StandardAlternatingMatrix₂ ℤ g) v H symplecticForm_transpose isSymplectic_symplecticForm.isUnit hv0 hH2 hent
  refine ⟨b, hb, ?_⟩
  have hkb : k * b.map (Int.cast : ℤ → ℝ) = k * v.map (Int.cast : ℤ → ℝ) * c := by rw [hbc, Matrix.mul_assoc]
  rw [hkb]
  have hc0 : 0 ≤ nm c := matrixNorm_nonneg₅ _
  have hHM : H ≤ M * Y ^ 2 := by
    have : (1 : ℝ) ≤ Y ^ 2 := one_le_pow₀ hY
    have e : M * Y ^ 2 - H = 2 * (Y ^ 2 - 1) := by rw [hH, hM]; ring
    linarith
  calc nm (k * v.map (Int.cast : ℤ → ℝ) * c) ≤ nm (k * v.map (Int.cast : ℤ → ℝ)) * nm c := matrixNorm_mul_le₄ _ _
    _ ≤ (C1' * Y) * (M * Y ^ 2) ^ C2 :=
        mul_le_mul hW1 (hc.trans (pow_le_pow_left₀ (by linarith) hHM _)) hc0 (by positivity)
    _ = (C1' * M ^ C2) * Y ^ (1 + 2 * C2) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ y ^ a * Y ^ (1 + 2 * C2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact ha.le.trans (pow_le_pow_left₀ (by norm_num) hy a)
    _ = y ^ (a + (g + g) * (1 + 2 * C2)) := by rw [hYd, ← pow_mul, ← pow_add]

theorem exists_rational_near (g p : ℕ) (hp : p ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℕ,
    ∀ (s : Mat ℝ (g + g)) (H : ℝ), IsSymplecticMatrix s → 2 ≤ H → nm s ≤ H → ∃ (β : Mat ℚ (g + g)) (e : ℕ),
      IsSymplecticMatrix β ∧ Den e β ∧ e.Coprime p ∧ (e : ℝ) ≤ H ^ C ∧
        nm (per (cx (s * qr β)) - I • 1) ≤ ε := by
  obtain ⟨C0, hC0, hper⟩ := per_bound g
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = 2 * p := ⟨_, rfl⟩
  have hq : 2 ≤ q := by omega
  have hpq : p ∣ q := ⟨2, by rw [hqdef]; ring⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 28 * (g : ℝ) ^ 6 * C0 ^ 2 * q / ε := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = q * (L + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = 2 * M1 * C0 + q := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := by rw [hM1]; positivity
  have hM20 : 0 ≤ M2 := by
    have : 0 ≤ C0 := by linarith
    rw [hM2]; positivity
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (M1 ^ 2 * ((g.factorial : ℝ) * M2 ^ g))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨a + (16 + 12 * g), ?_⟩
  intro s H hs hH hsH
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hns0 : 0 ≤ nm s := matrixNorm_nonneg₅ _
  have hsieg : Sieg (per (cx s)) := InU.sieg ⟨s, hs, Sim.refl _⟩
  obtain ⟨hΩn, hreg⟩ := hper s hs
  obtain ⟨A0, hA0⟩ := cred_sqrt hsieg.2
  have hXs : ((per (cx s)).map re)ᵀ = (per (cx s)).map re := by
    rw [← Matrix.transpose_map, hsieg.1.eq]
  have hH4 : (1 : ℝ) ≤ H ^ 4 := one_le_pow₀ hH1
  have hΩH : nm (per (cx s)) ≤ C0 * H ^ 4 :=
    hΩn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hns0 hsH 4) (by linarith))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + C0 * H ^ 4 := ⟨_, rfl⟩
  have hC0H : 1 ≤ C0 * H ^ 4 := by nlinarith
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK2 : K ≤ 2 * C0 * H ^ 4 := by rw [hK]; linarith
  have hAK : ∀ i j, |A0 i j| ≤ K := by
    intro i j
    refine (cred_col hreg hA0 i j).trans ?_
    rw [hK]
    have : nm s ^ 2 ≤ H ^ 4 := by
      calc nm s ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hns0 hsH 2
        _ ≤ H ^ 4 := pow_le_pow_right₀ hH1 (by norm_num)
    nlinarith
  have hYK : ∀ i j, |(per (cx s)).map im i j| ≤ K := by
    intro i j
    rw [Matrix.map_apply]
    refine (Complex.abs_im_le_norm _).trans ((norm_entry_le_matrixNorm₂ _ i j).trans ?_)
    rw [hK]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈L * H ^ 8⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = q * t + 1 := ⟨_, rfl⟩
  have hH8 : (1 : ℝ) ≤ H ^ 8 := one_le_pow₀ hH1
  have hLH : 0 ≤ L * H ^ 8 := by positivity
  have htR : (t : ℝ) = (⌈L * H ^ 8⌉₊ : ℝ) + 1 := by rw [ht]; push_cast; ring
  have hceil1 := Nat.le_ceil (L * H ^ 8)
  have hceil2 := Nat.ceil_lt_add_one hLH
  have hmR : (m : ℝ) = q * t + 1 := by rw [hm]; push_cast; ring
  have hc0 : (0 : ℝ) ≤ (⌈L * H ^ 8⌉₊ : ℝ) := Nat.cast_nonneg _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqc : (⌈L * H ^ 8⌉₊ : ℝ) + 1 ≤ q * ((⌈L * H ^ 8⌉₊ : ℝ) + 1) :=
    le_mul_of_one_le_left (by positivity) hq1
  have hmL : L * H ^ 8 ≤ m := by
    rw [hmR, htR]; linarith
  have hmq : (q : ℝ) ≤ m := by
    rw [hmR, htR]
    have : (q : ℝ) ≤ q * ((⌈L * H ^ 8⌉₊ : ℝ) + 1) := le_mul_of_one_le_right hq0.le (by linarith)
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hmU : (m : ℝ) ≤ M1 * H ^ 8 := by
    rw [hmR, htR, hM1]
    nlinarith
  obtain ⟨B', X'', hB'q, hX''s, hB'b, hX''b⟩ := cred_round q m (by omega) A0 _ hXs
  obtain ⟨hdet0, hunit, hsp, hden, hcop⟩ := cred_den p q m t hpq hq hm B' X'' hB'q hX''s
  refine ⟨credBlk ((m : ℚ)⁻¹ • zq B') ((m : ℚ)⁻¹ • zq X''), m * m * B'.det.natAbs,
    hsp, hden, hcop, ?_, ?_⟩
  ·
    have hent : ∀ i j, |(B'.map (Int.cast : ℤ → ℝ)) i j| ≤ M2 * H ^ 12 := by
      intro i j
      rw [Matrix.map_apply]
      have h1 := hB'b i j
      have h2 := hAK i j
      have h3 : |(m : ℝ) * A0 i j| ≤ M1 * H ^ 8 * (2 * C0 * H ^ 4) := by
        rw [abs_mul, abs_of_pos hm0]
        exact mul_le_mul hmU (h2.trans hK2) (abs_nonneg _) (by positivity)
      have h4 : |(B' i j : ℝ)| ≤ q + M1 * H ^ 8 * (2 * C0 * H ^ 4) := by
        calc |(B' i j : ℝ)| = |((B' i j : ℝ) - m * A0 i j) + m * A0 i j| := by ring_nf
          _ ≤ |(B' i j : ℝ) - m * A0 i j| + |(m : ℝ) * A0 i j| := abs_add_le _ _
          _ ≤ _ := add_le_add h1 h3
      have h5 : (q : ℝ) ≤ q * H ^ 12 := le_mul_of_one_le_right hq0.le (one_le_pow₀ hH1)
      calc |(B' i j : ℝ)| ≤ q + M1 * H ^ 8 * (2 * C0 * H ^ 4) := h4
        _ ≤ q * H ^ 12 + 2 * M1 * C0 * H ^ 12 := by
            have : M1 * H ^ 8 * (2 * C0 * H ^ 4) = 2 * M1 * C0 * H ^ 12 := by ring
            linarith
        _ = M2 * H ^ 12 := by rw [hM2]; ring
    have hdet := Matrix.det_le (abv := AbsoluteValue.abs) hent
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hdet
    have hd : ((B'.det.natAbs : ℕ) : ℝ) = |(B'.map (Int.cast : ℤ → ℝ)).det| := by
      have e := RingHom.map_det (Int.castRingHom ℝ) B'
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact congrArg abs e
    have hdb : ((B'.det.natAbs : ℕ) : ℝ) ≤ (g.factorial : ℝ) * M2 ^ g * H ^ (12 * g) := by
      rw [hd]; refine hdet.trans (le_of_eq ?_); rw [mul_pow, ← pow_mul]; ring
    rw [Nat.cast_mul, Nat.cast_mul]
    have hm2 : (m : ℝ) * m ≤ M1 ^ 2 * H ^ 16 := by
      have := mul_le_mul hmU hmU hm0.le (by positivity)
      exact this.trans (le_of_eq (by ring))
    calc (m : ℝ) * m * (B'.det.natAbs : ℝ)
        ≤ (M1 ^ 2 * H ^ 16) * ((g.factorial : ℝ) * M2 ^ g * H ^ (12 * g)) :=
          mul_le_mul hm2 hdb (Nat.cast_nonneg _) (by positivity)
      _ = (M1 ^ 2 * ((g.factorial : ℝ) * M2 ^ g)) * H ^ (16 + 12 * g) := by rw [pow_add]; ring
      _ ≤ H ^ a * H ^ (16 + 12 * g) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact ha.le.trans (pow_le_pow_left₀ (by norm_num) hH a)
      _ = H ^ (a + (16 + 12 * g)) := by rw [← pow_add]
  ·
    have hBc : IsUnit (cx (qr ((m : ℚ)⁻¹ • zq B'))).det := by
      have e1 := RingHom.map_det (Complex.ofRealHom.comp (Rat.castHom ℝ)) ((m : ℚ)⁻¹ • zq B')
      have e2 := hunit.map (Complex.ofRealHom.comp (Rat.castHom ℝ))
      rw [e1] at e2
      exact e2
    rw [complexifyMatrix_mul₂, cred_cx_qr_blk, cred_per_blk hs hBc]
    have hΩ : per (cx s) = cx ((per (cx s)).map re) + I • cx ((per (cx s)).map im) := by
      ext i j
      apply Complex.ext <;> simp [cx]
    rw [hΩ]
    have hδ0 : (0 : ℝ) ≤ q / m := by positivity
    have hδ1 : (q : ℝ) / m ≤ 1 := (div_le_one hm0).mpr hmq
    have hBb : ∀ i j, |qr ((m : ℚ)⁻¹ • zq B') i j - A0 i j| ≤ q / m := by
      intro i j
      have e : qr ((m : ℚ)⁻¹ • zq B') i j - A0 i j = ((B' i j : ℝ) - m * A0 i j) / m := by
        simp [qr, zq]; field_simp
      rw [e, abs_div, abs_of_pos hm0]
      exact div_le_div_of_nonneg_right (hB'b i j) hm0.le
    have hXb : ∀ i j, |qr ((m : ℚ)⁻¹ • zq X'') i j - (per (cx s)).map re i j| ≤ q / m := by
      intro i j
      have e : qr ((m : ℚ)⁻¹ • zq X'') i j - (per (cx s)).map re i j =
          ((X'' i j : ℝ) - m * (per (cx s)).map re i j) / m := by
        simp [qr, zq]; field_simp
      rw [e, abs_div, abs_of_pos hm0]
      refine div_le_div_of_nonneg_right ((hX''b i j).trans ?_) hm0.le
      exact_mod_cast (show 1 ≤ q by omega)
    have hE := cred_err ((per (cx s)).map re) ((per (cx s)).map im) A0 (qr ((m : ℚ)⁻¹ • zq B'))
      (qr ((m : ℚ)⁻¹ • zq X'')) K (q / m) hK1 hδ0 hδ1 hA0 hBb hXb hAK hYK
    refine hE.trans ?_
    have hKK : K ^ 2 ≤ 4 * C0 ^ 2 * H ^ 8 := by
      have := pow_le_pow_left₀ (by linarith) hK2 2
      exact this.trans (le_of_eq (by ring))
    calc 7 * (g : ℝ) ^ 6 * K ^ 2 * (q / m) ≤ 7 * (g : ℝ) ^ 6 * (4 * C0 ^ 2 * H ^ 8) * (q / m) := by
          gcongr
      _ = ε * (L * H ^ 8) / m := by rw [hL]; field_simp; ring
      _ ≤ ε * m / m := by gcongr
      _ = ε := by field_simp

end MumfordTateTateForms
