import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.BlockMatrixCred

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g : ℕ}

theorem cred_round (q m : ℕ) (hq : 0 < q) (A0 X : Mat ℝ g) (hX : Xᵀ = X) :
    ∃ (B' X'' : Mat ℤ g), B'.map (Int.cast : ℤ → ZMod q) = 1 ∧ X''ᵀ = X'' ∧
      (∀ i j, |(B' i j : ℝ) - m * A0 i j| ≤ q) ∧ (∀ i j, |(X'' i j : ℝ) - m * X i j| ≤ 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨Matrix.of fun i j => (q : ℤ) * ⌊(m * A0 i j - (if i = j then 1 else 0)) / q⌋ +
      (if i = j then 1 else 0), Matrix.of fun i j => ⌊m * X i j⌋, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp [Matrix.one_apply]
  · ext i j
    have : X j i = X i j := by
      have := congrFun (congrFun hX i) j
      simpa [Matrix.transpose_apply] using this
    simp [Matrix.transpose_apply, this]
  · intro i j
    set z := (m * A0 i j - (if i = j then (1 : ℝ) else 0)) / q with hz
    have h1 := Int.floor_le z
    have h2 := Int.lt_floor_add_one z
    have hqz : (q : ℝ) * z = m * A0 i j - (if i = j then (1 : ℝ) else 0) := by
      rw [hz]; field_simp
    have e : ((Matrix.of fun i j => (q : ℤ) * ⌊(m * A0 i j - (if i = j then 1 else 0)) / q⌋ +
        (if i = j then 1 else 0) : Mat ℤ g) i j : ℝ) - m * A0 i j = q * ((⌊z⌋ : ℝ) - z) := by
      simp only [Matrix.of_apply]
      push_cast
      rw [hz]
      split_ifs <;> field_simp <;> ring_nf <;> simp_all
    rw [e, abs_mul, abs_of_pos hq']
    have : |(⌊z⌋ : ℝ) - z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg ((⌊z⌋ : ℝ) - z)]
  · intro i j
    have h1 := Int.floor_le ((m : ℝ) * X i j)
    have h2 := Int.lt_floor_add_one ((m : ℝ) * X i j)
    simp only [Matrix.of_apply]
    rw [abs_le]; constructor <;> linarith

theorem cred_zq_inv (B' : Mat ℤ g) :
    (zq B')⁻¹ = ((B'.det : ℚ))⁻¹ • zq (adjugate B') := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : (zq B').det = (B'.det : ℚ) := by
    have := RingHom.map_det (Int.castRingHom ℚ) B'
    simpa [zq, RingHom.mapMatrix_apply] using this.symm
  have h2 : (zq B').adjugate = zq (adjugate B') := by
    have := RingHom.map_adjugate (Int.castRingHom ℚ) B'
    simpa [zq, RingHom.mapMatrix_apply] using this.symm
  rw [h1, h2]

theorem cred_smul_sub {α : Type} [Mul α] (r : α) (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) α) :
    r • A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      = (r • A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

theorem cred_den (p q m t : ℕ) (hpq : p ∣ q) (hq : 2 ≤ q) (hm : m = q * t + 1) (B' X'' : Mat ℤ g)
    (hB : B'.map (Int.cast : ℤ → ZMod q) = 1) (hX : X''ᵀ = X'') :
    B'.det ≠ 0 ∧ IsUnit (((m : ℚ)⁻¹ • zq B').det) ∧
      IsSymplecticMatrix (credBlk ((m : ℚ)⁻¹ • zq B') ((m : ℚ)⁻¹ • zq X'')) ∧
      Den (m * m * B'.det.natAbs) (credBlk ((m : ℚ)⁻¹ • zq B') ((m : ℚ)⁻¹ • zq X'')) ∧
      (m * m * B'.det.natAbs).Coprime p := by
  have hq0 : q ≠ 0 := by omega
  have hm0 : (m : ℚ) ≠ 0 := by rw [hm]; positivity
  have hdet1 : (q : ℤ) ∣ B'.det - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := RingHom.map_det (Int.castRingHom (ZMod q)) B'
    rw [RingHom.mapMatrix_apply] at this
    have e : B'.map (Int.castRingHom (ZMod q)) = 1 := by simpa using hB
    rw [e, Matrix.det_one] at this
    simp only [eq_intCast] at this
    rw [Int.cast_sub, Int.cast_one, this, sub_self]
  obtain ⟨k, hk⟩ := hdet1
  have hdet0 : B'.det ≠ 0 := by
    intro h0
    rw [h0] at hk
    have : (q : ℤ) ∣ 1 := ⟨-k, by linarith⟩
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg q) this
    omega
  have hdetq : (zq B').det = (B'.det : ℚ) := by
    have := RingHom.map_det (Int.castRingHom ℚ) B'
    simpa [zq, RingHom.mapMatrix_apply] using this.symm
  have hunit : IsUnit (((m : ℚ)⁻¹ • zq B').det) := by
    rw [Matrix.det_smul, hdetq, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hm0)) (by exact_mod_cast hdet0)
  have hXq : ((m : ℚ)⁻¹ • zq X'')ᵀ = (m : ℚ)⁻¹ • zq X'' := by
    rw [Matrix.transpose_smul]
    congr 1
    rw [zq, ← Matrix.transpose_map, hX]
  refine ⟨hdet0, hunit, credBlk_isSp hXq hunit, ?_, ?_⟩
  ·
    refine ⟨by
      have : B'.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet0
      rw [hm] at *; positivity, ?_⟩
    have hinv : ((m : ℚ)⁻¹ • zq B')⁻¹ = (m : ℚ) • ((B'.det : ℚ))⁻¹ • zq (adjugate B') := by
      rw [← cred_zq_inv]
      apply Matrix.inv_eq_left_inv
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hm0, one_smul,
        Matrix.nonsing_inv_mul _ (by rw [hdetq, isUnit_iff_ne_zero]; exact_mod_cast hdet0)]
    rcases Int.natAbs_eq B'.det with hs | hs
    · refine ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks
        (Matrix.of fun i j => (m : ℤ) * (B'.det.natAbs : ℤ) * B' i j) 0
        (Matrix.of fun i j => -((B'.det.natAbs : ℤ) * (X'' * B') i j))
        (Matrix.of fun i j => (m : ℤ) ^ 3 * adjugate B' j i)), ?_⟩
      have hdq : (B'.det : ℚ) = ((B'.det.natAbs : ℕ) : ℚ) := by
        rw [← Int.cast_natCast]; exact congrArg _ hs
      have hq' : ((B'.det.natAbs : ℕ) : ℚ) ≠ 0 := by
        rw [← hdq]; exact_mod_cast hdet0
      rw [hdq] at hinv
      generalize B'.det.natAbs = nA at hq' hinv ⊢
      unfold credBlk
      rw [hinv]
      unfold zq
      rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, fromBlocks_map,
        cred_smul_sub, fromBlocks_smul]
      congr 1
      congr 1
      · ext i j; clear * - hq' hm0; simp; field_simp
      · ext i j; simp
      · ext i j; clear * - hq' hm0; simp [Matrix.mul_apply, Finset.mul_sum]; field_simp
      · ext i j; clear * - hq' hm0
        simp [Matrix.transpose_apply]; field_simp
    · refine ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks
        (Matrix.of fun i j => (m : ℤ) * (B'.det.natAbs : ℤ) * B' i j) 0
        (Matrix.of fun i j => -((B'.det.natAbs : ℤ) * (X'' * B') i j))
        (Matrix.of fun i j => -((m : ℤ) ^ 3 * adjugate B' j i))), ?_⟩
      have hdq : (B'.det : ℚ) = -((B'.det.natAbs : ℕ) : ℚ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg _ hs
      have hq' : ((B'.det.natAbs : ℕ) : ℚ) ≠ 0 := by
        intro h0; apply hdet0
        have : (B'.det : ℚ) = 0 := by rw [hdq, h0, neg_zero]
        exact_mod_cast this
      rw [hdq] at hinv
      generalize B'.det.natAbs = nA at hq' hinv ⊢
      unfold credBlk
      rw [hinv]
      unfold zq
      rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, fromBlocks_map,
        cred_smul_sub, fromBlocks_smul]
      congr 1
      congr 1
      · ext i j; clear * - hq' hm0; simp; field_simp
      · ext i j; simp
      · ext i j; clear * - hq' hm0; simp [Matrix.mul_apply, Finset.mul_sum]; field_simp
      · ext i j; clear * - hq' hm0
        simp [Matrix.transpose_apply]; field_simp
  ·
    have c1 : IsCoprime (m : ℤ) (q : ℤ) := ⟨1, -(t : ℤ), by rw [hm]; push_cast; ring⟩
    have c2 : IsCoprime (B'.det) (q : ℤ) := ⟨1, -k, by linarith⟩
    have c3 : IsCoprime ((B'.det.natAbs : ℕ) : ℤ) (q : ℤ) := by
      rcases Int.natAbs_eq B'.det with hs | hs
      · rw [← hs]; exact c2
      · have : ((B'.det.natAbs : ℕ) : ℤ) = -B'.det := by omega
        rw [this]; exact c2.neg_left
    have c4 : IsCoprime (((m * m * B'.det.natAbs : ℕ)) : ℤ) (q : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact (c1.mul_left c1).mul_left c3
    exact (Nat.isCoprime_iff_coprime.mp c4).coprime_dvd_right hpq

end MumfordTateTateForms
