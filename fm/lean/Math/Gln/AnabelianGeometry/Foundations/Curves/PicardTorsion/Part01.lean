import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionRank
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix

noncomputable section
open Classical Matrix

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

variable {l : ℕ} [hl : Fact l.Prime] {k F : Type} [Field k] [Field F] [Algebra k F]

def torsionBasisVector (T : PicardTorsionBasis l k F) (c : ℕ) (j : Fin T.w) : Pic k F :=
  T.b (Pi.single j (((l : ℚ_[l]) ^ c)⁻¹))

theorem sum_smul_torsionBasisVector (T : PicardTorsionBasis l k F) (c : ℕ) (a : Fin T.w → ℤ) :
    ∑ i, a i • torsionBasisVector T c i = T.b (fun i => (a i : ℚ_[l]) * ((l : ℚ_[l]) ^ c)⁻¹) := by
  simp only [torsionBasisVector, ← map_zsmul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply, zsmul_eq_mul]

theorem pow_dvd_of_norm_mul_inv_pow_le_one (c : ℕ) (a : ℤ) (h : ‖(a : ℚ_[l]) * ((l : ℚ_[l]) ^ c)⁻¹‖ ≤ 1) :
    ((l ^ c : ℕ) : ℤ) ∣ a := by
  have h0 : (0:ℝ) < (l:ℝ)^c := pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) c
  rw [norm_mul, norm_inv, padic_norm_prime_pow₂, inv_inv] at h
  have h1 : ‖(a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(c : ℤ)) := by
    rw [_root_.zpow_neg, zpow_natCast]
    have h4 := mul_le_mul_of_nonneg_right h (inv_nonneg.2 h0.le)
    rwa [mul_assoc, mul_inv_cancel₀ h0.ne', mul_one, one_mul] at h4
  have := (Padic.norm_int_le_pow_iff_dvd _ _).1 h1
  simpa using this

theorem pow_smul_torsionBasisVector (T : PicardTorsionBasis l k F) (c : ℕ) (j : Fin T.w) : (l ^ c : ℕ) • torsionBasisVector T c j = 0 := by
  rw [torsionBasisVector, ← map_nsmul]
  apply (T.ker _).2
  intro i
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  by_cases h : i = j
  · subst h; simp [nsmul_eq_mul, hl0]
  · simp [h]

theorem pow_dvd_of_sum_smul_torsionBasisVector_eq_zero (T : PicardTorsionBasis l k F) (c : ℕ) (a : Fin T.w → ℤ) (h : ∑ i, a i • torsionBasisVector T c i = 0) :
    ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i := by
  rw [sum_smul_torsionBasisVector] at h
  intro i
  exact pow_dvd_of_norm_mul_inv_pow_le_one c (a i) ((T.ker _).1 h i)

theorem exists_eq_sum_smul_torsionBasisVector (T : PicardTorsionBasis l k F) (c : ℕ) (y : Pic k F) (hy : (l ^ c : ℕ) • y = 0) :
    ∃ a : Fin T.w → ℤ, y = ∑ i, a i • torsionBasisVector T c i := by
  obtain ⟨v, rfl⟩ := T.rng y c hy
  have hv : ∀ i, ‖(l : ℚ_[l]) ^ c * v i‖ ≤ 1 := by
    have := (T.ker ((l ^ c : ℕ) • v)).1 (by rw [map_nsmul]; exact hy)
    intro i; simpa [nsmul_eq_mul] using this i
  choose n hn using fun i => exists_nat_norm_sub_le_inv_pow _ (hv i) c
  refine ⟨fun i => (n i : ℤ), ?_⟩
  rw [sum_smul_torsionBasisVector, ← sub_eq_zero, ← map_sub]
  apply (T.ker _).2
  intro i
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  have h0 : (0:ℝ) < (l:ℝ)^c := pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) c
  have e1 : v i - (((n i : ℕ) : ℤ) : ℚ_[l]) * ((l : ℚ_[l]) ^ c)⁻¹ =
      ((l : ℚ_[l]) ^ c * v i - (n i : ℚ_[l])) * ((l : ℚ_[l]) ^ c)⁻¹ := by
    rw [Int.cast_natCast]; field_simp
  simp only [Pi.sub_apply]
  rw [e1, norm_mul, norm_inv, padic_norm_prime_pow₂, inv_inv]
  calc _ ≤ ((l:ℝ)^c)⁻¹ * (l:ℝ)^c := mul_le_mul_of_nonneg_right (hn i) h0.le
    _ = 1 := inv_mul_cancel₀ h0.ne'

theorem norm_endomorphism_matrix_entry_le_one (T : PicardTorsionBasis l k F) (f : Pic k F →+ Pic k F) :
    ∀ i j, ‖(epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)) i j‖ ≤ 1 := by
  intro i j
  have h := map_b_eq_b_matrix_mulVec T f (Pi.single j 1)
  rw [(T.ker _).2 (fun i => by by_cases h : i = j <;> simp [h]), map_zero] at h
  have h2 := (T.ker _).1 h.symm i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2

theorem charpoly_eq_map_of_charpoly_mod_pow (T : PicardTorsionBasis l k F) (s : ConstantPreservingAut₃ k F) (P : Polynomial ℤ)
    (hpic0 : ∀ (x : Pic k F) (r : ℕ), (l ^ r : ℕ) • x = 0 → x ∈ PadicSections.G.HR.pic0Set k F)
    (hW : ∀ c : ℕ, 1 ≤ c → ∀ (x : Fin T.w → Pic k F) (M : Matrix (Fin T.w) (Fin T.w) ℤ),
      (∀ i, x i ∈ PadicSections.G.HR.pic0Set k F ∧ (l ^ c : ℕ) • x i = 0) →
      (∀ a : Fin T.w → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i) →
      (∀ y ∈ PadicSections.G.HR.pic0Set k F, (l ^ c : ℕ) • y = 0 → ∃ a : Fin T.w → ℤ, y = ∑ i, a i • x i) →
      (∀ j, Pic.push s (x j) = ∑ i, M i j • x i) →
      (M.map (Int.cast : ℤ → ZMod (l ^ c))).charpoly = P.map (Int.castRingHom (ZMod (l ^ c)))) :
    (T.m s).charpoly = P.map (Int.castRingHom ℂ_[l]) := by
  have hM := map_b_eq_b_matrix_mulVec T (Pic.push s)
  have hMi := norm_endomorphism_matrix_entry_le_one T (Pic.push s)
  set M := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push s (T.b v) = T.b (M *ᵥ v)
    with hMdef
  let M' : Matrix (Fin T.w) (Fin T.w) ℤ_[l] := fun i j => ⟨M i j, hMi i j⟩
  let φ : ℤ_[l] →+* ℂ_[l] := (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom
  have hTm : T.m s = M'.map φ := by ext i j; rfl
  have hZ : M'.charpoly = P.map (Int.castRingHom ℤ_[l]) := by
    ext n
    rw [← PadicInt.ext_of_toZModPow]
    intro c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · have h0 : (0:ℝ) < (l:ℝ)^c := pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) c
      choose nn hnn using fun i j => exists_nat_norm_sub_le_inv_pow (M i j) (hMi i j) c
      let N : Matrix (Fin T.w) (Fin T.w) ℤ := fun i j => (nn i j : ℤ)
      have hNmap : M'.map (PadicInt.toZModPow c) = N.map (Int.cast : ℤ → ZMod (l ^ c)) := by
        ext i j
        rw [Matrix.map_apply, Matrix.map_apply]
        have hmem : M' i j - ((nn i j : ℕ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ c} := by
          rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
          push_cast
          rw [_root_.zpow_neg, zpow_natCast]; exact hnn i j
        have h1 : PadicInt.toZModPow c (M' i j - ((nn i j : ℕ) : ℤ_[l])) = 0 := by
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact hmem
        rw [map_sub, map_natCast, sub_eq_zero] at h1
        rw [h1]
        show ((nn i j : ℕ) : ZMod (l ^ c)) = (((nn i j : ℕ) : ℤ) : ZMod (l ^ c))
        simp
      have hmat : ∀ j, Pic.push s (torsionBasisVector T c j) = ∑ i, N i j • torsionBasisVector T c i := by
        intro j
        rw [sum_smul_torsionBasisVector, torsionBasisVector, hM, ← sub_eq_zero, ← map_sub]
        apply (T.ker _).2
        intro i
        have ec : (M *ᵥ Pi.single j (((l : ℚ_[l]) ^ c)⁻¹)) i = M i j * ((l : ℚ_[l]) ^ c)⁻¹ := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simp only [Pi.sub_apply, ec, N, Int.cast_natCast]
        rw [← sub_mul, norm_mul, norm_inv, padic_norm_prime_pow₂, inv_inv]
        calc _ ≤ ((l:ℝ)^c)⁻¹ * (l:ℝ)^c := mul_le_mul_of_nonneg_right (hnn i j) h0.le
          _ = 1 := inv_mul_cancel₀ h0.ne'
      have hWc := hW c hc (torsionBasisVector T c) N
        (fun i => ⟨hpic0 _ c (pow_smul_torsionBasisVector T c i), pow_smul_torsionBasisVector T c i⟩)
        (pow_dvd_of_sum_smul_torsionBasisVector_eq_zero T c) (fun y _ hy => exists_eq_sum_smul_torsionBasisVector T c y hy) hmat
      have key : M'.charpoly.map (PadicInt.toZModPow c) = P.map (Int.castRingHom (ZMod (l ^ c))) := by
        rw [← Matrix.charpoly_map, hNmap]; exact hWc
      have := congrArg (fun q => q.coeff n) key
      simp only [Polynomial.coeff_map] at this
      rw [this, Polynomial.coeff_map]
      simp
  rw [hTm, Matrix.charpoly_map, hZ, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

end PadicSections.G.ArtinSchreierPicard
