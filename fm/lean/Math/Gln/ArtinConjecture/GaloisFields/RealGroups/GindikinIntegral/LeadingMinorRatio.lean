import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.RootsOfUnityAveraging
set_option autoImplicit false
open Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def trc {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if a.val < i ∧ b.val < i then M a b else if a = b then 1 else 0

theorem minor_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) : ArtinGalois.AutZ.minor M i = (trc M i).det := rfl

theorem truncation_mul_of_lower {N : ℕ} (L U : Matrix (Fin N) (Fin N) ℂ) (hL : ∀ a b : Fin N, a < b → L a b = 0) (i : ℕ) :
    trc (L * U) i = trc L i * trc U i := by
  ext a b
  simp only [trc, of_apply, mul_apply]
  by_cases ha : a.val < i <;> by_cases hb : b.val < i
  · simp only [ha, hb, and_self, if_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < i
    · simp [hk]
    · have hak : a < k := by rw [Fin.lt_def]; omega
      have hne : a ≠ k := ne_of_lt hak
      simp [hk, hL a k hak, hne]
  · have hne : a ≠ b := fun h => hb (h ▸ ha)
    simp [ha, hb, hne]
  · have hne : a ≠ b := fun h => ha (h ▸ hb)
    simp only [ha, hb, false_and, and_true, if_false, hne]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : a = x
    · subst hx; simp [ha, hne]
    · simp [hx]
  · simp [ha, hb]

theorem det_truncation_lower {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (hL : ∀ a b : Fin N, a < b → L a b = 0)
    (h1 : ∀ a, L a a = 1) (i : ℕ) : (trc L i).det = 1 := by
  have hb : (trc L i).BlockTriangular OrderDual.toDual := by
    intro a b h
    have hab : a < b := by simpa using h
    simp only [trc, of_apply]
    split_ifs with h2
    · exact hL a b hab
    · exact absurd ‹a = b› (ne_of_lt hab)
    · rfl
  rw [det_of_lowerTriangular _ hb]
  refine Finset.prod_eq_one fun a _ => ?_
  simp only [trc, of_apply]
  split_ifs <;> simp_all

theorem det_truncation_upper {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : ∀ a b : Fin N, b < a → U a b = 0) (i : ℕ) :
    (trc U i).det = ∏ a : Fin N, if a.val < i then U a a else 1 := by
  have hb : (trc U i).BlockTriangular id := by
    intro a b h
    have hab : b < a := h
    simp only [trc, of_apply]
    split_ifs with h2
    · exact hU a b hab
    · exact absurd ‹a = b› (ne_of_gt hab)
    · rfl
  rw [det_of_upperTriangular hb]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [trc, of_apply]
  by_cases h : a.val < i <;> simp [h]

theorem inv_lower {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : ∀ a b : Fin N, a < b → M a b = 0)
    (h1 : ∀ a, M a a = 1) : (∀ a b : Fin N, a < b → M⁻¹ a b = 0) ∧ ∀ a, M⁻¹ a a = 1 := by
  have hb : M.BlockTriangular OrderDual.toDual := fun a b h => hM a b (by simpa using h)
  have hdet : M.det = 1 := by rw [det_of_lowerTriangular _ hb]; simp [h1]
  have hu : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have : Invertible M := invertibleOfIsUnitDet M hu
  have hinv : M⁻¹.BlockTriangular OrderDual.toDual := blockTriangular_inv_of_blockTriangular hb
  have htri : ∀ a b : Fin N, a < b → M⁻¹ a b = 0 := fun a b h => hinv (by simpa using h)
  refine ⟨htri, fun a => ?_⟩
  have h := congrFun (congrFun (mul_nonsing_inv M hu) a) a
  rw [mul_apply, Finset.sum_eq_single a] at h
  · simpa [h1] using h
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h' | h'
    · rw [htri k a h', mul_zero]
    · rw [hM a k h', zero_mul]
  · intro h'; exact absurd (Finset.mem_univ a) h'

theorem exists_lu_decomposition_of_posDef {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) : ∃ L U : Matrix (Fin N) (Fin N) ℂ,
    S = L * U ∧ (∀ a b : Fin N, a < b → L a b = 0) ∧ (∀ a, L a a = 1) ∧ (∀ a b : Fin N, b < a → U a b = 0) := by
  set P := LDL.lowerInv hS
  have hPt : ∀ a b : Fin N, a < b → P a b = 0 := fun a b h => LDL.lowerInv_triangular hS h
  have hPb : P.BlockTriangular OrderDual.toDual := fun a b h => hPt a b (by simpa using h)
  have hPd : P.det ≠ 0 := (isUnit_det_of_invertible P).ne_zero
  have hp : ∀ a, P a a ≠ 0 := by
    rw [det_of_lowerTriangular _ hPb] at hPd
    exact fun a => (Finset.prod_ne_zero_iff.1 hPd) a (Finset.mem_univ a)
  set P' := diagonal (fun a => (P a a)⁻¹) * P
  have hP't : ∀ a b : Fin N, a < b → P' a b = 0 := by
    intro a b h; simp [P', diagonal_mul, hPt a b h]
  have hP'1 : ∀ a, P' a a = 1 := by
    intro a; simp [P', diagonal_mul, inv_mul_cancel₀ (hp a)]
  have hP'u : IsUnit P'.det := by
    rw [det_of_lowerTriangular _ (fun a b h => hP't a b (by simpa using h))]; simp [hP'1]
  obtain ⟨hit, hi1⟩ := inv_lower P' hP't hP'1
  refine ⟨P'⁻¹, P' * S, (nonsing_inv_mul_cancel_left _ _ hP'u).symm, hit, hi1, fun a b hab => ?_⟩
  have hE : P' * S * P'ᴴ = diagonal (fun c => (P c c)⁻¹ * LDL.diagEntries hS c * star (P c c)⁻¹) := by
    have h0 : P * S * Pᴴ = diagonal (LDL.diagEntries hS) := (LDL.diag_eq_lowerInv_conj hS).symm
    simp only [P', conjTranspose_mul, diagonal_conjTranspose]
    rw [show diagonal (fun a => (P a a)⁻¹) * P * S * (Pᴴ * diagonal (star fun a => (P a a)⁻¹)) =
      diagonal (fun a => (P a a)⁻¹) * (P * S * Pᴴ) * diagonal (star fun a => (P a a)⁻¹) by
        simp only [Matrix.mul_assoc], h0, diagonal_mul_diagonal, diagonal_mul_diagonal]
    rfl
  have hU : P' * S = diagonal (fun c => (P c c)⁻¹ * LDL.diagEntries hS c * star (P c c)⁻¹) * P'⁻¹ᴴ := by
    have hu' : IsUnit P'ᴴ.det := by rw [det_conjTranspose]; exact hP'u.star
    rw [← hE, conjTranspose_nonsing_inv, mul_nonsing_inv_cancel_right _ _ hu']
  rw [hU, diagonal_mul, conjTranspose_apply, hit b a hab, star_zero, mul_zero]

theorem minor_ratio {N : ℕ} (L U S : Matrix (Fin N) (Fin N) ℂ) (hS : S = L * U)
    (hL : ∀ a b : Fin N, a < b → L a b = 0) (hL1 : ∀ a, L a a = 1) (hU : ∀ a b : Fin N, b < a → U a b = 0)
    (hdet : S.det ≠ 0) (i : Fin N) : U i i = ArtinGalois.AutZ.minor S (i + 1) / ArtinGalois.AutZ.minor S i := by
  have hm : ∀ k : ℕ, ArtinGalois.AutZ.minor S k = ∏ a : Fin N, if a.val < k then U a a else 1 := by
    intro k
    rw [minor_eq, hS, truncation_mul_of_lower L U hL, det_mul, det_truncation_lower L hL hL1, one_mul, det_truncation_upper U hU]
  have hUd : ∀ a, U a a ≠ 0 := by
    have h1 : S.det = ∏ a, U a a := by
      have hLd : L.det = 1 := by
        have := det_truncation_lower L hL hL1 N
        have e : trc L N = L := by ext a b; simp [trc]
        rwa [e] at this
      rw [hS, det_mul, hLd, one_mul, det_of_upperTriangular (fun a b h => hU a b h)]
    rw [h1] at hdet
    exact fun a => (Finset.prod_ne_zero_iff.1 hdet) a (Finset.mem_univ a)
  have hne : ArtinGalois.AutZ.minor S i ≠ 0 := by
    rw [hm]
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    split_ifs
    · exact hUd a
    · exact one_ne_zero
  have hsucc : ArtinGalois.AutZ.minor S (i + 1) = ArtinGalois.AutZ.minor S i * U i i := by
    rw [hm, hm]
    have hpt : ∀ a : Fin N, (if a.val < i.val + 1 then U a a else 1) =
        (if a.val < i.val then U a a else 1) * (if a = i then U a a else 1) := by
      intro a
      by_cases h1 : a.val < i.val
      · have : a ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
        simp [h1, this, Nat.lt_succ_of_lt h1]
      · by_cases h2 : a = i
        · subst h2; simp
        · have : ¬ a.val < i.val + 1 := fun h => h2 (Fin.ext (by omega))
          simp [h1, h2, this]
    rw [Finset.prod_congr rfl fun a _ => hpt a, Finset.prod_mul_distrib]
    simp
  rw [hsucc, mul_div_cancel_left₀ _ hne]

end ArtinGaloisProofs.GindikinIntegralSplit
