import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma gm_val {M : Mx n 𝕜} (h : IsUnit (of M)) (a b : Fin n) : (gm M).val a b = M a b := by
  rw [gm, dif_pos h]; rfl

lemma unit_low (M : Mx n 𝕜) (h : ∀ a b : Fin n, a < b → M a b = 0) (hd : ∀ a, M a a ≠ 0) : IsUnit (of M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_lowerTriangular (of M) (fun a b hab => h a b hab)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)

lemma isUnit_of_upperTriangular (M : Mx n 𝕜) (h : ∀ a b : Fin n, b < a → M a b = 0) (hd : ∀ a, M a a ≠ 0) : IsUnit (of M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular (M := of M) (fun a b hab => h a b hab)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)

def pr (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

lemma rot_val (a : Fin n) : (finRotate n a).val = if a.val + 1 = n then 0 else a.val + 1 := by
  cases n with
  | zero => exact a.elim0
  | succ k =>
    by_cases h : a = Fin.last k
    · subst h; simp
    · have h2 : a.val < k := Fin.val_lt_last h
      rw [coe_finRotate_of_ne_last h, if_neg (by omega)]

lemma rot_symm (a : Fin n) : ((finRotate n).symm a).val = pr n a.val := by
  obtain ⟨c, rfl⟩ := (finRotate n).surjective a
  rw [Equiv.symm_apply_apply, rot_val, pr]
  have := c.isLt
  by_cases h : c.val + 1 = n
  · rw [if_pos h, if_pos rfl]; omega
  · rw [if_neg h, if_neg (by omega)]; omega

lemma conj (g : GL (Fin n) 𝕜) (a b : Fin n) :
    ((sg n)⁻¹ * g * sg n : GL (Fin n) 𝕜).val a b = g.val ((finRotate n).symm a) ((finRotate n).symm b) := by
  have h1 : ∀ (M : Matrix (Fin n) (Fin n) 𝕜) (c d : Fin n), ((sg n : GL (Fin n) 𝕜).val * M) c d = M (finRotate n c) d := by
    intro M c d
    simp [sg, pm, Matrix.mul_apply, Matrix.one_apply]
  have h2 : ∀ (M : Matrix (Fin n) (Fin n) 𝕜) (c d : Fin n), (M * (sg n : GL (Fin n) 𝕜).val) c (finRotate n d) = M c d := by
    intro M c d
    simp [sg, pm, Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨c, rfl⟩ := (finRotate n).surjective a
  obtain ⟨d, rfl⟩ := (finRotate n).surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Units.val_mul, h2, ← h1 ((sg n)⁻¹ * g : GL (Fin n) 𝕜).val c d, ← Units.val_mul, mul_inv_cancel_left]

def upF (r : ℕ) (G : ℕ → ℕ → 𝕜) (a b : ℕ) : 𝕜 := if a < r ∧ b < r then G a b else if a = b then 1 else 0

lemma up_val (h : r ≤ n) (g : GL (Fin r) 𝕜) (G : ℕ → ℕ → 𝕜) (hG : ∀ a b : Fin r, g.val a b = G a.val b.val) (a b : Fin n) :
    (up h g).val a b = upF r G a.val b.val := by
  have e : (up h g).val = 1 + inc 𝕜 n r * (g.val - 1) * (inc 𝕜 n r)ᵀ := rfl
  rw [e, Matrix.add_apply, Matrix.mul_apply, upF]
  simp only [Matrix.mul_apply, transpose_apply, inc, of_apply]
  by_cases hab : a.val < r ∧ b.val < r
  · rw [if_pos hab, Finset.sum_eq_single (⟨b.val, hab.2⟩ : Fin r), Finset.sum_eq_single (⟨a.val, hab.1⟩ : Fin r)]
    · simp [Matrix.one_apply, hG, Fin.ext_iff]
    · intro l _ hl
      rw [if_neg (fun hh => hl (Fin.ext hh.symm)), zero_mul]
    · simp
    · intro k _ hk
      rw [if_neg (fun hh => hk (Fin.ext hh.symm)), mul_zero]
    · simp
  · rw [if_neg hab, Finset.sum_eq_zero, add_zero, Matrix.one_apply]
    · simp [Fin.ext_iff]
    · intro k _
      by_cases hb : b.val = k.val
      · have ha : ¬ a.val < r := fun ha => hab ⟨ha, hb ▸ k.isLt⟩
        rw [Finset.sum_eq_zero, zero_mul]
        intro l _
        rw [if_neg (fun hh : a.val = l.val => ha (hh ▸ l.isLt)), zero_mul]
      · rw [if_neg hb, mul_zero]

lemma mul_col (C D : Matrix (Fin n) (Fin n) 𝕜) (z0 : Fin n) (hC : ∀ a k, k ≠ z0 → C a k = if a = k then 1 else 0) (a b : Fin n) :
    (C * D) a b = C a z0 * D z0 b + if a = z0 then 0 else D a b := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  congr 1
  by_cases h : a = z0
  · rw [if_pos h]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.ne_of_mem_erase hk
    rw [hC a k hk', if_neg (fun hh : a = k => hk' (hh ▸ h)), zero_mul]
  · rw [if_neg h, Finset.sum_eq_single a]
    · rw [hC a a h, if_pos rfl, one_mul]
    · intro k hk hka
      rw [hC a k (Finset.ne_of_mem_erase hk), if_neg (Ne.symm hka), zero_mul]
    · intro hh; exact absurd (Finset.mem_erase.mpr ⟨h, Finset.mem_univ a⟩) hh

lemma mul_row (M U : Matrix (Fin n) (Fin n) 𝕜) (z0 : Fin n) (hU : ∀ k b, k ≠ z0 → U k b = if k = b then 1 else 0) (a b : Fin n) :
    (M * U) a b = M a z0 * U z0 b + if b = z0 then 0 else M a b := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  congr 1
  by_cases h : b = z0
  · rw [if_pos h]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.ne_of_mem_erase hk
    rw [hU k b hk', if_neg (fun hh => hk' (hh.trans h)), mul_zero]
  · rw [if_neg h, Finset.sum_eq_single b]
    · rw [hU b b h, if_pos rfl, mul_one]
    · intro k hk hkb
      rw [hU k b (Finset.ne_of_mem_erase hk), if_neg hkb, mul_zero]
    · intro hh; exact absurd (Finset.mem_erase.mpr ⟨h, Finset.mem_univ b⟩) hh

end GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
