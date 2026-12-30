import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.RowColumnProducts

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

def bN (b : Tri r → 𝕜) (i j : ℕ) : 𝕜 :=
  if h : i ≤ j ∧ j < r then b ⟨(⟨i, lt_of_le_of_lt h.1 h.2⟩, ⟨j, h.2⟩), h.1⟩ else 0
def zN (z : Fin r → 𝕜) (i : ℕ) : 𝕜 := if h : i < r then z ⟨i, h⟩ else 0
def ExtendedMatrixEntry {l : ℕ} (Y : Fin r → Fin l → 𝕜) (i j : ℕ) : 𝕜 := if h : i < r ∧ j < l then Y ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma lowerTriangular_val_apply (b : Tri r → 𝕜) (hd : ∀ i, b (dgT i) ≠ 0) (a c : Fin r) : (lw b).val a c = bN b c.val a.val := by
  have hu : IsUnit (of (fun a c => tri b c a : Mx r 𝕜)) := by
    refine unit_low _ (fun a c hac => ?_) (fun a => ?_)
    · simp only [tri, of_apply]; rw [dif_neg (not_le.mpr hac)]
    · simp only [tri, of_apply]; rw [dif_pos le_rfl]; exact hd a
  rw [ArchimedeanWhittakerIntegrals.lw, gm_val hu, bN]
  simp only [tri, of_apply]
  by_cases h : c ≤ a
  · rw [dif_pos h, dif_pos ⟨h, a.isLt⟩]
  · rw [dif_neg h, dif_neg (fun hh => h hh.1)]

lemma bN_jt_eq_ite (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) (i j : ℕ) :
    bN (jt t z b') i j = if i ≤ j ∧ j < r + 1 then (if i = 0 then (if j = 0 then t else zN z (j - 1)) else bN b' (i - 1) (j - 1)) else 0 := by
  unfold bN
  by_cases h : i ≤ j ∧ j < r + 1
  · rw [dif_pos h, if_pos h]
    simp only [jt]
    by_cases h0 : i = 0
    · rw [dif_pos h0, if_pos h0]
      by_cases h1 : j = 0
      · rw [dif_pos h1, if_pos h1]
      · rw [dif_neg h1, if_neg h1, zN, dif_pos (by omega)]
    · rw [dif_neg h0, if_neg h0, dif_pos (by omega)]
  · rw [dif_neg h, if_neg h]

def cjF (t : 𝕜) (Z : ℕ → 𝕜) (a b : ℕ) : 𝕜 := if b = 0 then (if a = 0 then t else Z (a - 1)) else if a = b then 1 else 0

lemma cj_val_apply (t : 𝕜) (ht : t ≠ 0) (z : Fin r → 𝕜) (a b : Fin n) : (cj r t z : GL (Fin n) 𝕜).val a b = cjF t (zN z) a.val b.val := by
  rw [ArchimedeanWhittakerIntegrals.cj, gm_val]
  · simp only [cjF, zN, Fin.ext_iff]
  · refine unit_low _ (fun a b hab => ?_) (fun a => ?_)
    · have : a.val < b.val := hab
      rw [if_neg (by omega), if_neg hab.ne]
    · by_cases h : a.val = 0
      · rw [if_pos h, if_pos h]; exact ht
      · rw [if_neg h, if_pos rfl]; exact one_ne_zero

def ujF (j : ℕ) (t : 𝕜) (Y : ℕ → 𝕜) (a b : ℕ) : 𝕜 := if a = 0 then (if b = 0 then t else if j + 2 ≤ b then Y (b - (j + 2)) else 0) else if a = b then 1 else 0

lemma uj_val_eq_ujF (t : 𝕜) (ht : t ≠ 0) (y : Fin (n - 2 - r) → 𝕜) (a b : Fin n) : (uj r t y : GL (Fin n) 𝕜).val a b = ujF r t (zN y) a.val b.val := by
  rw [uj, gm_val]
  · simp only [ujF, zN, Fin.ext_iff]
    have := b.isLt
    split_ifs <;> first | rfl | omega
  · refine isUnit_of_upperTriangular _ (fun a b hab => ?_) (fun a => ?_)
    · have : b.val < a.val := hab
      rw [if_neg (by omega), if_neg hab.ne']
    · by_cases h : a.val = 0
      · rw [if_pos h, if_pos h]; exact ht
      · rw [if_neg h, if_pos rfl]; exact one_ne_zero

def hYF (r : ℕ) (G Y : ℕ → ℕ → 𝕜) (a b : ℕ) : 𝕜 :=
  if a < r then (if b < r then G a b else if r < b then Y a (b - r - 1) else 0) else if a = b then 1 else 0

lemma isUnit_of_block_entries (hr : r ≤ n) (g : GL (Fin r) 𝕜) (M : Mx n 𝕜) (h1 : ∀ a b : Fin n, ¬ a.val < r → M a b = if a = b then 1 else 0)
    (h2 : ∀ (a b : Fin n) (ha : a.val < r) (hb : b.val < r), M a b = g.val ⟨a, ha⟩ ⟨b, hb⟩) : IsUnit (of M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.twoBlockTriangular_det (of M) (fun a : Fin n => a.val < r)
    (fun i hi j hj => by
      rw [of_apply, h1 i j hi, if_neg]
      intro hh; exact hi (hh ▸ hj))]
  let e : {a : Fin n // a.val < r} ≃ Fin r :=
    ⟨fun a => ⟨a.1.val, a.2⟩, fun b => ⟨⟨b.val, lt_of_lt_of_le b.isLt hr⟩, b.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  have e1 : toSquareBlockProp (of M) (fun a : Fin n => a.val < r) = g.val.submatrix e e := by
    ext a b
    exact h2 a.1 b.1 a.2 b.2
  have e2 : toSquareBlockProp (of M) (fun a : Fin n => ¬ a.val < r) = 1 := by
    ext a b
    show M a.1 b.1 = _
    rw [h1 a.1 b.1 a.2, Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [e1, e2, Matrix.det_submatrix_equiv_self, Matrix.det_one, mul_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit

lemma hY_val_eq_hYF (hr : r ≤ n) (g : GL (Fin r) 𝕜) (G : ℕ → ℕ → 𝕜) (hG : ∀ a b : Fin r, g.val a b = G a.val b.val) (Y : Fin r → Fin (n - r - 1) → 𝕜) (a b : Fin n) :
    (hY g Y : GL (Fin n) 𝕜).val a b = hYF r G (ExtendedMatrixEntry Y) a.val b.val := by
  rw [hY, gm_val]
  · simp only [hYF, ExtendedMatrixEntry, Fin.ext_iff]
    have := b.isLt
    by_cases ha : a.val < r
    · rw [dif_pos ha, if_pos ha]
      by_cases hb : b.val < r
      · rw [dif_pos hb, if_pos hb, hG]
      · rw [dif_neg hb, if_neg hb]
        by_cases hc : r < b.val
        · rw [dif_pos hc, if_pos hc, dif_pos ⟨ha, by omega⟩]
        · rw [dif_neg hc, if_neg hc]
    · rw [dif_neg ha, if_neg ha]
  · refine isUnit_of_block_entries hr g _ (fun a b ha => ?_) (fun a b ha hb => ?_)
    · rw [dif_neg ha]
    · rw [dif_pos ha, dif_pos hb]

end GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
