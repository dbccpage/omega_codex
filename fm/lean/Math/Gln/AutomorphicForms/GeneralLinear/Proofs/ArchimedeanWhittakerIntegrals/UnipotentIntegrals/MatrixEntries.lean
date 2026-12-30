import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem gv (A : Mx n 𝕜) (h : IsUnit (of A)) : (gm A).val = of A := by
  unfold gm; rw [dif_pos h]; rfl

theorem unit_low (A : Mx n 𝕜) (h1 : ∀ a b, a < b → A a b = 0) (h2 : ∀ i, A i i ≠ 0) : IsUnit (of A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_lowerTriangular (of A) (fun a b hab => h1 a b hab)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h2 i

theorem unit_up (A : Mx n 𝕜) (h1 : ∀ a b, b < a → A a b = 0) (h2 : ∀ i, A i i ≠ 0) : IsUnit (of A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_upperTriangular (M := of A) (fun a b hab => h1 a b hab)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h2 i

theorem cyclicPermutation_mul_apply (M : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) : ((sg n : GL (Fin n) 𝕜).val * M) a b = M (finRotate n a) b := by
  show (((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (finRotate n) (Equiv.refl _)) * M) a b = _
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem rot (a : Fin n) : (finRotate n a).val = if a.val + 1 = n then 0 else a.val + 1 := by
  obtain _ | m := n
  · exact a.elim0
  · rw [coe_finRotate]
    by_cases h : a = Fin.last m
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'; apply h; ext; simp only [Fin.val_last]; omega

def Tm (p q : ℕ) (r : 𝕜) : Mx n 𝕜 := fun i k => if i = k then 1 else if i.val = p ∧ k.val = q then r else 0
def ColumnEntriesMatrix (j : ℕ) (t : 𝕜) (z : Fin j → 𝕜) : Mx n 𝕜 := fun a b =>
  if b.val = 0 then (if a.val = 0 then t else if h : a.val - 1 < j then z ⟨a.val - 1, h⟩ else 0) else if a = b then 1 else 0
def RowEntriesMatrix (j : ℕ) (t : 𝕜) (y : Fin (n - 2 - j) → 𝕜) : Mx n 𝕜 := fun a b =>
  if a.val = 0 then (if b.val = 0 then t else if h : j + 2 ≤ b.val then y ⟨b.val - (j + 2), by have := b.isLt; omega⟩ else 0) else if a = b then 1 else 0

theorem transvectionUnit_eq_gm (p q : ℕ) (r : 𝕜) : (tv p q r : GL (Fin n) 𝕜) = gm (Tm p q r) := rfl
theorem cj_eq_gm_columnEntriesMatrix (j : ℕ) (t : 𝕜) (z : Fin j → 𝕜) : (cj j t z : GL (Fin n) 𝕜) = gm (ColumnEntriesMatrix j t z) := rfl
theorem uj_eq_gm_rowEntriesMatrix (j : ℕ) (t : 𝕜) (y : Fin (n - 2 - j) → 𝕜) : (uj j t y : GL (Fin n) 𝕜) = gm (RowEntriesMatrix j t y) := rfl

theorem isUnit_transvection_matrix (p q : ℕ) (h : q < p) (r : 𝕜) : IsUnit (of (Tm p q r : Mx n 𝕜)) := by
  refine unit_low _ (fun a b hab => ?_) (fun i => ?_)
  · unfold Tm; rw [if_neg hab.ne, if_neg]
    rintro ⟨h1, h2⟩; have : a.val < b.val := hab; omega
  · unfold Tm; rw [if_pos rfl]; exact one_ne_zero

theorem isUnit_columnEntriesMatrix (j : ℕ) (t : 𝕜) (ht : t ≠ 0) (z : Fin j → 𝕜) : IsUnit (of (ColumnEntriesMatrix j t z : Mx n 𝕜)) := by
  refine unit_low _ (fun a b hab => ?_) (fun i => ?_)
  · have : a.val < b.val := hab
    unfold ColumnEntriesMatrix; rw [if_neg (by omega), if_neg hab.ne]
  · unfold ColumnEntriesMatrix
    by_cases hi : i.val = 0
    · rw [if_pos hi, if_pos hi]; exact ht
    · rw [if_neg hi, if_pos rfl]; exact one_ne_zero

theorem isUnit_rowEntriesMatrix (j : ℕ) (t : 𝕜) (ht : t ≠ 0) (y : Fin (n - 2 - j) → 𝕜) : IsUnit (of (RowEntriesMatrix j t y : Mx n 𝕜)) := by
  refine unit_up _ (fun a b hab => ?_) (fun i => ?_)
  · have : b.val < a.val := hab
    unfold RowEntriesMatrix; rw [if_neg (by omega), if_neg hab.ne']
  · unfold RowEntriesMatrix
    by_cases hi : i.val = 0
    · rw [if_pos hi, if_pos hi]; exact ht
    · rw [if_neg hi, if_pos rfl]; exact one_ne_zero

theorem sum_mul_transvectionMatrix (M : Mx n 𝕜) (q : ℕ) (pp : Fin n) (h : pp.val ≠ q) (r : 𝕜) (a b : Fin n) :
    ∑ c, M a c * Tm pp.val q r c b = M a b + if b.val = q then M a pp * r else 0 := by
  have e : ∀ c, M a c * Tm pp.val q r c b = (if c = b then M a c else 0) + (if c = pp then (if b.val = q then M a c * r else 0) else 0) := by
    intro c
    unfold Tm
    by_cases h1 : c = b
    · subst h1
      by_cases h2 : c = pp
      · subst h2; simp [h]
      · simp [h2]
    · by_cases h2 : c = pp
      · subst h2; by_cases h3 : b.val = q <;> simp [h1, h3]
      · have : c.val ≠ pp.val := fun h' => h2 (Fin.ext h')
        simp [h1, h2, this]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem snoc_lt {j : ℕ} (z : Fin j → 𝕜) (r : 𝕜) (i : ℕ) (h : i < j) (h' : i < j + 1) : Fin.snoc (α := fun _ => 𝕜) z r ⟨i, h'⟩ = z ⟨i, h⟩ := by
  simp [Fin.snoc, h]
theorem snoc_eq {j : ℕ} (z : Fin j → 𝕜) (r : 𝕜) (i : ℕ) (h : i = j) (h' : i < j + 1) : Fin.snoc (α := fun _ => 𝕜) z r ⟨i, h'⟩ = r := by
  subst h; simp [Fin.snoc]

theorem one (j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (z : Fin j → 𝕜) (ht : t ≠ 0) :
    (cj j t z * tv (j + 1) 0 r : GL (Fin n) 𝕜) = cj (j + 1) t (Fin.snoc (α := fun _ => 𝕜) z r) := by
  apply Units.ext
  rw [Units.val_mul, cj_eq_gm_columnEntriesMatrix, cj_eq_gm_columnEntriesMatrix, transvectionUnit_eq_gm, gv _ (isUnit_columnEntriesMatrix j t ht z), gv _ (isUnit_columnEntriesMatrix _ t ht _), gv _ (isUnit_transvection_matrix _ _ (by omega) r)]
  ext a b
  rw [Matrix.mul_apply]
  show ∑ c, ColumnEntriesMatrix j t z a c * Tm (⟨j + 1, by omega⟩ : Fin n).val 0 r c b = ColumnEntriesMatrix (j + 1) t _ a b
  rw [sum_mul_transvectionMatrix _ _ _ (by simp)]
  unfold ColumnEntriesMatrix
  by_cases hb : b.val = 0
  · simp only [hb, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    by_cases h0 : a.val = 0
    · have : a ≠ ⟨j + 1, by omega⟩ := fun h' => by rw [h'] at h0; simp at h0
      simp [h0, this]
    · by_cases h1 : a.val - 1 < j
      · have : a ≠ ⟨j + 1, by omega⟩ := fun h' => by rw [h'] at h1; simp at h1
        rw [if_neg h0, if_neg h0, dif_pos h1, dif_pos (by omega), if_neg this, snoc_lt _ _ _ h1]; simp
      · by_cases h2 : a.val = j + 1
        · have : a = ⟨j + 1, by omega⟩ := Fin.ext h2
          rw [if_neg h0, if_neg h0, dif_neg h1, dif_pos (by omega), if_pos this, snoc_eq _ _ _ (by omega)]; simp
        · have : a ≠ ⟨j + 1, by omega⟩ := fun h' => h2 (by rw [h'])
          rw [if_neg h0, if_neg h0, dif_neg h1, dif_neg (by omega), if_neg this]; simp
  · simp [hb]

theorem three (j : ℕ) (h : j + 3 ≤ n) (t : 𝕜) (y : Fin (n - 2 - j) → 𝕜) (hy : y ⟨0, by omega⟩ = 0) :
    (uj j t y : GL (Fin n) 𝕜) = uj (j + 1) t fun i => y ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  rw [uj_eq_gm_rowEntriesMatrix, uj_eq_gm_rowEntriesMatrix]
  congr 1
  funext a b
  unfold RowEntriesMatrix
  by_cases h0 : a.val = 0
  · by_cases hb : b.val = 0
    · simp [h0, hb]
    · rw [if_pos h0, if_pos h0, if_neg hb, if_neg hb]
      by_cases h1 : j + 1 + 2 ≤ b.val
      · rw [dif_pos h1, dif_pos (by omega)]
        congr 1; apply Fin.ext; show b.val - (j + 2) = b.val - (j + 1 + 2) + 1; omega
      · rw [dif_neg h1]
        by_cases h2 : j + 2 ≤ b.val
        · rw [dif_pos h2, ← hy]; congr 1; apply Fin.ext; show b.val - (j + 2) = 0; omega
        · rw [dif_neg h2]
  · simp [h0]

end GeneralLinearForms.Proofs₂.UnipotentMatrixIdentities
