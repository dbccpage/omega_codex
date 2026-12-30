import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.WeylBlockConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentColumn
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.BlockWeylConjugation (column_val_apply)

variable {R : Type} [CommRing R] {n l p : ℕ}

def cm (n p : ℕ) (x : Fin p → R) : Matrix (Fin n) (Fin n) R := of fun r s => if h : r.val < p ∧ s.val = p then x ⟨r.val, h.1⟩ else 0

theorem col_val (x : Fin p → R) : (RankinSelbergDefinitions.col p x : GL (Fin n) R).val = 1 + cm n p x := by
  ext r s
  rw [column_val_apply, Matrix.add_apply, Matrix.one_apply, cm, of_apply]
  by_cases h : r.val < p ∧ s.val = p
  · have : r ≠ s := fun e => by rw [e] at h; omega
    simp [h, this]
  · simp [h]
theorem uni_val (X : Blk n l → R) : (uni X : GL (Fin n) R).val = 1 + blk X := rfl
theorem blk_add (X Y : Blk n l → R) : blk (X + Y) = blk X + blk Y := by
  ext r s; simp only [blk, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
theorem uni_add (X Y : Blk n l → R) : (uni (X + Y) : GL (Fin n) R) = uni X * uni Y := by
  apply Units.ext
  rw [Units.val_mul, uni_val, uni_val, uni_val, blk_add, add_mul, mul_add, mul_add, blk_mul]; simp only [one_mul, mul_one, add_zero]; abel
theorem cm_blk (h : l ≤ p) (x : Fin p → R) (Z : Blk n l → R) : cm n p x * blk Z = 0 := by
  ext r s
  rw [mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [cm, blk, of_apply]
  by_cases h1 : r.val < p ∧ t.val = p
  · have : ¬ (t.val < l ∧ l ≤ s.val) := fun e => by omega
    simp [this]
  · simp [h1]
theorem sum_le {n p : ℕ} (hp : p ≤ n) (f : Fin n → R) (h : ∀ t : Fin n, p ≤ t.val → f t = 0) : ∑ t, f t = ∑ t : Fin p, f (Fin.castLE hp t) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hp)))]
  · rw [Finset.sum_map]; rfl
  · intro t _ ht
    refine h t (not_lt.1 fun e => ht ?_)
    exact Finset.mem_map.2 ⟨⟨t.val, e⟩, Finset.mem_univ _, Fin.ext rfl⟩
theorem last_eq_dite (x : Fin p → R) : lastEntry x = if h : 0 < p then x ⟨p - 1, by omega⟩ else 0 := by
  unfold lastEntry
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨p - 1, by omega⟩]
    · rw [if_pos]; simp; omega
    · intro b _ hb
      rw [if_neg]; intro e; exact hb (Fin.ext (by simp; omega))
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    exact absurd a.2 (by omega)

section
variable {i : ℕ}
theorem block_upperColumn_apply (x : Fin p → R) (r s : Fin (i + l)) : blk (eU p x : Blk (i + l) l → R) r s = if h : r.val < l ∧ l ≤ s.val ∧ s.val = p then x ⟨r.val, by omega⟩ else 0 := by
  simp only [blk, of_apply, eU]
  by_cases h1 : r.val < l ∧ l ≤ s.val
  · by_cases h2 : s.val = p
    · simp [h1, h2]
    · have : ¬ (r.val < l ∧ l ≤ s.val ∧ s.val = p) := fun e => h2 e.2.2
      simp [h1, h2, this]
  · have : ¬ (r.val < l ∧ l ≤ s.val ∧ s.val = p) := fun e => h1 ⟨e.1, e.2.1⟩
    simp [h1, this]
theorem blk_cm (hp : p ≤ i + l) (h : l ≤ p) (X : Blk (i + l) l → R) (x : Fin p → R) : blk X * cm (i + l) p x = blk (eU p (sh hp X x) : Blk (i + l) l → R) := by
  ext r s
  rw [mul_apply, block_upperColumn_apply]
  by_cases h2 : s.val = p
  · rw [sum_le hp _ (fun t ht => by simp [cm, not_lt.2 ht])]
    by_cases h1 : r.val < l
    · rw [dif_pos ⟨h1, h2 ▸ h, h2⟩]
      unfold sh
      refine Finset.sum_congr rfl fun t _ => ?_
      have : (Fin.castLE hp ⟨r.val, by omega⟩ : Fin (i + l)) = r := Fin.ext rfl
      simp [cm, h2, this]
    · rw [dif_neg (fun e => h1 e.1)]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [blk, h1]
  · rw [dif_neg (fun e => h2 e.2.2)]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [cm, h2]
theorem blk_eU_mul_cm_eq_zero (y x : Fin p → R) : blk (eU p y : Blk (i + l) l → R) * cm (i + l) p x = 0 := by
  ext r s
  rw [mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [block_upperColumn_apply]
  by_cases h1 : r.val < l ∧ l ≤ t.val ∧ t.val = p
  · have : ¬ (t.val < p ∧ s.val = p) := fun e => by omega
    simp [cm, this]
  · simp [h1]
theorem superdiag_unipotent_upperColumn (x : Fin p → R) : sup 0 (uni (eU p x : Blk (i + l) l → R) : GL (Fin (i + l)) R) = if p = l ∧ p < i + l then lastEntry x else 0 := by
  unfold SymmetricFunctions.sup
  have e : ∀ a b : Fin (i + l), (if 0 ≤ a.val ∧ a.val + 1 = b.val then (uni (eU p x : Blk (i + l) l → R) : GL (Fin (i + l)) R).val a b else 0) =
      if h : a.val + 1 = l ∧ b.val = l ∧ p = l then x ⟨a.val, by omega⟩ else 0 := by
    intro a b
    rw [uni_val, Matrix.add_apply, block_upperColumn_apply, Matrix.one_apply]
    by_cases h1 : a.val + 1 = b.val
    · have h0 : a ≠ b := fun e => by rw [e] at h1; omega
      by_cases h2 : a.val + 1 = l ∧ b.val = l ∧ p = l
      · have : a.val < l ∧ l ≤ b.val ∧ b.val = p := by omega
        rw [if_pos ⟨Nat.zero_le _, h1⟩, if_neg h0, dif_pos this, dif_pos h2, zero_add]
      · have : ¬ (a.val < l ∧ l ≤ b.val ∧ b.val = p) := by omega
        rw [if_pos ⟨Nat.zero_le _, h1⟩, if_neg h0, dif_neg this, dif_neg h2, zero_add]
    · have : ¬ (a.val + 1 = l ∧ b.val = l ∧ p = l) := by omega
      rw [if_neg (fun e => h1 e.2), dif_neg this]
  simp only [e]
  by_cases h : p = l ∧ p < i + l
  · rw [if_pos h, last_eq_dite]
    obtain ⟨rfl, h2⟩ := h
    split_ifs with h0
    · rw [Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin (i + p)), Finset.sum_eq_single (⟨p, h2⟩ : Fin (i + p))]
      · rw [dif_pos]; simp; omega
      · intro b _ hb
        rw [dif_neg]; intro e; exact hb (Fin.ext e.2.1)
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [dif_neg]; intro e; exact ha (Fin.ext (by simp; omega))
      · simp
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [dif_neg]; intro e; omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [dif_neg]; intro e; exact h ⟨e.2.2, by have := b.2; omega⟩
end

theorem uni_uni {n l : ℕ} (X : Blk n l → R) : Uni (uni X : GL (Fin n) R) := by
  intro a b hab
  rw [uni_val, Matrix.add_apply, Matrix.one_apply]
  have : ¬ (a.val < l ∧ l ≤ b.val) := fun e => by have : b.val ≤ a.val := hab; omega
  simp [blk, this]

theorem main : ReductionTheory.St_mat → UnipotentColumnIdentities := by
  intro hm R _ i l p hp X x h
  refine ⟨?_, ?_, ?_, superdiag_unipotent_upperColumn x, uni_add X⟩
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, uni_val, uni_val, col_val, blk_add]
    simp only [add_mul, mul_add, one_mul, mul_one, cm_blk h, blk_cm hp h, add_zero]; abel
  · apply Units.ext
    rw [Units.val_mul, uni_val, col_val, col_val, add_mul, mul_add, mul_add, blk_eU_mul_cm_eq_zero]
    simp only [one_mul, mul_one, add_zero]
    rw [add_assoc, add_comm (cm _ _ _)]
    congr 1
    ext r s
    rw [Matrix.add_apply, block_upperColumn_apply]
    simp only [cm, of_apply, lo]
    by_cases h1 : r.val < p ∧ s.val = p
    · by_cases h2 : r.val < l
      · have : r.val < l ∧ l ≤ s.val ∧ s.val = p := ⟨h2, h1.2 ▸ h, h1.2⟩
        rw [dif_pos h1, dif_pos this, dif_pos h1]; simp [not_le.2 h2]
      · have : ¬ (r.val < l ∧ l ≤ s.val ∧ s.val = p) := fun e => h2 e.1
        rw [dif_pos h1, dif_neg this, dif_pos h1]; simp [not_lt.1 h2]
    · have : ¬ (r.val < l ∧ l ≤ s.val ∧ s.val = p) := fun e => h1 ⟨by omega, e.2.2⟩
      simp [h1, this]
  · rw [uni_add, (hm R (i + l)).sup 0 _ _ (uni_uni _) (uni_uni _), superdiag_unipotent_upperColumn]
    split_ifs with h1
    · obtain ⟨rfl, _⟩ := h1
      rw [last_eq_dite]
      split_ifs with h0
      · rw [add_eq_left]
        unfold sh
        refine Finset.sum_eq_zero fun s _ => ?_
        have : ¬ ((Fin.castLE hp ⟨p - 1, by omega⟩ : Fin (i + p)).val < p ∧ p ≤ (Fin.castLE hp s).val) := fun e => by
          have := s.2; simp at e; omega
        simp [blk, this]
      · simp
    · simp

end GeneralLinearForms.Proofs₂.UnipotentColumn
