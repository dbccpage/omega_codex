import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.MatrixEntries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ww (j : ℕ) (t : 𝕜) (y : Fin (n - 2 - j) → 𝕜) : Fin n → 𝕜 := fun c =>
  if c.val = 0 then t⁻¹ else if h : j + 2 ≤ c.val then -(y ⟨c.val - (j + 2), by have := c.isLt; omega⟩ / t) else 0
def SingleRowUnipotent (j : ℕ) (t r : 𝕜) (y : Fin (n - 2 - j) → 𝕜) : Mx n 𝕜 := fun a b =>
  if a = b then 1 else if a.val = j then r * ww j t y (finRotate n b) else 0

theorem key (j : ℕ) (h : j + 3 ≤ n) (t : 𝕜) (ht : t ≠ 0) (y : Fin (n - 2 - j) → 𝕜) (b : Fin n) :
    ∑ c, ww j t y c * RowEntriesMatrix j t y c b = if b.val = 0 then 1 else 0 := by
  by_cases hb : b.val = 0
  · rw [if_pos hb, Finset.sum_eq_single b]
    · unfold ww RowEntriesMatrix; rw [if_pos hb, if_pos hb, if_pos hb]; exact inv_mul_cancel₀ ht
    · intro c _ hc
      have : c.val ≠ 0 := fun h' => hc (Fin.ext (by omega))
      unfold RowEntriesMatrix; rw [if_neg this, if_neg hc, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg hb]
    have hz : (⟨0, by omega⟩ : Fin n) ≠ b := fun h' => hb (by rw [← h'])
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin n) b hz]
    · unfold ww RowEntriesMatrix
      simp only [if_true, if_neg hb]
      by_cases h2 : j + 2 ≤ b.val
      · rw [dif_pos h2, dif_pos h2]; field_simp; ring
      · rw [dif_neg h2, dif_neg h2]; simp
    · intro c _ hc
      have : c.val ≠ 0 := fun h' => hc.1 (Fin.ext h')
      unfold RowEntriesMatrix; rw [if_neg this, if_neg hc.2, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro h'; exact absurd (Finset.mem_univ _) h'

theorem ww0 (j : ℕ) (t : 𝕜) (y : Fin (n - 2 - j) → 𝕜) (c : Fin n) (h1 : c.val ≠ 0) (h2 : c.val < j + 2) : ww j t y c = 0 := by
  unfold ww; rw [if_neg h1, dif_neg (by omega)]

theorem sum_singleRowUnipotent_mul (j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (y : Fin (n - 2 - j) → 𝕜) (N : Mx n 𝕜) (a b : Fin n) :
    ∑ c, SingleRowUnipotent j t r y a c * N c b = N a b + if a.val = j then r * ∑ c, ww j t y (finRotate n c) * N c b else 0 := by
  have e : ∀ c, SingleRowUnipotent j t r y a c * N c b = (if c = a then N c b else 0) + (if a.val = j then r * (ww j t y (finRotate n c) * N c b) else 0) := by
    intro c
    unfold SingleRowUnipotent
    by_cases h1 : a = c
    · subst h1
      by_cases h2 : a.val = j
      · rw [ww0 j t y _ (by rw [rot, if_neg (by omega)]; omega) (by rw [rot, if_neg (by omega)]; omega)]; simp
      · simp [h2]
    · by_cases h2 : a.val = j
      · simp [h1, Ne.symm h1, h2, mul_assoc]
      · simp [h1, Ne.symm h1, h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h2 : a.val = j
  · simp only [h2, if_true, Finset.mul_sum]
  · simp [h2]

theorem singleRowUnipotent_apply_of_le (j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (y : Fin (n - 2 - j) → 𝕜) (a b : Fin n) (hab : b ≤ a) :
    SingleRowUnipotent j t r y a b = if a = b then 1 else 0 := by
  unfold SingleRowUnipotent
  by_cases h1 : a = b
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    have h3 : b.val ≤ a.val := hab
    have h4 : a.val ≠ b.val := fun h' => h1 (Fin.ext h')
    by_cases h2 : a.val = j
    · rw [if_pos h2, ww0 j t y _ (by rw [rot, if_neg (by omega)]; omega) (by rw [rot, if_neg (by omega)]; omega), mul_zero]
    · rw [if_neg h2]

theorem isUnit_singleRowUnipotent (j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (y : Fin (n - 2 - j) → 𝕜) : IsUnit (of (SingleRowUnipotent j t r y : Mx n 𝕜)) := by
  refine unit_up _ (fun a b hab => ?_) (fun i => ?_)
  · rw [singleRowUnipotent_apply_of_le j h t r y a b hab.le, if_neg hab.ne']
  · rw [singleRowUnipotent_apply_of_le j h t r y i i le_rfl, if_pos rfl]; exact one_ne_zero

theorem sum_superdiagonal_eq_neg_div_mul (j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (y : Fin (n - 2 - j) → 𝕜) :
    (∑ a : Fin n, ∑ b : Fin n, if 0 ≤ a.val ∧ a.val + 1 = b.val then SingleRowUnipotent j t r y a b else 0) = -(r / t * y ⟨0, by omega⟩) := by
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin n), Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin n)]
  · rw [if_pos ⟨Nat.zero_le _, rfl⟩]
    unfold SingleRowUnipotent
    rw [if_neg (fun h' => by simpa using congrArg Fin.val h'), if_pos rfl]
    have e : (finRotate n ⟨j + 1, by omega⟩).val = j + 2 := by rw [rot, if_neg (by show j + 1 + 1 ≠ n; omega)]
    unfold ww
    rw [if_neg (by omega), dif_pos (by omega)]
    have : (⟨(finRotate n ⟨j + 1, by omega⟩).val - (j + 2), by omega⟩ : Fin (n - 2 - j)) = ⟨0, by omega⟩ := Fin.ext (by show _ - _ = 0; omega)
    rw [this]; ring
  · intro b _ hb
    rw [if_neg]; rintro ⟨_, h2⟩; exact hb (Fin.ext h2.symm)
  · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro a _ ha
    have h2 : a.val ≠ j := fun h' => ha (Fin.ext h')
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hc : 0 ≤ a.val ∧ a.val + 1 = b.val
    · rw [if_pos hc]; unfold SingleRowUnipotent
      rw [if_neg (fun h' => by rw [h'] at hc; omega), if_neg h2]
    · rw [if_neg hc]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem two (j : ℕ) (h : j + 3 ≤ n) (t r : 𝕜) (y : Fin (n - 2 - j) → 𝕜) (ht : t ≠ 0) :
    ∃ v : GL (Fin n) 𝕜, Uni v ∧ sup 0 v = -(r / t * y ⟨0, by omega⟩) ∧ sg n * uj j t y * tv (j + 1) 0 r = v * (sg n * uj j t y) := by
  refine ⟨gm (SingleRowUnipotent j t r y), fun a b hab => ?_, ?_, ?_⟩
  · rw [gv _ (isUnit_singleRowUnipotent j h t r y)]; exact singleRowUnipotent_apply_of_le j h t r y a b hab
  · unfold sup; rw [gv _ (isUnit_singleRowUnipotent j h t r y)]; exact sum_superdiagonal_eq_neg_div_mul j h t r y
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, uj_eq_gm_rowEntriesMatrix, transvectionUnit_eq_gm, gv _ (isUnit_singleRowUnipotent j h t r y), gv _ (isUnit_rowEntriesMatrix j t ht y), gv _ (isUnit_transvection_matrix _ _ (by omega) r), Matrix.mul_assoc]
    ext a b
    rw [cyclicPermutation_mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [cyclicPermutation_mul_apply]
    show ∑ c, RowEntriesMatrix j t y (finRotate n a) c * Tm (⟨j + 1, by omega⟩ : Fin n).val 0 r c b = ∑ c, SingleRowUnipotent j t r y a c * (fun c b => RowEntriesMatrix j t y (finRotate n c) b : Mx n 𝕜) c b
    rw [sum_mul_transvectionMatrix _ _ _ (by simp), sum_singleRowUnipotent_mul j h, Equiv.sum_comp (finRotate n) (fun c => ww j t y c * RowEntriesMatrix j t y c b), key j h t ht]
    congr 1
    have e : RowEntriesMatrix j t y (finRotate n a) ⟨j + 1, by omega⟩ = if a.val = j then 1 else 0 := by
      unfold RowEntriesMatrix
      have hr := rot a
      by_cases h1 : a.val + 1 = n
      · rw [if_pos h1] at hr
        rw [if_pos hr, if_neg (by simp), dif_neg (by simp), if_neg (by omega)]
      · rw [if_neg h1] at hr
        rw [if_neg (by omega)]
        by_cases h2 : a.val = j
        · rw [if_pos h2, if_pos (Fin.ext (by rw [hr, h2]))]
        · rw [if_neg h2, if_neg (fun h' => h2 (by have := congrArg Fin.val h'; simp only at this; omega))]
    rw [e]
    by_cases h1 : b.val = 0 <;> by_cases h2 : a.val = j <;> simp [h1, h2]

theorem main : St_s1 := fun 𝕜 _ n j h t r z y ht => ⟨one j h t r z ht, two j h t r y ht, three j h t y⟩

end GeneralLinearForms.Proofs₂.UnipotentMatrixIdentities
