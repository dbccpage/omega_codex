import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] {n : ℕ}

theorem zc (h1 : UnipotentSubgroupClosure) (l : ℕ) (y : GL (Fin n) R) (hy : IsUnipotentTrivialColumns₂ l y) :
    ∃ (x : Fin l → R) (y' : GL (Fin n) R), IsUnipotentTrivialColumns₂ (l + 1) y' ∧ y = y' * RankinSelbergDefinitions.col l x := by
  by_cases hl : l < n
  · let x : Fin l → R := fun a => y.val ⟨a.val, by omega⟩ ⟨l, hl⟩
    have hz : IsUnipotentTrivialColumns₂ l (y * col l (-x)) := ((h1 R n).2.1 l).2.1 _ _ hy (columnUnipotent_col l _)
    refine ⟨x, y * col l (-x), ⟨hz.1, fun a b hb hne => ?_⟩, ?_⟩
    · by_cases hb' : b.val < l
      · exact hz.2 a b hb' hne
      have hbl : b.val = l := by omega
      have hbe : b = ⟨l, hl⟩ := Fin.ext hbl
      rw [Units.val_mul, mul_col, if_pos hbl]
      by_cases ha : a.val < l
      · rw [Finset.sum_eq_single a]
        · rw [dif_pos ha, hy.1 a a le_rfl, if_pos rfl, hbe]
          simp [x]
        · intro c _ hc
          split_ifs with hcl
          · rw [hy.2 a c hcl (Ne.symm hc), zero_mul]
          · rfl
        · simp
      · have hba : b ≤ a := by show b.val ≤ a.val; omega
        rw [hy.1 a b hba, if_neg hne, zero_add]
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with hcl
        · rw [hy.2 a c hcl (fun e => ha (e ▸ hcl)), zero_mul]
        · rfl
    · rw [mul_assoc, ← col_add, neg_add_cancel, col_zero, mul_one]
  · refine ⟨0, y, ⟨hy.1, fun a b _ hne => hy.2 a b (by have := b.2; omega) hne⟩, ?_⟩
    rw [col_zero, mul_one]

theorem mirabolicChain_iff_exists_mul_blockEmbedding (h1 : UnipotentSubgroupClosure) (p : ℕ) (h : p ≤ n) (g : GL (Fin n) R) :
    IsUnipotentFromRow p g ↔ ∃ (y : GL (Fin n) R) (a : GL (Fin p) R), IsUnipotentTrivialColumns₂ p y ∧ g = y * up h a := by
  constructor
  · intro hg
    have hg' : IsUnipotentFromRow p g⁻¹ := ((h1 R n).1 p).2.2 g hg
    have z : ∀ γ : GL (Fin n) R, IsUnipotentFromRow p γ → ∀ c j : Fin n, p ≤ c.val → j.val < p → γ.val c j = 0 := by
      intro γ hγ c j hc hj
      rw [hγ c j hc (by show j.val ≤ c.val; omega), if_neg (fun e => by rw [e] at hc; omega)]
    let B : GL (Fin n) R → Matrix (Fin p) (Fin p) R := fun γ => of fun i j => γ.val (Fin.castLE h i) (Fin.castLE h j)
    have bm : ∀ γ γ' : GL (Fin n) R, IsUnipotentFromRow p γ' → γ * γ' = 1 → B γ * B γ' = 1 := by
      intro γ γ' hγ' e
      ext i j
      rw [mul_apply]
      have := congrArg (fun u : GL (Fin n) R => u.val (Fin.castLE h i) (Fin.castLE h j)) e
      simp only [Units.val_mul, mul_apply, Units.val_one, one_apply] at this
      rw [sum_castLE h _ (fun c hc => by rw [z γ' hγ' c _ hc (by simp), mul_zero])] at this
      simpa [B, one_apply, Fin.ext_iff] using this
    let a : GL (Fin p) R := ⟨B g, B g⁻¹, bm g g⁻¹ hg' (mul_inv_cancel g), bm g⁻¹ g hg (inv_mul_cancel g)⟩
    have key : ∀ i j : Fin n, (g * up h a⁻¹).val i j = if j.val < p then (if i = j then 1 else 0) else g.val i j := by
      intro i j
      rw [Units.val_mul, mul_apply]
      by_cases hj : j.val < p
      · rw [if_pos hj]
        have e : (g * g⁻¹).val i j = if i = j then 1 else 0 := by rw [mul_inv_cancel, Units.val_one, one_apply]
        rw [← e, Units.val_mul, mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [up_apply]
        by_cases hc : c.val < p
        · rw [dif_pos ⟨hc, hj⟩]; rfl
        · rw [dif_neg (fun e => hc e.1), if_neg (fun e : c = j => hc (e ▸ hj)), z _ hg' c j (not_lt.1 hc) hj]
      · rw [if_neg hj]
        simp_rw [up_apply, dif_neg (fun e : _ ∧ j.val < p => hj e.2)]
        simp
    refine ⟨g * (up h a)⁻¹, a, ?_, by simp⟩
    rw [← map_inv]
    refine ⟨fun i j hij => ?_, fun i j hj hne => ?_⟩
    · rw [key]
      split_ifs with h1 h2 h2
      · rfl
      · rfl
      · rw [hg i j (le_trans (not_lt.1 h1) hij) hij, if_pos h2]
      · rw [hg i j (le_trans (not_lt.1 h1) hij) hij, if_neg h2]
    · rw [key, if_pos hj, if_neg hne]
  · rintro ⟨y, a, hy, rfl⟩
    refine ((h1 R n).1 p).2.1 _ _ (fun i j _ hij => hy.1 i j hij) (fun i j hi _ => ?_)
    rw [up_apply, dif_neg (fun e => by omega)]

theorem cj (l : ℕ) (h : l ≤ n) (a : GL (Fin l) R) (x : Fin l → R) :
    up h a * RankinSelbergDefinitions.col l x = RankinSelbergDefinitions.col l (a.val *ᵥ x) * up h a := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, mul_col, col_mul]
  congr 1
  by_cases hj : j.val = l
  · rw [if_pos hj]
    have s1 : ∑ c : Fin n, (if c.val = l then (up h a).val c j else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos hj, up_apply, dif_neg (fun e => by omega), if_pos rfl]
      · intro c _ hc
        rw [if_neg (fun e => hc (Fin.ext (e.trans hj.symm)))]
      · simp
    rw [s1]
    by_cases hi : i.val < l
    · rw [dif_pos hi, mul_one, sum_castLE h _ (fun c hc => dif_neg (not_lt.2 hc))]
      unfold mulVec dotProduct
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc : (Fin.castLE h c).val < l := c.2
      rw [dif_pos hc, up_apply, dif_pos ⟨hi, hc⟩]
      rfl
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with hc
      · rw [up_apply, dif_neg (fun e => hi e.1), if_neg (fun e : i = c => hi (e ▸ hc)), zero_mul]
      · rfl
  · rw [if_neg hj]
    have s0 : ∑ c : Fin n, (if c.val = l then (up h a).val c j else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with hc
      · rw [up_apply, dif_neg (fun e => by omega), if_neg (fun e : c = j => hj (e ▸ hc))]
      · rfl
    rw [s0]
    split_ifs <;> simp

theorem lst_mulVec_eq_lastRow_dotProduct (l : ℕ) (a : GL (Fin l) R) (x : Fin l → R) : lastEntry (a.val *ᵥ x) = lastRow₄ a ⬝ᵥ x := by
  unfold lastEntry lastRow₄ lastEntry mulVec dotProduct
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with e
  · rfl
  · simp

theorem main : UnipotentSubgroupClosure → ColumnMatrixProperties := fun h1 _ _ _ =>
  ⟨fun l x x' => ⟨columnUnipotent_col l x, col_add l x x', col_sup l x⟩, fun l y hy => zc h1 l y hy, fun p h g => mirabolicChain_iff_exists_mul_blockEmbedding h1 p h g,
    fun l h a x => ⟨cj l h a x, lst_mulVec_eq_lastRow_dotProduct l a x⟩⟩

end GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation
