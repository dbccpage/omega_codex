import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

section pure
variable {R : Type} [CommRing R] {m n : ℕ}

def sb (h : m ≤ n) (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R := A.submatrix (Fin.castLE h) (Fin.castLE h)

theorem sum_low (h : m ≤ n) (f : Fin n → R) (hf : ∀ k : Fin n, m ≤ k.val → f k = 0) : ∑ k, f k = ∑ k' : Fin m, f (Fin.castLE h k') := by
  have e : ∑ k' : Fin m, f (Fin.castLE h k') = ∑ k ∈ Finset.univ.map (Fin.castLEEmb h), f k := by
    rw [Finset.sum_map]; rfl
  rw [e]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k ?_).symm
  by_contra hlt
  exact hk (Finset.mem_map.2 ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem upperLeftBlock_mul₅ (h : m ≤ n) (A B : Matrix (Fin n) (Fin n) R) (hB : ∀ (k : Fin n) (j : Fin m), m ≤ k.val → B k (Fin.castLE h j) = 0) :
    sb h (A * B) = sb h A * sb h B := by
  ext i j
  simp only [sb, submatrix_apply, mul_apply]
  exact sum_low h _ fun k hk => by rw [hB k j hk, mul_zero]

theorem upperLeftBlock_one₇ (h : m ≤ n) : sb h (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [sb, submatrix_apply, one_apply, Fin.ext_iff, Fin.val_castLE]

theorem q1_low (h : m ≤ n) (hm : 0 < m) (g : GL (Fin n) R) (hg : IsUnipotentFromRow 1 g) (k : Fin n) (j : Fin m) (hk : m ≤ k.val) : g.val k (Fin.castLE h j) = 0 := by
  have hj := j.2
  rw [hg k (Fin.castLE h j) (by omega) (by rw [Fin.le_def]; simp; omega), if_neg]
  intro e; have := congrArg Fin.val e; simp at this; omega

theorem up_low (Mt : MatApi R n) (h : m ≤ n) (x : GL (Fin m) R) (k : Fin n) (j : Fin m) (hk : m ≤ k.val) : (up h x).val k (Fin.castLE h j) = 0 := by
  have hj := j.2
  rw [(Mt.up m h x).2.2.2.2 k (Fin.castLE h j), dif_neg (by omega), if_neg]
  intro e; have := congrArg Fin.val e; simp at this; omega

theorem up_row (Mt : MatApi R n) (h : m ≤ n) (x : GL (Fin m) R) (k l : Fin n) (hk : m ≤ k.val) : (up h x).val k l = if k = l then 1 else 0 := by
  rw [(Mt.up m h x).2.2.2.2 k l, dif_neg (by omega)]

theorem sb_val_up (Mt : MatApi R n) (h : m ≤ n) (x : GL (Fin m) R) : sb h (up h x).val = x.val := by
  ext i j
  simp only [sb, submatrix_apply]
  rw [(Mt.up m h x).2.2.2.2, dif_pos ⟨i.2, j.2⟩]; rfl

theorem blk (Mt : MatApi R n) (h : m ≤ n) (hm : 0 < m) (x : GL (Fin m) R) (b η : GL (Fin n) R) (hb : IsUnipotentFromRow 1 b) (he : up h x = b * η) :
    ∃ b' η' : GL (Fin m) R, x = b' * η' ∧ b'.val = sb h b.val ∧ η'.val = sb h η.val ∧ η'.inv = sb h η.inv := by
  have hbi : IsUnipotentFromRow 1 b⁻¹ := (Mt.qs 1).2.2 b hb
  have hη : η = b⁻¹ * up h x := by rw [he, inv_mul_cancel_left]
  have hηi : η⁻¹ = up h x⁻¹ * b := by rw [hη, _root_.mul_inv_rev, inv_inv, map_inv]
  have z1 : ∀ (k : Fin n) (j : Fin m), m ≤ k.val → η.val k (Fin.castLE h j) = 0 := fun k j hk => by
    rw [hη, Units.val_mul, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : m ≤ l.val
    · rw [up_low Mt h x l j hl, mul_zero]
    · have : (b⁻¹).val k l = 0 := by
        have := q1_low h hm b⁻¹ hbi k ⟨l.val, by omega⟩ hk
        simpa using this
      rw [this, zero_mul]
  have z2 : ∀ (k : Fin n) (j : Fin m), m ≤ k.val → (η⁻¹).val k (Fin.castLE h j) = 0 := fun k j hk => by
    rw [hηi, Units.val_mul, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [up_row Mt h x⁻¹ k l hk]
    split_ifs with e
    · rw [← e, q1_low h hm b hb k j hk, mul_zero]
    · rw [zero_mul]
  refine ⟨⟨sb h b.val, sb h (b⁻¹).val, ?_, ?_⟩, ⟨sb h η.val, sb h (η⁻¹).val, ?_, ?_⟩, ?_, rfl, rfl, rfl⟩
  · rw [← upperLeftBlock_mul₅ h _ _ (q1_low h hm b⁻¹ hbi), ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlock_one₇]
  · rw [← upperLeftBlock_mul₅ h _ _ (q1_low h hm b hb), ← Units.val_mul, inv_mul_cancel, Units.val_one, upperLeftBlock_one₇]
  · rw [← upperLeftBlock_mul₅ h _ _ z2, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlock_one₇]
  · rw [← upperLeftBlock_mul₅ h _ _ z1, ← Units.val_mul, inv_mul_cancel, Units.val_one, upperLeftBlock_one₇]
  · apply Units.ext
    show x.val = sb h b.val * sb h η.val
    rw [← upperLeftBlock_mul₅ h _ _ z1, ← Units.val_mul, ← he, sb_val_up Mt]

end pure

end GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
