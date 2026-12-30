import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.UnipotentDeterminant
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section N
variable (zz : Fin r × Fin (n - j - 1) → Q.x.K) (z : Fin r → Q.x.K)

theorem nn_prod (hrj : r < j) : (Q.nZ n r j zz - 1) * (Q.nCol n r j z - 1) = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < r
  · have h0 : (Q.nZ n r j zz - 1) i k = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply]
      by_cases h : i = k
      · subst h; simp [QL.nZ]
      · simp only [QL.nZ, Matrix.of_apply, if_neg h]; rw [dif_neg (by omega)]; simp
    rw [h0, zero_mul]
  · have h0 : (Q.nCol n r j z - 1) k c = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply]
      by_cases h : k = c
      · subst h; simp [QL.nCol]
      · simp only [QL.nCol, Matrix.of_apply, if_neg h]; rw [dif_neg (by omega)]; simp
    rw [h0, mul_zero]

theorem NN_eq_nZ_add_nCol_sub_one (hrj : r < j) : NN Q n r j zz z = Q.nZ n r j zz + Q.nCol n r j z - 1 := by
  have h := nn_prod Q zz z hrj
  unfold NN
  calc Q.nZ n r j zz * Q.nCol n r j z
      = (Q.nZ n r j zz - 1) * (Q.nCol n r j z - 1) + Q.nZ n r j zz + Q.nCol n r j z - 1 := by noncomm_ring
    _ = _ := by rw [h, zero_add]

theorem N_low (hrj : r < j) (i c : Fin n) (hi : r ≤ i.val) : NN Q n r j zz z i c = if i = c then 1 else 0 := by
  rw [NN_eq_nZ_add_nCol_sub_one Q zz z hrj, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; simp [QL.nZ, QL.nCol]
  · simp only [QL.nZ, QL.nCol, Matrix.of_apply, if_neg h]; rw [dif_neg (by omega), dif_neg (by omega)]; simp

theorem NN_apply_of_col_lt (hrj : r < j) (i c : Fin n) (hc : c.val < j) : NN Q n r j zz z i c = if i = c then 1 else 0 := by
  rw [NN_eq_nZ_add_nCol_sub_one Q zz z hrj, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; simp [QL.nZ, QL.nCol]
  · simp only [QL.nZ, QL.nCol, Matrix.of_apply, if_neg h]; rw [dif_neg (by omega), dif_neg (by omega)]; simp

theorem N_z (hrj : r < j) (hjn : j < n) (i : Fin r) :
    NN Q n r j zz z ⟨i.val, by have := i.isLt; omega⟩ ⟨j, hjn⟩ = z i := by
  have hi := i.isLt
  rw [NN_eq_nZ_add_nCol_sub_one Q zz z hrj, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j, hjn⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
  simp only [QL.nZ, QL.nCol, Matrix.of_apply, if_neg hne]
  simp [hi]

theorem NN_apply_upper_right (hrj : r < j) (p : Fin r × Fin (n - j - 1)) :
    NN Q n r j zz z ⟨p.1.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ ⟨j + 1 + p.2.val, by have := p.2.isLt; omega⟩ = zz p := by
  have h1 := p.1.isLt; have h2 := p.2.isLt
  rw [NN_eq_nZ_add_nCol_sub_one Q zz z hrj, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  have hne : (⟨p.1.val, by omega⟩ : Fin n) ≠ ⟨j + 1 + p.2.val, by omega⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
  simp only [QL.nZ, QL.nCol, Matrix.of_apply, if_neg hne]
  rw [dif_pos ⟨h1, by simp⟩, dif_neg (by omega)]
  simp only [add_zero, sub_zero]
  congr 1
  exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp only; omega))

theorem N_sq (hrj : r < j) : (NN Q n r j zz z - 1) * (NN Q n r j zz z - 1) = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < r
  · have h0 : (NN Q n r j zz z - 1) i k = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply, NN_apply_of_col_lt Q zz z hrj i k (by omega), sub_self]
    rw [h0, zero_mul]
  · have h0 : (NN Q n r j zz z - 1) k c = 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply, N_low Q zz z hrj k c (by omega), sub_self]
    rw [h0, mul_zero]

theorem N_inv (hrj : r < j) : NN Q n r j zz z * (1 - (NN Q n r j zz z - 1)) = 1 := by
  have h := N_sq Q zz z hrj
  calc NN Q n r j zz z * (1 - (NN Q n r j zz z - 1)) = 1 - (NN Q n r j zz z - 1) * (NN Q n r j zz z - 1) := by
        noncomm_ring
    _ = 1 := by rw [h, sub_zero]
end N

theorem barM_map_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  simp only [QL.entrywiseConjugate, Matrix.map_mul]
theorem barM_map_one {n : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  simp [QL.entrywiseConjugate]

theorem sX_eJ_apply_of_add_le (h2 : 2 * r < n) (hjr : j + r ≤ n) (i c : Fin n) : Q.sX n r (Q.eJ n r j) i c =
    if i = c then 1 else if n - r ≤ i.val ∧ c.val + (n - r) = i.val then 2 * Q.δv else 0 := by
  by_cases hic : i = c
  · simp [QL.sX, hic]
  simp only [QL.sX, Matrix.of_apply, if_neg hic]
  by_cases h : r ≤ i.val ∧ c.val < r
  · rw [dif_pos h]; simp only [QL.eJ]
    split_ifs with h3 h4 h4 <;> simp only [map_one, map_zero, mul_one, mul_zero] at * <;> omega
  · rw [dif_neg h, if_neg (by omega)]
end ArtinGaloisProofs.CoreIntegrability
