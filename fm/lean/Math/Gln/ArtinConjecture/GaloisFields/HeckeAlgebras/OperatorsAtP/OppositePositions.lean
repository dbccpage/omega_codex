import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.LocalAdeles
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation ArtinGaloisProofs.LevelSubgroupCompactOpen
open NumberField IsDedekindDomain
section mat
variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

def op (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : Prop :=
  if Str D w then (i ≠ lastIndex₂ D ∧ j = lastIndex₂ D) else (i = lastIndex₂ D ∧ j ≠ lastIndex₂ D)

lemma blk_iff (i j : Fin D.N) : blk D w (D.N - 1) i j ↔
    (if Str D w then (i = lastIndex₂ D ∧ j ≠ lastIndex₂ D) else (i ≠ lastIndex₂ D ∧ j = lastIndex₂ D)) := by
  have hl : (lastIndex₂ D).val = D.N - 1 := rfl
  have hi := i.isLt
  have hj := j.isLt
  unfold blk
  by_cases hS : Str D w
  · simp only [hS, if_true, Fin.ext_iff, hl]; omega
  · simp only [hS, if_false, Fin.ext_iff, hl]; omega

lemma blk_op (i j : Fin D.N) (h1 : blk D w (D.N - 1) i j) (h2 : op w i j) : False := by
  rw [blk_iff] at h1
  unfold op at h2
  by_cases hS : Str D w
  · simp only [hS, if_true] at h1 h2; exact h2.1 h1.1
  · simp only [hS, if_false] at h1 h2; exact h1.1 h2.1

lemma zd_ratio {π : w.adicCompletion D.K} (hπ : π ≠ 0) (i j : Fin D.N) :
    (zd w π i)⁻¹ * zd w π j = if blk D w (D.N - 1) i j then π else if op w i j then π⁻¹ else 1 := by
  rw [blk_iff]
  unfold op zd
  by_cases hS : Str D w <;> by_cases hi : i = lastIndex₂ D <;> by_cases hj : j = lastIndex₂ D <;>
    simp [hS, hi, hj, hπ]

lemma v_unif {π : w.adicCompletion D.K} (h : IsUnif π) : Valued.v π ≤ 1 := by
  unfold IsUnif at h; rw [h, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)

lemma r1 {π : w.adicCompletion D.K} (hπ : IsUnif π) (i j : Fin D.N) (z : w.adicCompletion D.K)
    (hz : Valued.v z ≤ 1) (hop : op w i j → z = 0) : Valued.v ((zd w π i)⁻¹ * z * zd w π j) ≤ 1 := by
  rw [mul_comm _ z, mul_assoc, zd_ratio (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ)]
  split_ifs with h1 h2
  · rw [map_mul]; exact mul_le_one' hz (v_unif hπ)
  · rw [hop h2]; simp
  · rw [mul_one]; exact hz

lemma r2 {π : w.adicCompletion D.K} (hπ : IsUnif π) (i j : Fin D.N) (z : w.adicCompletion D.K) (c : ℕ)
    (hb : blk D w (D.N - 1) i j) (hz : Valued.v z ≤ WithZero.exp (-(c : ℤ))) :
    Valued.v ((zd w π i)⁻¹ * z * zd w π j) ≤ WithZero.exp (-(c : ℤ)) := by
  rw [mul_comm _ z, mul_assoc, zd_ratio (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ), if_pos hb, map_mul]
  calc Valued.v z * Valued.v π ≤ Valued.v z * 1 := mul_le_mul' le_rfl (v_unif hπ)
    _ = _ := by rw [mul_one]
    _ ≤ _ := hz

lemma r3 {π : w.adicCompletion D.K} (hπ : IsUnif π) (i j : Fin D.N) (z : w.adicCompletion D.K)
    (hz : Valued.v z ≤ 1) (hb : blk D w (D.N - 1) i j → z = 0) :
    Valued.v (((zd w π i)⁻¹)⁻¹ * z * (zd w π j)⁻¹) ≤ 1 := by
  have e : ((zd w π i)⁻¹)⁻¹ * z * (zd w π j)⁻¹ = z * ((zd w π i)⁻¹ * zd w π j)⁻¹ := by
    rw [mul_inv, inv_inv]; ring
  rw [e, zd_ratio (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ)]
  split_ifs with h1 h2
  · rw [hb h1]; simp
  · rw [inv_inv, map_mul]; exact mul_le_one' hz (v_unif hπ)
  · rw [inv_one, mul_one]; exact hz

lemma conj_entry (E X : GL (Fin D.N) (w.adicCompletion D.K)) (e : Fin D.N → w.adicCompletion D.K)
    (he : ∀ i, e i ≠ 0) (hE : E.val = Matrix.diagonal e) (i j : Fin D.N) :
    (E⁻¹ * X * E).val i j = (e i)⁻¹ * X.val i j * e j := by
  rw [Units.val_mul, Units.val_mul, ArtinGaloisProofs.DoubleCosetSumOperator.inv_val_diag E e hE he, hE, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

lemma diagonal_conj_mem_parahoric (E X : GL (Fin D.N) (w.adicCompletion D.K)) (e : Fin D.N → w.adicCompletion D.K)
    (he : ∀ i, e i ≠ 0) (hE : E.val = Matrix.diagonal e) (c : ℕ)
    (h1 : ∀ i j, Valued.v ((e i)⁻¹ * X.val i j * e j) ≤ 1)
    (h2 : ∀ i j, Valued.v ((e i)⁻¹ * (X⁻¹).val i j * e j) ≤ 1)
    (h3 : ∀ i j, blk D w (D.N - 1) i j → Valued.v ((e i)⁻¹ * X.val i j * e j) ≤ WithZero.exp (-(c : ℤ))) :
    E⁻¹ * X * E ∈ BlockCongruenceSubgroup D w (D.N - 1) c := by
  have einv : (E⁻¹ * X * E)⁻¹ = E⁻¹ * X⁻¹ * E := by group
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
  · rw [conj_entry E X e he hE]; exact h1 i j
  · rw [einv, conj_entry E _ e he hE]; exact h2 i j
  · rw [conj_entry E X e he hE]; exact h3 i j hij

lemma unit_diag {P Q : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} (l0 : Fin D.N)
    (hP : ∀ i j, Valued.v (P i j) ≤ 1) (hQ : ∀ i j, Valued.v (Q i j) ≤ 1) (hPQ : (P * Q) l0 l0 = 1)
    (hs : ∀ l, l ≠ l0 → Valued.v (P l0 l) < 1 ∨ Valued.v (Q l l0) < 1) :
    Valued.v (P l0 l0) = 1 ∧ Valued.v (Q l0 l0) = 1 := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l0)] at hPQ
  have hsum : Valued.v (∑ l ∈ Finset.univ.erase l0, P l0 l * Q l l0) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro l hl
    rw [map_mul]
    rcases hs l (Finset.ne_of_mem_erase hl) with h | h
    · calc Valued.v (P l0 l) * Valued.v (Q l l0) ≤ Valued.v (P l0 l) * 1 := mul_le_mul' le_rfl (hQ l l0)
        _ < 1 := by rw [mul_one]; exact h
    · calc Valued.v (P l0 l) * Valued.v (Q l l0) ≤ 1 * Valued.v (Q l l0) := mul_le_mul' (hP l0 l) le_rfl
        _ < 1 := by rw [one_mul]; exact h
  have hge : 1 ≤ Valued.v (P l0 l0) * Valued.v (Q l0 l0) := by
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    rw [← map_mul] at hlt
    have := Valuation.map_add_lt _ hlt hsum
    rw [hPQ, map_one] at this
    exact lt_irrefl _ this
  constructor
  · refine le_antisymm (hP l0 l0) ?_
    calc (1 : WithZero (Multiplicative ℤ)) ≤ _ := hge
      _ ≤ Valued.v (P l0 l0) * 1 := mul_le_mul' le_rfl (hQ l0 l0)
      _ = _ := mul_one _
  · refine le_antisymm (hQ l0 l0) ?_
    calc (1 : WithZero (Multiplicative ℤ)) ≤ _ := hge
      _ ≤ 1 * Valued.v (Q l0 l0) := mul_le_mul' (hP l0 l0) le_rfl
      _ = _ := one_mul _

lemma inv_col (M : GL (Fin D.N) (w.adicCompletion D.K)) (l0 : Fin D.N) (hM : ∀ l, l ≠ l0 → M.val l l0 = 0)
    (h0 : M.val l0 l0 ≠ 0) (i : Fin D.N) (hi : i ≠ l0) : (M⁻¹).val i l0 = 0 := by
  have h : ((M⁻¹).val * M.val) i l0 = 0 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply, if_neg hi]
  rw [Matrix.mul_apply, Finset.sum_eq_single l0 (fun l _ hl => by rw [hM l hl, mul_zero])
    (fun h => (h (Finset.mem_univ _)).elim)] at h
  exact (mul_eq_zero.1 h).resolve_right h0

lemma inv_row (M : GL (Fin D.N) (w.adicCompletion D.K)) (l0 : Fin D.N) (hM : ∀ l, l ≠ l0 → M.val l0 l = 0)
    (h0 : M.val l0 l0 ≠ 0) (j : Fin D.N) (hj : j ≠ l0) : (M⁻¹).val l0 j = 0 := by
  have h : (M.val * (M⁻¹).val) l0 j = 0 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply, if_neg (Ne.symm hj)]
  rw [Matrix.mul_apply, Finset.sum_eq_single l0 (fun l _ hl => by rw [hM l hl, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)] at h
  exact (mul_eq_zero.1 h).resolve_left h0

end mat
end ArtinGaloisProofs.LevelConjugateDecomposition
