import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.CauchyDeterminant
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
variable {R : Type} [Field R] {k : ℕ}

open PowerSeries
private def cc (α : Fin k → R) (n : ℤ) : R := if h : 0 < k then bidiagonalOrbit α n ⟨0, h⟩ else 0
private theorem cauchy_coeff_eq_ite_of_le {α : Fin k → R} (h : ∀ i, α i ≠ 0) (n : ℕ) (l : n + 1 ≤ k) : cc α n = if n + 1 = k then 1 else 0 := by
  rw [cc, dif_pos (by omega), bidiagonalOrbit_apply_of_le h _ _ l]; rfl
private theorem jt {α : Fin k → R} (h : ∀ i, α i ≠ 0) (a : Fin k → ℤ) :
    bidiagonalOrbitDet α a = det (of fun l i : Fin k => cc α (a l + (l.rev : ℕ) + (i : ℕ))) := by
  let B : Matrix (Fin k) (Fin k) R := of fun r i => (bidiagonalMatrix α ^ ((i : ℕ) : ℤ)) ⟨0, i.pos⟩ r
  have e : ∀ a : Fin k → ℤ, det (of fun l i : Fin k => cc α (a l + (l.rev : ℕ) + (i : ℕ))) = bidiagonalOrbitDet α a * det B := fun a => by
    rw [bidiagonalOrbitDet, ← det_mul]
    congr 1
    ext l i
    rw [of_apply, cc, dif_pos i.pos, bidiagonalOrbit_add h]
    simp only [mul_apply, mulVec, dotProduct, B, of_apply, mul_comm]
  have := e 0
  rw [bidiagonalOrbitDet_zero h, one_mul, det_of_upperTriangular fun a b l => ?_, Finset.prod_eq_one fun i _ => ?_] at this
  · rw [e, ← this, mul_one]
  · have := i.val_rev
    rw [of_apply, Pi.zero_apply, zero_add, ← Nat.cast_add, cauchy_coeff_eq_ite_of_le h _ (by omega), if_pos (by omega)]
  · have := a.val_rev
    have : b < a := l
    rw [of_apply, Pi.zero_apply, zero_add, ← Nat.cast_add, cauchy_coeff_eq_ite_of_le h _ (by omega), if_neg (by omega)]
private theorem pad {m : ℕ} {α : Fin (k + m) → R} (h : ∀ i, α i ≠ 0) (a : Fin k → ℤ) :
    bidiagonalOrbitDet α (Fin.append a 0) = det (of fun l i : Fin k => cc α (a l + (l.rev : ℕ) + (m + i : ℕ))) := by
  rw [jt h, ← det_submatrix_equiv_self finSumFinEquiv]
  set M := (of fun l i : Fin (k + m) => cc α (Fin.append a 0 l + (l.rev : ℕ) + (i : ℕ))).submatrix finSumFinEquiv finSumFinEquiv with hM
  rw [← fromBlocks_toBlocks M]
  have lo : ∀ (l : Fin m) (i : Fin (k + m)), i ≤ k + l → cc α (Fin.append a (0 : Fin m → ℤ) (Fin.natAdd k l) + ((Fin.natAdd k l).rev : ℕ) + (i : ℕ)) =
      if i = k + l then 1 else 0 := fun l i q => by
    have := (Fin.natAdd k l).val_rev
    rw [Fin.val_natAdd] at this
    rw [Fin.append_right, Pi.zero_apply, zero_add, ← Nat.cast_add, cauchy_coeff_eq_ite_of_le h _ (by omega)]
    exact if_congr (by omega) rfl rfl
  rw [show toBlocks₂₁ M = 0 from Matrix.ext fun l i => (lo l (Fin.castAdd m i) (by simp; omega)).trans (if_neg (by simp; omega)),
    det_fromBlocks_zero₂₁, det_of_upperTriangular (M := toBlocks₂₂ M) fun l i q =>
      (lo l (Fin.natAdd k i) (by simpa using le_of_lt q)).trans (if_neg (by simpa using Fin.val_ne_of_ne (ne_of_lt q))),
    Finset.prod_eq_one (f := fun l => toBlocks₂₂ M l l) fun l _ => (lo l (Fin.natAdd k l) le_rfl).trans (if_pos rfl), mul_one]
  congr 1
  ext l i
  simp only [hM, toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left, Fin.append_left, Fin.val_rev, Fin.val_castAdd]
  congr 1
  omega
private theorem dom {m : ℕ} {a : Fin k → ℤ} (h : 0 ≤ a) : Dom (Fin.append a (0 : Fin m → ℤ)) ↔ Dom a := by
  refine ⟨fun d i j l => by simpa using d (show Fin.castAdd m i ≤ Fin.castAdd m j from l), fun d i j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro l <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at l ⊢
  exacts [d l, h i, by omega, le_rfl]
private theorem gen {α : Fin k → R} (h : ∀ i, α i ≠ 0) (d : ℕ) : ∀ i : Fin k, d + i + 1 = k →
    (∏ l ∈ Finset.Ici i, (1 - C (α l) * X)) * (mk fun t => bidiagonalOrbit α t i) = X ^ d := by
  have st : ∀ i : Fin k, (1 - C (α i) * X) * (mk fun t => bidiagonalOrbit α t i) =
      if q : i + 1 < k then X * mk fun t => bidiagonalOrbit α t ⟨i + 1, q⟩ else 1 := fun i => by
    ext t
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_mk]
    cases t with
    | zero =>
      rw [bidiagonalOrbit_apply_of_le h 0 i (by omega)]
      split_ifs <;> first | omega | simp
    | succ t =>
      rw [coeff_succ_X_mul, coeff_mk, Nat.cast_succ, bidiagonalOrbit_succ h, bidiagonalMatrix_mulVec_apply]
      split_ifs <;> simp [coeff_succ_X_mul, coeff_one]
  induction d with
  | zero =>
    intro i q
    rw [show Finset.Ici i = {i} by ext l; simp; omega, Finset.prod_singleton, st, dif_neg (by omega), pow_zero]
  | succ d ih =>
    intro i q
    have l : i + 1 < k := by omega
    rw [show Finset.Ici i = insert i (Finset.Ici ⟨i + 1, l⟩) by 
        ext l; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega,
      Finset.prod_insert (by simp [Fin.le_def]), mul_right_comm, st, dif_pos l, mul_assoc, mul_comm (mk _),
      ih _ (by simp only; omega), pow_succ']
private theorem prod_one_sub_mul_mk_eq_X_pow {α : Fin k → R} (h : ∀ i, α i ≠ 0) (e r : ℕ) (q : e + r + 1 = k) :
    (∏ l, (1 - C (α l) * X)) * (mk fun t => cc α (t + e)) = X ^ r := by
  have p : 0 < k := by omega
  have := gen h (e + r) ⟨0, p⟩ q
  rw [show Finset.Ici (⟨0, p⟩ : Fin k) = Finset.univ by ext l; simp [Fin.le_def]] at this
  apply mul_left_cancel₀ (pow_ne_zero e X_ne_zero)
  rw [← pow_add, ← this, mul_left_comm]
  congr 1
  ext t
  rw [coeff_X_pow_mul', coeff_mk, coeff_mk]
  split_ifs with l
  · rw [← Nat.cast_add, Nat.sub_add_cancel l, cc, dif_pos p]
  · rw [bidiagonalOrbit_apply_of_le h _ _ (by simp only; omega), if_neg (by simp only; omega)]
theorem cauchy_holds : Cauchy := by
  intro R _ k m A A' s s' c c' z z' p p'
  obtain ⟨α, h, rfl⟩ := exists_fin_enumeration_ne_zero A c z
  obtain ⟨β, h', rfl⟩ := exists_fin_enumeration_ne_zero A' c' z'
  obtain rfl := (schurFunctionExistsUnique_holds R _ _ c z).unique p (isSchur_bidiagonalOrbitDet h)
  obtain rfl := (schurFunctionExistsUnique_holds R _ _ c' z').unique p' (isSchur_bidiagonalOrbitDet h')
  have e := cauchyA_all h' (Finset.univ.val.map α) fun i => mk fun t => cc α (t + (m + i : ℕ))
  have e1 : ∀ i : Fin k, ((Finset.univ.val.map α).map fun a => 1 - C a * X).prod * (mk fun t => cc α (t + (m + i : ℕ))) = X ^ (i.rev : ℕ) :=
    fun i => by rw [Multiset.map_map]; exact prod_one_sub_mul_mk_eq_X_pow h _ _ (by have := i.val_rev; omega)
  simp only [e1] at e
  rw [cauchyA_X h'] at e
  generalize hP : Multiset.prod (M := R⟦X⟧) (Multiset.bind _ _) = P at e ⊢
  have u : constantCoeff P ≠ 0 := by
    rw [← hP, map_multiset_prod, Multiset.map_bind]
    simp
  have e2 := congrArg (P⁻¹ * ·) e
  simp only [← mul_assoc, PowerSeries.inv_mul_cancel P u, one_mul] at e2
  rw [← PowerSeries.inv_mul_cancel P u]
  congr 1
  ext n
  rw [← coeff_mul_X_pow P⁻¹ (∑ i : Fin k, (i.rev : ℕ)) n, e2, cauchyA_D]
  simp only [coeff_mk]
  rw [cauchy_binet_sum_dominant (fun t i => cc α (t + (m + i : ℕ))) (bidiagonalOrbit β)]
  refine finsum_congr fun a => finsum_congr fun q => ?_
  simp only [dom q.1, pad h]
  split_ifs
  exacts [rfl, zero_mul _]
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
