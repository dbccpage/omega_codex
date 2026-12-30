import Mathlib
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FlagDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TriangularFlags.LagrangeIdempotents

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderBasic
open ArtinAllFields.Gal ArtinAllFields.EisensteinLadder Polynomial IsLocalRing

variable {n : ℕ} {R : Type} [CommRing R] {up : Bool}

theorem blockTriangular_of_tri {A : Mat n R} (h : A ∈ tri n R up) : Matrix.BlockTriangular A (side up).symm :=
  fun i j hij => h i j (side_symm_lt_iff.1 hij)

theorem det_tri {A : Mat n R} (h : A ∈ tri n R up) : A.det = ∏ i, A i i := by
  cases up
  · exact Matrix.det_of_isLowerTriangular A fun i j hij => h i j hij
  · exact Matrix.det_of_isUpperTriangular fun i j hij => h i j hij

theorem tri_inverse {A : Mat n R} (h : A ∈ tri n R up) (hd : ∀ i, IsUnit (A i i)) :
    ∃ A' ∈ tri n R up, A * A' = 1 ∧ A' * A = 1 := by
  have hu : IsUnit A.det := by rw [det_tri h]; exact IsUnit.prod_iff.2 fun i _ => hd i
  let := Matrix.invertibleOfIsUnitDet A hu
  exact ⟨A⁻¹, fun i j hij =>
    Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_of_tri h) (side_symm_lt_iff.2 hij),
    Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩

theorem cst_mem [IsLocalRing R] {t : Fin n → R} (ht : ∀ j, t j ∈ maximalIdeal R) {m a i : Fin (n + 1)}
    (h : a < m ∧ a < i ∨ m < a ∧ i < a) : cst t m a i ∈ maximalIdeal R := by
  rcases h with h | h
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨a, by omega⟩ : Fin n)))
      (by rw [if_pos (by dsimp only; omega)]; exact ht _)
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨a - 1, by omega⟩ : Fin n)))
      (by rw [if_pos (by dsimp only; omega)]; exact ht _)

theorem residue_cst [IsLocalRing R] {t : Fin n → R} (ht : ∀ j, t j ∈ maximalIdeal R) {m a i : Fin (n + 1)}
    (h : a < m ∧ a < i ∨ m < a ∧ i < a) : residue R (cst t m a i) = 0 :=
  (residue_eq_zero_iff _).2 (cst_mem ht h)

noncomputable def diagRes [IsLocalRing R] (t : Fin n → R) (ht : ∀ j, t j ∈ maximalIdeal R) (i : Fin (n + 1)) :
    Ot t →+* ResidueField R where
  toFun y := residue R ((Ot.of t).symm y i i)
  map_one' := by simp
  map_mul' x y := by
    rw [Ot.symm_mul, orderMul_apply, map_sum, Finset.sum_eq_single i]
    · simp
    · intro m _ hm
      rw [map_mul, map_mul, residue_cst ht (by rcases lt_or_gt_of_ne hm with h | h <;> simp [h]), zero_mul, zero_mul]
    · simp
  map_zero' := by simp
  map_add' x y := by simp

theorem diagRes_algebraMap [IsLocalRing R] (t : Fin n → R) (ht : ∀ j, t j ∈ maximalIdeal R) (i : Fin (n + 1)) (c : R) :
    diagRes t ht i (algebraMap R (Ot t) c) = residue R c := by
  simp [diagRes, algebraMap_eq_of_smul_one]

theorem mul_single_entry (t : Fin n → R) (y : Ot t) (i a k : Fin (n + 1)) :
    (Ot.of t).symm (y * Ot.of t (Matrix.single i i 1)) a k = if k = i then (Ot.of t).symm y a i else 0 := by
  rw [Ot.symm_mul, orderMul_apply, Finset.sum_eq_single i]
  · rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk, hk.symm]
  · intro m _ hm; simp [hm.symm]
  · simp

theorem single_mul_entry (t : Fin n → R) (y : Ot t) (i a k : Fin (n + 1)) :
    (Ot.of t).symm (Ot.of t (Matrix.single i i 1) * y) a k = if a = i then (Ot.of t).symm y i k else 0 := by
  rw [Ot.symm_mul, orderMul_apply, Finset.sum_eq_single i]
  · rcases eq_or_ne a i with rfl | ha
    · simp
    · simp [ha, ha.symm]
  · intro m _ hm; simp [hm.symm]
  · simp

open scoped Classical in
theorem exists_uni' [IsLocalRing R] [IsDomain R] {D : Type} [Group D] {t : Fin n → R}
    (ht : ∀ j, t j ∈ maximalIdeal R ∧ t j ≠ 0)
    (x : D →* Ot t) (δ : Fin (n + 1) → D →* R) (H : HasFlag x fun i => δ (side up i))
    (hδ : ∀ i g, (Ot.of t).symm (x g) i i - δ i g ∈ maximalIdeal R)
    (h0 : ∃ g, Function.Injective fun i => residue R (δ i g)) :
    ∃ k, IsUni (!up) k ∧ ∀ g, ∃ y ∈ tri n R up, (∀ i, y i i = δ i g) ∧ x g * Ot.of t k = Ot.of t k * Ot.of t y := by
  obtain ⟨g₀, hinj⟩ := h0
  have htm : ∀ j, t j ∈ maximalIdeal R := fun j => (ht j).1
  let lam := fun i => δ i g₀
  have hu : ∀ i j, i ≠ j → IsUnit (lam i - lam j) := fun i j hij => by
    by_contra hnu
    refine hij (hinj ?_)
    have := (residue_eq_zero_iff (lam i - lam j)).2 ((mem_maximalIdeal _).2 hnu)
    rwa [map_sub, sub_eq_zero] at this
  obtain ⟨L, hL, hLd⟩ := exists_lagrange lam hu
  have hN : aeval (x g₀) (∏ j, (X - C (lam j))) = 0 := by
    rw [← Equiv.prod_comp (side up), ← List.prod_ofFn, map_list_prod, List.map_ofFn, ← H fun _ => g₀]
    congr 2; funext i; simp [lam]
  let ε := fun i => aeval (x g₀) (L i)
  have hGε : ∀ i, x g₀ * ε i = lam i • ε i := fun i => by
    obtain ⟨r, hr⟩ := hLd i
    have := congrArg (aeval (x g₀)) hr
    rw [map_mul, map_mul, hN, zero_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
    exact this
  have hεG : ∀ i, ε i * x g₀ = lam i • ε i := fun i => by
    rw [← hGε i]
    have := congrArg (aeval (x g₀)) (mul_comm (L i) X)
    simpa [ε] using this
  have hpε : ∀ (q : Polynomial R) i, aeval (x g₀) q * ε i = q.eval (lam i) • ε i := fun q i => by
    obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (a := lam i) (p := q)
    have := congrArg (fun p => aeval (x g₀) p * ε i) (hr.trans (mul_comm _ _))
    simp only [map_mul, map_sub, aeval_X, aeval_C, sub_mul, mul_assoc, hGε, ← Algebra.smul_def, sub_self, mul_zero,
      sub_eq_zero] at this
    exact this
  have horth : ∀ m i, ε m * ε i = if m = i then ε i else 0 := fun m i => by
    rw [hpε, hL]; split_ifs <;> simp
  have hlam : ∀ i j, i ≠ j → IsUnit (δ (side up i) g₀ - δ (side up j) g₀) := fun i j h =>
    hu _ _ ((side up).injective.ne h)
  have hout : ∀ m i g, Out up m i → ε m * x g * ε i = 0 := fun m i g ho => by
    have hlt := side_symm_lt_iff.2 ho
    have := corner H g₀ hlam (fun j => ε (side up j)) (fun j => hεG _) (fun j => hGε _)
      (le_refl ((side up).symm i)) hlt.le g
    have hne : m ≠ i := by rintro rfl; exact lt_irrefl _ hlt
    simp only [Equiv.apply_symm_apply, mul_sub, sub_mul, ← Algebra.commutes, mul_assoc (algebraMap R _ _),
      horth, if_neg hne, mul_zero, sub_zero] at this
    exact this
  have hdiag : ∀ i g, ε i * x g * ε i = δ i g • ε i := fun i g => by
    have := corner H g₀ hlam (fun j => ε (side up j)) (fun j => hεG _) (fun j => hGε _)
      (le_refl ((side up).symm i)) (le_refl ((side up).symm i)) g
    simp only [Equiv.apply_symm_apply, mul_sub, sub_mul, ← Algebra.commutes, mul_assoc (algebraMap R _ _),
      horth, if_true, sub_eq_zero] at this
    rw [this, Algebra.smul_def]
  let e : Fin (n + 1) → Ot t := fun i => Ot.of t (Matrix.single i i 1)
  let u : Ot t := Ot.of t (Matrix.of fun a m => (Ot.of t).symm (ε m) a m)
  have hue : ∀ i, u * e i = ε i * e i := fun i => (Ot.of t).symm.injective <| by
    ext a k
    simp [e, u, mul_single_entry]
  have hone : (∑ i, e i) = 1 := by
    rw [← map_sum, ← Ot.of_one t]
    congr 1
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  have hεu : ∀ i, ε i * u = ε i * e i := fun i => by
    calc ε i * u = ∑ m, ε i * (u * e m) := by rw [← Finset.mul_sum, ← Finset.mul_sum, hone, mul_one]
      _ = ε i * e i := by
        rw [Finset.sum_eq_single i]
        · rw [hue, ← mul_assoc, horth, if_pos rfl]
        · intro m _ hm; rw [hue, ← mul_assoc, horth, if_neg hm.symm, zero_mul]
        · simp
  have hu1 : ∀ i, residue R ((Ot.of t).symm u i i) = 1 := fun i => by
    have h1 : diagRes t htm i (x g₀) = residue R (lam i) := by
      change residue R ((Ot.of t).symm (x g₀) i i) = _
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact hδ i g₀
    obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (a := lam i) (p := L i)
    have h2 := congrArg (fun p => diagRes t htm i (aeval (x g₀) p)) hr
    simp only [map_sub, map_mul, aeval_X, aeval_C, diagRes_algebraMap, h1, sub_self, zero_mul, sub_eq_zero, hL] at h2
    simpa [u, diagRes, ε] using h2
  let S : Fin (n + 1) → Fin (n + 1) → Prop := fun i a => ¬ Out up a i
  let M : Fin (n + 1) → Mat n R := fun i => Matrix.of fun m a =>
    if S i m ∧ S i a then cst t m a i * (Ot.of t).symm u m a else if m = a then 1 else 0
  have hMtri : ∀ i, (M i).map (residue R) ∈ tri n (ResidueField R) up := by
    intro i m a ho
    have hne : m ≠ a := by rintro rfl; cases up <;> simp [Out] at ho
    simp only [Matrix.map_apply, M, Matrix.of_apply]
    split_ifs with hS
    · rw [map_mul, residue_cst htm, zero_mul]
      cases up <;> simp_all [S, Out] <;> omega
    · exact map_zero _
  have hMdet : ∀ i, IsUnit (M i).det := fun i => by
    rw [← isUnit_map_iff (residue R), RingHom.map_det, RingHom.mapMatrix_apply, det_tri (hMtri i),
      Finset.prod_eq_one]
    · exact isUnit_one
    · intro a _
      simp only [Matrix.map_apply, M, Matrix.of_apply]
      split_ifs with hS
      · have : residue R (cst t a a i) = 1 := by rw [cst_left, map_one]
        rw [map_mul, this, hu1, one_mul]
      · exact map_one _
  choose v hv using fun i => (⟨(M i)⁻¹.mulVec (Pi.single i 1), by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hMdet i), Matrix.one_mulVec]⟩ :
      ∃ v, (M i).mulVec v = Pi.single i 1)
  have hSi : ∀ i, S i i := fun i => by cases up <;> simp [S, Out]
  have hv0 : ∀ i a, Out up a i → v i a = 0 := fun i a ho => by
    have hne : a ≠ i := by rintro rfl; exact hSi _ ho
    have := congrFun (hv i) a
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, S, ho, not_true_eq_false, false_and, if_false,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.single_eq_of_ne hne] at this
    exact this
  let c : Mat n R := Matrix.of fun a i => v i a
  have hc : c ∈ tri n R up := fun a i ho => hv0 i a ho
  let k : Mat n R := (Ot.of t).symm (u * Ot.of t c)
  have hk : ∀ i m, S i m → k m i = if m = i then 1 else 0 := fun i m hm => by
    have := congrFun (hv i) m
    rw [Pi.single_apply] at this
    rw [← this]
    simp only [k, Ot.symm_mul, orderMul_apply, Matrix.mulVec, dotProduct, LinearEquiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : S i a
    · simp [M, c, hm, ha]
    · simp [c, hv0 i a (not_not.1 ha)]
  have hkU : IsUni (!up) k := by
    refine ⟨fun m i ho => ?_, fun i => by rw [hk i i (hSi i), if_pos rfl]⟩
    have ho' := out_not_iff.1 ho
    rw [hk i m (by cases up <;> simp_all [S, Out] <;> omega),
      if_neg (by rintro rfl; exact hSi _ ho')]
  have hcu : ∀ i, IsUnit (c i i) := fun i => by
    have : diagRes t htm i (u * Ot.of t c) = residue R (k i i) := rfl
    rw [map_mul, hkU.2, map_one] at this
    have hu' : diagRes t htm i u = 1 := hu1 i
    rw [hu', one_mul] at this
    have h3 : residue R (c i i) = 1 := this
    exact (isUnit_map_iff (residue R) _).1 (by rw [h3]; exact isUnit_one)
  obtain ⟨c', hc', hcc', hc'c⟩ := tri_inverse hc hcu
  obtain ⟨k', hk', hkk', hk'k⟩ := tri_inverse hkU.1 fun i => by rw [hkU.2]; exact isUnit_one
  have oc : Ot.of t c * Ot.of t c' = 1 := by rw [← Ot.of_algebraMul, triangularAlgebraMul_eq_mul_of_triangular t hc hc', hcc', Ot.of_one]
  have oc' : Ot.of t c' * Ot.of t c = 1 := by rw [← Ot.of_algebraMul, triangularAlgebraMul_eq_mul_of_triangular t hc' hc, hc'c, Ot.of_one]
  have ok : Ot.of t k * Ot.of t k' = 1 := by rw [← Ot.of_algebraMul, triangularAlgebraMul_eq_mul_of_triangular t hkU.1 hk', hkk', Ot.of_one]
  have ok' : Ot.of t k' * Ot.of t k = 1 := by rw [← Ot.of_algebraMul, triangularAlgebraMul_eq_mul_of_triangular t hk' hkU.1, hk'k, Ot.of_one]
  have huc : u * Ot.of t c = Ot.of t k := by simp [k]
  let w : Ot t := Ot.of t c * Ot.of t k'
  have huw : u * w = 1 := by simp only [w]; rw [← mul_assoc, huc, ok]
  have hwu : w * u = 1 := by
    calc w * u = Ot.of t c * Ot.of t k' * (u * (Ot.of t c * Ot.of t c')) := by rw [oc, mul_one]
      _ = Ot.of t c * (Ot.of t k' * Ot.of t k) * Ot.of t c' := by rw [← huc]; simp only [mul_assoc]
      _ = 1 := by rw [ok', mul_one, oc]
  refine ⟨k, hkU, fun g => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : Ot t, z = w * x g * u := ⟨_, rfl⟩
  have huz : u * z = x g * u := by rw [hz, ← mul_assoc, ← mul_assoc, huw, one_mul]
  have hez : ∀ m i, u * (e m * z * e i) = ε m * x g * ε i * e i := fun m i => by
    rw [← mul_assoc, ← mul_assoc, hue, ← hεu, mul_assoc (ε m) u z, huz, mul_assoc, mul_assoc (x g), hue]
    simp only [mul_assoc]
  have hent : ∀ m i, (Ot.of t).symm (e m * z * e i) m i = (Ot.of t).symm z m i := fun m i => by
    simp [e, mul_single_entry, single_mul_entry]
  let Z := (Ot.of t).symm z
  have hZ : Z ∈ tri n R up := fun m i ho => by
    have : e m * z * e i = 0 := by
      calc e m * z * e i = w * (u * (e m * z * e i)) := by rw [← mul_assoc w u, hwu, one_mul]
        _ = 0 := by rw [hez, hout m i g ho, zero_mul, mul_zero]
    rw [show Z m i = _ from (hent m i).symm, this]; simp
  have hZd : ∀ i, Z i i = δ i g := fun i => by
    have : e i * z * e i = δ i g • e i := by
      calc e i * z * e i = w * (u * (e i * z * e i)) := by rw [← mul_assoc w u, hwu, one_mul]
        _ = _ := by rw [hez, hdiag, smul_mul_assoc, ← hue, mul_smul_comm, ← mul_assoc w u, hwu, one_mul]
    rw [show Z i i = _ from (hent i i).symm, this]; simp [e]
  refine ⟨c' * Z * c, mul_mem_tri (mul_mem_tri hc' hZ) hc, fun i => ?_, ?_⟩
  · rw [mul_diag_of_tri (mul_mem_tri hc' hZ) hc, mul_diag_of_tri hc' hZ, mul_right_comm,
      ← mul_diag_of_tri hc' hc, hc'c, Matrix.one_apply_eq, one_mul, hZd]
  · rw [← triangularAlgebraMul_eq_mul_of_triangular t (mul_mem_tri hc' hZ) hc, ← triangularAlgebraMul_eq_mul_of_triangular t hc' hZ, Ot.of_algebraMul, Ot.of_algebraMul, ← huc,
      show Ot.of t Z = z from (Ot.of t).apply_symm_apply z]
    calc x g * (u * Ot.of t c) = u * z * Ot.of t c := by rw [huz, mul_assoc]
      _ = u * (Ot.of t c * Ot.of t c') * z * Ot.of t c := by rw [oc, mul_one]
      _ = _ := by simp only [mul_assoc]

end ArtinAllFieldsProofs.MatrixOrderBasic
