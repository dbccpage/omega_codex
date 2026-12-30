import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplementaryBlockProjection
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det

variable {n : ℕ} {R : Type} [CommRing R] (P : Fin (n + 1) → Prop) [DecidablePred P] (e : ℕ)

def adLin {k : Type} [Field k] (x : MatrixVectorAlgebra n k) : (MatrixVectorAlgebra n k × k) →ₗ[k] (MatrixVectorAlgebra n k × k) where
  toFun q := (x * q.1 * Ring.inverse x, q.2)
  map_add' q q' := by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, Prod.mk_add_mk]
  map_smul' r q := by
    simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, RingHom.id_apply, Prod.smul_mk]

theorem adLin_apply {k : Type} [Field k] (x : MatrixVectorAlgebra n k) (q : MatrixVectorAlgebra n k × k) : adLin x q = (x * q.1 * Ring.inverse x, q.2) := rfl

theorem adLin_mul {k : Type} [Field k] (x y : MatrixVectorAlgebra n k) (hx : IsUnit x) (hy : IsUnit y) :
    adLin (x * y) = adLin x ∘ₗ adLin y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  refine LinearMap.ext fun q => ?_
  simp only [adLin_apply, LinearMap.comp_apply]
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

theorem adLin_one {k : Type} [Field k] : adLin (1 : MatrixVectorAlgebra n k) = LinearMap.id := by
  refine LinearMap.ext fun q => ?_
  simp [adLin_apply, Ring.inverse_one]

def blk (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra n R :=
  MatrixVectorAlgebra.mk (Matrix.of fun i l => if (P i ↔ P l) then a.y i l else 0) fun j => if j.1 = e then 0 else a.u j

def idO : MatrixVectorAlgebra n R := MatrixVectorAlgebra.mk (Matrix.of fun i l => if i = l ∧ ¬ P i then 1 else 0) 0

def hSub : Submodule R (MatrixVectorAlgebra n R × R) where
  carrier := {q | (∀ i l, P i → P l → q.1.y i l = 0) ∧ (∀ i l, ¬ P i → ¬ P l → q.1.y i l = if i = l then q.2 else 0) ∧
    ∀ j : Fin n, j.1 ≠ e → q.1.u j = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun i l _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i l hi hl => by simp [ha.1 i l hi hl, hb.1 i l hi hl],
    fun i l hi hl => by
      simp only [Prod.fst_add, MatrixVectorAlgebra.add_y, Matrix.add_apply, ha.2.1 i l hi hl, hb.2.1 i l hi hl, Prod.snd_add]
      split_ifs <;> simp,
    fun j hj => by simp [ha.2.2 j hj, hb.2.2 j hj]⟩
  smul_mem' := fun r {a} ha => ⟨fun i l hi hl => by simp [ha.1 i l hi hl],
    fun i l hi hl => by
      simp only [Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, ha.2.1 i l hi hl, Prod.smul_snd]
      split_ifs <;> simp,
    fun j hj => by simp [ha.2.2 j hj]⟩

omit [DecidablePred P] in
theorem mem_hSub {q : MatrixVectorAlgebra n R × R} : q ∈ hSub P e ↔ (∀ i l, P i → P l → q.1.y i l = 0) ∧
    (∀ i l, ¬ P i → ¬ P l → q.1.y i l = if i = l then q.2 else 0) ∧ ∀ j : Fin n, j.1 ≠ e → q.1.u j = 0 := Iff.rfl

theorem mem_hSub_iff (q : MatrixVectorAlgebra n R × R) : q ∈ hSub P e ↔ blk P e q.1 = q.2 • idO P := by
  rw [mem_hSub]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_
    · simp only [blk, idO, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hi : P i <;> by_cases hl : P l
      · simp [hi, hl, h1 i l hi hl]
      · have : i ≠ l := fun h => hl (h ▸ hi)
        simp [hi, hl, this]
      · have : i ≠ l := fun h => hi (h ▸ hl)
        simp [hi, hl, this]
      · rw [h2 i l hi hl]; by_cases h : i = l <;> simp [hi, hl, h]
    · simp only [blk, idO, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.smul_u, Pi.smul_apply, Pi.zero_apply, smul_zero]
      split_ifs with h
      · rfl
      · exact h3 j h
  · intro h
    refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
    · have := congrArg (fun a : MatrixVectorAlgebra n R => a.y i l) h
      simpa [blk, idO, hi, hl] using this
    · have := congrArg (fun a : MatrixVectorAlgebra n R => a.y i l) h
      by_cases hil : i = l <;> simpa [blk, idO, hi, hl, hil] using this
    · have := congrArg (fun a : MatrixVectorAlgebra n R => a.u j) h
      simpa [blk, idO, hj] using this

theorem sum_ite_e_eq_idO : (∑ i : Fin (n + 1), if P i then 0 else (MatrixVectorAlgebra.e i i : MatrixVectorAlgebra n R)) = idO P := by
  refine MatrixVectorAlgebra.ext (Matrix.ext fun a b => ?_) fun j => ?_
  · rw [MatrixVectorAlgebra.sum_y, Matrix.sum_apply]
    simp only [apply_ite MatrixVectorAlgebra.y, MatrixVectorAlgebra.zero_y, MatrixVectorAlgebra.e, MatrixVectorAlgebra.mk_y, idO, Matrix.of_apply, ite_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; by_cases ha : P a <;> simp [ha, Matrix.single_apply]
      · by_cases ha : P a <;> simp [ha, hab, Matrix.single_apply]
    · intro c _ hc
      by_cases h : P c <;> simp [h, Matrix.single_apply, hc]
    · simp
  · rw [MatrixVectorAlgebra.sum_u]
    simp [apply_ite MatrixVectorAlgebra.u, MatrixVectorAlgebra.e, idO]

variable {P e}
variable (hconv : ∀ i m l : Fin (n + 1), (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) → (P i ↔ P l) → (P i ↔ P m))
  (hedge : ∀ j : Fin n, j.1 = e ↔ ¬ (P j.castSucc ↔ P j.succ))

theorem blk_one : blk P e (1 : MatrixVectorAlgebra n R) = 1 := by
  refine MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_
  · simp only [blk, MatrixVectorAlgebra.mk_y, Matrix.of_apply, MatrixVectorAlgebra.one_y, Matrix.one_apply]
    by_cases h : i = l
    · subst h; simp
    · simp [h]
  · simp [blk]

include hconv hedge in
theorem blk_mul (a b : MatrixVectorAlgebra n R) : blk P e (a * b) = blk P e a * blk P e b := by
  refine MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_
  · simp only [blk, MatrixVectorAlgebra.mk_y, Matrix.of_apply, MatrixVectorAlgebra.mul_y, orderMul_apply]
    by_cases hil : (P i ↔ P l)
    · rw [if_pos hil]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [cst_zero]
      by_cases hb : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i)
      · have him := hconv i m l hb hil
        have hml : (P m ↔ P l) := him.symm.trans hil
        rw [if_pos him, if_pos hml]
      · simp only [if_neg hb, zero_mul]
    · rw [if_neg hil]
      refine (Finset.sum_eq_zero fun m _ => ?_).symm
      by_cases him : (P i ↔ P m)
      · have hml : ¬ (P m ↔ P l) := fun h => hil (him.trans h)
        rw [if_neg hml, mul_zero]
      · rw [if_neg him, mul_zero, zero_mul]
  · have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
    simp only [blk, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mk_u, Matrix.of_apply, MatrixVectorAlgebra.mul_u, MatrixVectorAlgebra.mul_y]
    by_cases hj : j.1 = e
    · have h' := (hedge j).1 hj
      have h'' : ¬ (P j.succ ↔ P j.castSucc) := fun h => h' h.symm
      simp [hj, h', h'']
    · have h' : (P j.castSucc ↔ P j.succ) := by by_contra h; exact hj ((hedge j).2 h)
      simp only [if_neg hj, if_pos h', if_pos h'.symm, if_true]

theorem idO_mul_block_comm (a : MatrixVectorAlgebra n R) : idO P * blk P e a = blk P e a * idO P := by
  have hne : ∀ j : Fin n, j.castSucc ≠ j.succ := fun j => (Fin.castSucc_lt_succ (i := j)).ne
  refine MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_
  · simp only [MatrixVectorAlgebra.mul_y, orderMul_apply]
    rw [Finset.sum_eq_single i (fun m _ hm => by simp [idO, Ne.symm hm]) (by simp),
      Finset.sum_eq_single l (fun m _ hm => by simp [idO, hm]) (by simp)]
    simp only [cst_left, cst_right, one_mul, blk, idO, MatrixVectorAlgebra.mk_y, Matrix.of_apply, true_and]
    by_cases hi : P i <;> by_cases hl : P l <;> simp [hi, hl]
  · simp only [MatrixVectorAlgebra.mul_u, idO, blk, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mk_u, Matrix.of_apply, Pi.zero_apply]
    simp only [hne j, (hne j).symm, false_and, if_false, zero_mul, mul_zero, zero_add, add_zero]
    ring

include hconv hedge in
theorem conj_mem {k : Type} [Field k] (x : MatrixVectorAlgebra n k) (hx : IsUnit x) {q : MatrixVectorAlgebra n k × k} (hq : q ∈ hSub P e) :
    adLin x q ∈ hSub P e := by
  rw [mem_hSub_iff] at hq ⊢
  rw [adLin_apply]
  dsimp only
  rw [blk_mul hconv hedge, blk_mul hconv hedge, hq, mul_smul_comm, smul_mul_assoc, ← idO_mul_block_comm, mul_assoc,
    ← blk_mul hconv hedge, Ring.mul_inverse_cancel x hx, blk_one, mul_one]

end ArtinAllFieldsProofs.ComplementaryBlockProjection
