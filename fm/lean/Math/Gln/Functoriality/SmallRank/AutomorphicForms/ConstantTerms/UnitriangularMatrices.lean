import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.UnitriangularGenerators

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix

variable {A : Type} [CommRing A] {n : ℕ}

lemma Rows.zero {k : ℕ} {M : Matrix (Fin n) (Fin n) A} (h : Rows k M) {i j : Fin n}
    (hi : k ≤ (i : ℕ)) (hj : (j : ℕ) < i) : M i j = 0 := by
  rw [h i j hi (Fin.le_def.mpr hj.le), if_neg (fun e => by rw [e] at hj; omega)]

lemma unitriangular_le_rowGrp (k : ℕ) : NN n A ≤ rowGrp n k A := fun _ h i j _ hj => h i j (Nat.zero_le _) hj

lemma map_rowGrp {A' : Type} [CommRing A'] (f : A →+* A') {k : ℕ} {a : GL (Fin n) A}
    (h : a ∈ rowGrp n k A) : GeneralLinearGroup.map f a ∈ rowGrp n k A' := fun i j hi hj => by
  rw [GeneralLinearGroup.map_apply, h i j hi hj]; split_ifs <;> simp

lemma det_eq_one_of_mem_unitriangular {a : GL (Fin n) A} (h : a ∈ NN n A) : GeneralLinearGroup.det a = 1 := by
  ext
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_of_upperTriangular
    (fun i j hij => Rows.zero h (Nat.zero_le _) hij)]
  exact Finset.prod_eq_one fun i _ => by rw [h i i (Nat.zero_le _) le_rfl, if_pos rfl]

lemma unipotentGenericCharacter_mul (ψ : AddChar A ℂ) {u v : GL (Fin (n + 1)) A} (hu : u ∈ NN (n + 1) A)
    (hv : v ∈ NN (n + 1) A) : unipotentGenericCharacter ψ (u * v) = unipotentGenericCharacter ψ u * unipotentGenericCharacter ψ v := by
  unfold unipotentGenericCharacter
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add_of_mem i.succ i.castSucc (by simp)
    (by simp) (Fin.castSucc_lt_succ).ne', hu _ _ (Nat.zero_le _) le_rfl,
    hv _ _ (Nat.zero_le _) le_rfl]
  · simp
  · intro c _ ⟨h1, h2⟩
    have h1' : (c : ℕ) ≠ i + 1 := fun e => h1 (Fin.ext e)
    have h2' : (c : ℕ) ≠ i := fun e => h2 (Fin.ext e)
    by_cases hc : (c : ℕ) < i
    · rw [Rows.zero hu (Nat.zero_le _) hc, zero_mul]
    · rw [Rows.zero hv (Nat.zero_le _) (by simp; omega), mul_zero]

lemma unipotentGenericCharacter_one (ψ : AddChar A ℂ) : unipotentGenericCharacter ψ (1 : GL (Fin (n + 1)) A) = 1 := by
  unfold unipotentGenericCharacter
  rw [Finset.sum_eq_zero fun i _ => by
    rw [Units.val_one, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne], AddChar.map_zero_eq_one]

lemma unipotentGenericCharacter_ne_zero (ψ : AddChar A ℂ) {u : GL (Fin (n + 1)) A} (hu : u ∈ NN (n + 1) A) : unipotentGenericCharacter ψ u ≠ 0 := by
  intro h
  have := unipotentGenericCharacter_mul ψ hu (inv_mem hu)
  rw [mul_inv_cancel, unipotentGenericCharacter_one, h, zero_mul] at this
  exact one_ne_zero this

lemma unipotentGenericCharacter_conj (ψ : AddChar A ℂ) {u v : GL (Fin (n + 1)) A} (hu : u ∈ NN (n + 1) A)
    (hv : v ∈ NN (n + 1) A) : unipotentGenericCharacter ψ (u * v * u⁻¹) = unipotentGenericCharacter ψ v := by
  have := unipotentGenericCharacter_mul ψ (mul_mem (mul_mem hu hv) (inv_mem hu)) hu
  rw [inv_mul_cancel_right, unipotentGenericCharacter_mul ψ hu hv, mul_comm] at this
  exact (mul_right_cancel₀ (unipotentGenericCharacter_ne_zero ψ hu) this).symm

def Col (k : ℕ) (u : GL (Fin n) A) : Prop :=
  ∀ i j : Fin n, ((j : ℕ) ≤ i ∨ (j : ℕ) < k) → u i j = if j = i then 1 else 0

lemma Col.mem {k : ℕ} {u : GL (Fin n) A} (h : Col k u) : u ∈ NN n A :=
  fun i j _ hj => h i j (.inl hj)

lemma Col.conj {k : ℕ} {u a : GL (Fin n) A} (h : Col k u) (ha : a ∈ rowGrp n k A) :
    Col k (a * u * a⁻¹) := by
  intro p q hpq
  have e : (a * u * a⁻¹).1 = 1 + a.1 * (u.1 - 1) * (a⁻¹).1 := by
    rw [mul_sub, sub_mul, mul_one, a.mul_inv]; simp
  have hx : ∀ i j : Fin n, ((j : ℕ) ≤ i ∨ (j : ℕ) < k) → (u.1 - 1) i j = 0 := fun i j hij => by
    rw [Matrix.sub_apply, h i j hij, Matrix.one_apply]; simp [eq_comm]
  have : (a.1 * (u.1 - 1) * (a⁻¹).1) p q = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : (j : ℕ) ≤ i ∨ (j : ℕ) < k
    · rw [hx i j h1]; simp
    by_cases h2 : (q : ℕ) < j
    · rw [Rows.zero (inv_mem ha) (by omega) h2, mul_zero]
    · rw [Rows.zero ha (i := p) (j := i) (by omega) (by omega)]; simp
  rw [e, Matrix.add_apply, this, Matrix.one_apply]; simp [eq_comm]

def elem {p q : Fin n} (h : p < q) (y : A) : GL (Fin n) A :=
  ⟨1 + Matrix.single p q y, 1 - Matrix.single p q y, by
    rw [add_mul, mul_sub, mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ h.ne']; simp, by
    rw [sub_mul, mul_add, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ h.ne']; simp⟩

lemma detect {F : Type} [Field F] [Algebra F A] (ψ : AddChar A ℂ) (hψ : ψ ≠ 1) {k : ℕ}
    (hk : k < n) {a : GL (Fin (n + 1)) F} (ha : a ∈ rowGrp (n + 1) (k + 1) F)
    (H : ∀ u, Col (k + 1) u → unipotentGenericCharacter ψ (glAlgebraMap A a * u * (glAlgebraMap A a)⁻¹) = unipotentGenericCharacter ψ u) :
    a ∈ rowGrp (n + 1) k F := by
  have hx : ∀ x : F, (∀ y : A, ψ (algebraMap F A x * y) = 1) → x = 0 := by
    intro x h; by_contra hx; apply hψ; ext y
    have := h (algebraMap F A x⁻¹ * y)
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul] at this
  intro i p hi hp
  by_cases hik : k + 1 ≤ (i : ℕ)
  · exact ha i p hik hp
  have hi' : (i : ℕ) = k := by omega
  have hp' : (p : ℕ) ≤ k := hi' ▸ hp
  set q : Fin (n + 1) := ⟨k + 1, by omega⟩ with hq
  have hpq : p < q := by rw [Fin.lt_def]; simp [hq]; omega
  have ha' : glAlgebraMap A a ∈ rowGrp (n + 1) (k + 1) A := map_rowGrp _ ha
  have key : ∀ y : A, ψ (algebraMap F A (a i p) * y) = ψ (if (p : ℕ) + 1 = q then y else 0) := by
    intro y
    have hc : Col (k + 1) (elem hpq y) := fun i j hij => by
      show (1 + Matrix.single p q y : Matrix _ _ A) i j = _
      rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.one_apply]
      · simp [eq_comm]
      · rintro ⟨rfl, rfl⟩; simp [hq] at hij; omega
    have := H _ hc
    unfold unipotentGenericCharacter at this
    rw [show (elem hpq y).1 = 1 + Matrix.single p q y from rfl, CellEstimates.HeckeCongruences.super_elem] at this
    rw [← this]
    congr 1
    have e : ∀ r s, (glAlgebraMap A a * elem hpq y * (glAlgebraMap A a)⁻¹).1 r s =
        (1 : Matrix _ _ A) r s + (glAlgebraMap A a).1 r p * y * ((glAlgebraMap A a)⁻¹).1 q s := by
      intro r s
      rw [Units.val_mul, Units.val_mul, show (elem hpq y).1 = 1 + Matrix.single p q y from rfl,
        mul_add, add_mul, mul_one, Units.mul_inv, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single q, Matrix.mul_single_apply_same]
      · intro j _ hj; rw [Matrix.mul_single_apply_of_ne (hbj := hj), zero_mul]
      · simp
    simp only [e]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n), Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne,
      show (⟨k, hk⟩ : Fin n).succ = q from rfl, (inv_mem ha') q q le_rfl le_rfl,
      show (⟨k, hk⟩ : Fin n).castSucc = i from Fin.ext hi'.symm]
    · simp [glAlgebraMap]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ k := fun e => hj (Fin.ext e)
      rw [Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne]
      by_cases h2 : (j : ℕ) < k
      · rw [Rows.zero (inv_mem ha') le_rfl (by simp [hq]; omega)]; simp
      · rw [Rows.zero ha' (by simp; omega) (by simp; omega)]; simp
    · simp
  split_ifs with h
  · have h' : (p : ℕ) + 1 = q := by rw [h, hi']
    refine sub_eq_zero.mp (hx _ fun y => ?_)
    rw [map_sub, sub_mul, map_one, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, key,
      if_pos h', ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  · have h' : ¬ (p : ℕ) + 1 = q := fun e => h (Fin.ext (by simp [hq] at e; omega))
    exact hx _ fun y => by rw [key, if_neg h', AddChar.map_zero_eq_one]

end CellEstimates.MirabolicSeriesAndConstantTerms
