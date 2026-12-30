import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.FormalDegreeBounds
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.a5_e1dlo

variable {O : Type} [CommRing O] {n : ℕ}

def IntegralCongruenceSubgroup (π : O) (m : ℕ) : Subgroup (GL (Fin n) O) where
  carrier := {g | ∃ X : Matrix (Fin n) (Fin n) O, g.val = 1 + π ^ m • X}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨X, hX⟩ ⟨Y, hY⟩
    refine ⟨X + Y + π ^ m • (X * Y), ?_⟩
    rw [Units.val_mul, hX, hY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
    abel
  inv_mem' := by
    rintro a ⟨X, hX⟩
    refine ⟨-(X * (a⁻¹).val), ?_⟩
    have h : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hX, add_mul, one_mul] at h
    rw [smul_neg, ← smul_mul_assoc, ← h]
    abel

theorem mem_Kl {π : O} {m : ℕ} {g : GL (Fin n) O} : g ∈ IntegralCongruenceSubgroup π m ↔ ∃ X, g.val = 1 + π ^ m • X := Iff.rfl

theorem Kl_mono {π : O} {m m' : ℕ} (h : m ≤ m') : IntegralCongruenceSubgroup (n := n) π m' ≤ IntegralCongruenceSubgroup π m := by
  rintro g ⟨X, hX⟩
  refine ⟨π ^ (m' - m) • X, ?_⟩
  rw [hX, smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem conj_val (π : O) (m : ℕ) (k g : GL (Fin n) O) (X : Matrix (Fin n) (Fin n) O)
    (hg : g.val = 1 + π ^ m • X) : (k⁻¹ * g * k).val = 1 + π ^ m • ((k⁻¹).val * X * k.val) := by
  have h1 : (k⁻¹).val * k.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Units.val_mul, Units.val_mul, hg, mul_add, mul_one, add_mul, h1, mul_smul_comm, smul_mul_assoc]

theorem conj_mem {π : O} {m : ℕ} (k : GL (Fin n) O) {g : GL (Fin n) O} (hg : g ∈ IntegralCongruenceSubgroup π m) :
    k⁻¹ * g * k ∈ IntegralCongruenceSubgroup π m := by
  obtain ⟨X, hX⟩ := hg
  exact ⟨_, conj_val π m k g X hX⟩

theorem comm_val (π : O) (i m : ℕ) (g y : GL (Fin n) O) (U Y : Matrix (Fin n) (Fin n) O)
    (hg : g.val = 1 + π ^ i • U) (hy : y.val = 1 + π ^ m • Y) :
    (y⁻¹ * g⁻¹ * y * g).val = 1 + π ^ (m + i) • ((y⁻¹ * g⁻¹).val * (Y * U - U * Y)) := by
  have h1 : (y⁻¹ * g⁻¹).val * (g * y).val = 1 := by
    rw [← Units.val_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, Units.val_one]
  have h2 : (y * g).val = (g * y).val + π ^ (m + i) • (Y * U - U * Y) := by
    rw [Units.val_mul, Units.val_mul, hg, hy, pow_add]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul,
      mul_comm (π ^ i) (π ^ m)]
    abel
  rw [mul_assoc (y⁻¹ * g⁻¹), Units.val_mul, h2, mul_add, h1, mul_smul_comm]

section res
variable {k : Type} [Field k] (r : O →+* k)

theorem res_one {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin n) O) :
    (1 + π ^ m • X).map r = 1 := by
  ext i j
  simp [Matrix.one_apply, hr, zero_pow (Nat.one_le_iff_ne_zero.1 hm)]

theorem res_smul {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin n) O) :
    (π ^ m • X).map r = 0 := by
  ext i j
  simp [hr, zero_pow (Nat.one_le_iff_ne_zero.1 hm)]

theorem res_mem {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m) {g : GL (Fin n) O} (hg : g ∈ IntegralCongruenceSubgroup π m) :
    g.val.map r = 1 := by
  obtain ⟨X, hX⟩ := hg
  rw [hX, res_one r hr hm]

theorem res_inv_mem {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m) {g : GL (Fin n) O} (hg : g ∈ IntegralCongruenceSubgroup π m) :
    (g⁻¹).val.map r = 1 := res_mem r hr hm (inv_mem hg)

theorem res_sandwich {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m) {g : GL (Fin n) O} (hg : g ∈ IntegralCongruenceSubgroup π m)
    (A : Matrix (Fin n) (Fin n) O) : ((g⁻¹).val * A * g.val).map r = A.map r := by
  rw [Matrix.map_mul, Matrix.map_mul, res_inv_mem r hr hm hg, res_mem r hr hm hg, one_mul, mul_one]

theorem res_left {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m) {g : GL (Fin n) O} (hg : g ∈ IntegralCongruenceSubgroup π m)
    (A : Matrix (Fin n) (Fin n) O) : (g.val * A).map r = A.map r := by
  rw [Matrix.map_mul, res_mem r hr hm hg, one_mul]

theorem exists_mk (hloc : ∀ a : O, r a ≠ 0 → IsUnit a) {π : O} (hr : r π = 0) {m : ℕ} (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) O) : ∃ g : GL (Fin n) O, g.val = 1 + π ^ m • X := by
  have hd : IsUnit (1 + π ^ m • X).det := by
    apply hloc
    rw [RingHom.map_det, RingHom.mapMatrix_apply, res_one r hr hm, det_one]
    exact one_ne_zero
  exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 hd).unit, rfl⟩

end res
end ArtinGaloisProofs.a5_e1dlo
