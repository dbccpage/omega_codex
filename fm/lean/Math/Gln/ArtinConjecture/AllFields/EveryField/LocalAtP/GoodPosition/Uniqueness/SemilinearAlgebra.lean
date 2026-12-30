import Mathlib
open Matrix
namespace ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
variable {G R ν : Type} [Group G] [CommRing R] [MulSemiringAction G R] [Fintype ν] [DecidableEq ν]

def Low (h : ν → ℤ) (d : ℤ) (A : Matrix ν ν R) : Prop := ∀ i j, h i < h j + d → A i j = 0

namespace Low
variable {h : ν → ℤ} {d : ℤ} {A T : Matrix ν ν R} {i j : ν}
theorem iff : Low h 0 T ↔ T.BlockTriangular (-h ·) := by simp [Low, BlockTriangular]

theorem left (inj : h.Injective) (t : Low h 0 T) (a : Low h d A) (le : h i ≤ h j + d) : (T * A) i j = T i i * A i j :=
  Fintype.sum_eq_single i fun k n => (inj.ne n).lt_or_gt.elim (fun _ => mul_eq_zero_of_right _ (a _ _ (by omega)))
    fun _ => mul_eq_zero_of_left (t _ _ (by omega)) _

theorem right (inj : h.Injective) (t : Low h 0 T) (a : Low h d A) (le : h i ≤ h j + d) : (A * T) i j = A i j * T j j :=
  Fintype.sum_eq_single j fun k n => (inj.ne n).lt_or_gt.elim (fun _ => mul_eq_zero_of_right _ (t _ _ (by omega)))
    fun _ => mul_eq_zero_of_left (a _ _ (by omega)) _

theorem det (inj : h.Injective) (t : Low h 0 T) : T.det = ∏ i, T i i :=
  let _ : LinearOrder ν := .lift' (-h ·) (neg_injective.comp inj)
  det_of_upperTriangular fun _ _ l => iff.1 t l

theorem exists_inv (inj : h.Injective) (t : Low h 0 T) (o : ∀ i, T i i = 1) : ∃ Q, T * Q = 1 ∧ Low h 0 Q ∧ ∀ i, Q i i = 1 := by
  have := T.invertibleOfIsUnitDet (by simp [t.det inj, o])
  have q := iff.2 (blockTriangular_inv_of_blockTriangular (iff.1 t))
  exact ⟨T⁻¹, by simp, q, fun i => by simpa [o] using (t.left (i := i) (j := i) inj q (by simp)).symm⟩
end Low

theorem down (h : ν → ℤ) {P : ν → Prop} (s : ∀ j, (∀ a, h j < h a → P a) → P j) (j) : P j := by
  by_contra n
  obtain ⟨a, m, k⟩ := Set.exists_max_image {j | ¬ P j} h (Set.toFinite _) ⟨j, n⟩
  exact m (s a fun b l => by_contra fun n => l.not_ge (k b n))

theorem act_mul (w : G) (A B : Matrix ν ν R) : w • (A * B) = w • A * w • B := (MulSemiringAction.toRingHom G R w).mapMatrix.map_mul A B
theorem act_diagonal (w : G) (d : ν → R) : w • diagonal d = diagonal (w • d) := (diagonal_smul ..).symm
theorem act_one (w : G) : w • (1 : Matrix ν ν R) = 1 := (MulSemiringAction.toRingHom G R w).mapMatrix.map_one

def Cob (α β f : G → R) : Prop := ∃ z, ∀ w, f w = α w * w • z - β w * z

variable {α β N : G → R} {s : R} {δ η : G → ν → R} {Y P Q : Matrix ν ν R} {V c : G → Matrix ν ν R} {i₀ l : ν}

theorem Cob.mul {f} (h : Cob α β f) (hs : ∀ w, N w * w • s = s) : Cob (fun w => α w * N w) β fun w => s * f w :=
  h.imp' (s * ·) fun z e w => by rw [smul_mul']; linear_combination s * e w - α w * w • z * hs w

theorem column (hY : ∀ w, diagonal (η w) * w • Y = Y * diagonal (δ w)) (d : Y.det ∣ s) (hs : ∀ w, N w * w • s = s) (γ : G → R)
    {u : G → ν → R} (h : ∀ i, Cob (fun w => η w i * γ w) β fun w => (Y *ᵥ u w) i) (a) :
    Cob (fun w => δ w a * γ w * N w ^ 2) β fun w => s ^ 2 * u w a := by
  obtain ⟨X, e, e'⟩ : ∃ X, X * Y = diagonal (fun _ => s) ∧ Y * X = diagonal fun _ => s := by
    obtain ⟨t, rfl⟩ := d
    exact ⟨t • Y.adjugate, by simp [adjugate_mul, mul_adjugate, ← smul_one_eq_diagonal, smul_smul, mul_comm]⟩
  choose z hz using h
  refine ⟨s * (X *ᵥ z) a, fun w => ?_⟩
  have k : X * diagonal (η w) * w • (Y * X) = X * Y * (diagonal (δ w) * w • X) := by
    simpa only [act_mul, mul_assoc] using congr(X * $(hY w) * w • X)
  have : s ^ 2 * u w a = s * ∑ i, X a i * (Y *ᵥ u w) i := by
    change _ = s * (X *ᵥ _) a
    rw [mulVec_mulVec, e, mulVec_diagonal]; ring
  simp only [this, hz]
  simp only [mulVec, dotProduct, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congr($k a i)
  simp only [e, e', act_diagonal, mul_diagonal, diagonal_mul, Pi.smul_apply] at this
  linear_combination γ w * w • z i * (N w * this - (X a i * η w i + δ w a * N w * w • X a i) * hs w)

structure Diag (V : G → Matrix ν ν R) (δ : G → ν → R) (P Q : Matrix ν ν R) : Prop where
  inv : P * Q = 1
  col : ∀ w, V w * w • P = P * diagonal (δ w)

namespace Diag
variable (D : Diag V δ P Q)
include D

theorem inv' : Q * P = 1 := mul_eq_one_comm.1 D.inv
theorem row (w) : diagonal (δ w) * w • Q = Q * V w := by
  have : Q * V w * w • (P * Q) = Q * P * diagonal (δ w) * w • Q := by simpa only [act_mul, mul_assoc] using congr(Q * $(D.col w) * w • Q)
  simpa only [D.inv, D.inv', act_one, mul_one, one_mul] using this.symm

theorem cob_iff : (∃ Z, ∀ w, c w = V w * w • Z - Z * V w) ↔ ∀ a b, Cob (δ · a) (δ · b) fun w => (Q * c w * w • P) a b := by
  refine ⟨fun ⟨Z, e⟩ a b => ⟨(Q * Z * P) a b, fun w => ?_⟩, fun h => ?_⟩
  · have : Q * c w * w • P = diagonal (δ w) * w • (Q * Z * P) - Q * Z * P * diagonal (δ w) := by
      rw [mul_assoc _ P, ← D.col]; simp only [e, act_mul, ← mul_assoc, D.row, mul_sub, sub_mul]
    simp only [this, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply]; ring
  choose z e using h
  refine ⟨P * of z * Q, fun w => ?_⟩
  have : Q * c w * w • P = diagonal (δ w) * w • of z - of z * diagonal (δ w) := by
    ext a b; simp only [e, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]; ring
  trans P * Q * c w * w • (P * Q)
  · rw [D.inv, act_one, one_mul, mul_one]
  rw [mul_assoc _ Q (V w), ← D.row]
  simpa only [act_mul, ← mul_assoc, D.col, mul_sub, sub_mul] using congr(P * $this * w • Q)

theorem transformed_cocycle_entry_mul {v w} (h : c (v * w) = V v * v • c w + c v * v • V w) (a b) :
    (Q * c (v * w) * (v * w) • P) a b = δ v a * v • (Q * c w * w • P) a b + v • δ w b * (Q * c v * v • P) a b := by
  have : Q * c (v * w) * (v * w) • P = diagonal (δ v) * v • (Q * c w * w • P) + Q * c v * v • P * v • diagonal (δ w) := by
    rw [mul_assoc _ (v • P), ← act_mul, ← D.col]; simp only [h, act_mul, ← mul_assoc, D.row, mul_add, add_mul, ← smul_smul]
  simp only [this, Matrix.add_apply, act_diagonal, diagonal_mul, mul_diagonal, Matrix.smul_apply, Pi.smul_apply]; ring

theorem main {Z : Matrix ν ν R} (hy : ∀ i ≠ l, ∀ w j, η w i * w • Y i j = (Y * V w) i j)
    (hz : ∀ i ≠ l, ∀ w j, η w i * w • Z i j = (Z * V w + Y * c w) i j) {x} (x0 : ∀ i ≠ l, (Y *ᵥ x) i = 0) (x1 : IsUnit ((Q *ᵥ x) i₀))
    (Yl : Y l = Pi.single l 1) (d : Y.det ∣ s) (hs : ∀ w, N w * w • s = s) (u : ∀ w i, IsUnit (δ w i))
    (tr : ∀ w, ∃ A, A * V w = 1 ∧ (c w * A).trace = 0) (pos : ∀ b ≠ i₀, Cob (δ · i₀) (δ · b) fun w => (Q * c w * w • P) i₀ b) (a b) :
    Cob (fun w => δ w a * N w ^ 4) (δ · b) fun w => s ^ 4 * (Q * c w * w • P) a b := by
  obtain ⟨f, hf⟩ : ∃ f : G → Matrix ν ν R, ∀ w, Q * c w * w • P = f w := ⟨_, fun _ => rfl⟩
  simp only [hf] at pos ⊢
  have hY (w) : diagonal (Function.update (η w) l (δ w i₀)) * w • (Y.updateRow l (Q i₀) * P) = Y.updateRow l (Q i₀) * P * diagonal (δ w) := by
    rw [mul_assoc, ← D.col, act_mul, ← mul_assoc, ← mul_assoc]
    congr 1; ext i j
    have := congr($(D.row w) i₀ j)
    rw [diagonal_mul] at this ⊢
    by_cases n : i = l
    · simpa [n, Matrix.mul_apply] using this
    · simpa [n, Matrix.mul_apply] using hy i n w j
  have dY : (Y.updateRow l (Q i₀) * P).det ∣ s := by
    rw [det_mul, (isUnit_det_of_right_inverse D.inv).mul_right_dvd]
    have : Y.updateRow l (Q i₀) *ᵥ x = Pi.single l ((Q *ᵥ x) i₀) := funext fun i => by
      by_cases n : i = l
      · simp [n, mulVec]
      · simpa [n, mulVec] using x0 i n
    have := congr(((Y.updateRow l (Q i₀)).adjugate *ᵥ $this) l)
    refine (x1.dvd_mul_right.1 ⟨x l, .symm ?_⟩).trans d
    simpa [adjugate_mul, smul_mulVec, adjugate_apply, ← Yl] using this
  have sn (n : ℕ) (w) : N w ^ n * w • s ^ n = s ^ n := by rw [smul_pow', ← mul_pow, hs]
  have col (n : ℕ) (b) (k : Cob (fun w => δ w i₀ * N w ^ n) (δ · b) fun w => s ^ n * f w i₀ b) :=
    column (β := (δ · b)) (u := fun w => s ^ n • (f w).col b) hY dY hs (N · ^ n) fun i => by
      have (A : Matrix ν ν R) (w) : ((A * P) *ᵥ (f w).col b) i = (A i ᵥ* c w ᵥ* (w • P)) b := by
        change (A * P * f w) i b = (A * c w * w • P) i b
        rw [← hf, ← mul_assoc, ← mul_assoc, mul_assoc A, D.inv, mul_one]
      simp only [mulVec_smul, Pi.smul_apply, this, smul_eq_mul]
      by_cases e : i = l
      · simp only [e, updateRow_self, Function.update_self, ← hf] at k ⊢; exact k
      simp only [updateRow_ne e, Function.update_of_ne e]
      refine .mul ⟨(Z * P) i b, fun w => ?_⟩ (sn n)
      have : η w i * w • (Z * P) i b = ((Z * V w + Y * c w) * w • P) i b := by
        simp only [Matrix.mul_apply, ← hz i e, Finset.smul_sum, Finset.mul_sum, smul_mul', mul_assoc, Matrix.smul_apply]
      rw [this, add_mul, mul_assoc, D.col, ← mul_assoc, Matrix.add_apply, mul_diagonal, mul_comm, add_sub_cancel_left]; rfl
  simp only [Pi.smul_apply, col_apply, smul_eq_mul] at col
  refine (col 2 b ?_ a).imp fun z e w => by linear_combination e w
  obtain n | rfl := ne_or_eq b i₀
  · exact (pos b n).mul (sn 2)
  choose! z e using fun j n => col 0 j ((pos j n).mul (sn 0)) j
  refine ⟨-∑ j ∈ {b}ᶜ, z j, fun w => ?_⟩
  choose t ht using fun i => (u w i).exists_right_inv
  obtain ⟨A, hA, T⟩ := tr w
  have : (f w * diagonal t).trace = 0 := by
    rw [← hf, ← one_mul (w • P), ← hA, mul_assoc A, D.col]
    simpa only [mul_assoc, diagonal_mul_diagonal, ht, diagonal_one, mul_one, trace_mul_comm Q, D.inv] using T
  simp only [trace, diag_apply, mul_diagonal] at this
  rw [Fintype.sum_eq_add_sum_compl b] at this
  have k : ∑ j ∈ {b}ᶜ, s ^ 2 * (f w j j * t j) = ∑ j ∈ {b}ᶜ, (N w ^ 2 * w • z j - z j) := Finset.sum_congr rfl fun j m => by
    linear_combination t j * e j (by simpa using m) w + (N w ^ 2 * w • z j - z j) * ht j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at k
  rw [smul_neg, Finset.smul_sum]
  linear_combination δ w b * (s ^ 2 * this - k) - s ^ 2 * f w b b * ht b

end Diag
end ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
