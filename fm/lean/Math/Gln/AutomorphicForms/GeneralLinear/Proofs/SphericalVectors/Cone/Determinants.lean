import Mathlib

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalVectorCone

section gen
variable {K : Type} [Field K] (O : Subring K) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_mem (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine O.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact O.zsmul_mem (O.prod_mem fun i _ => h _ _) _

theorem adj_mem (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ O) (i j : ι) : M.adjugate i j ∈ O := by
  rw [Matrix.adjugate_apply]
  refine det_mem O _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  · exact h _ _

theorem mul_mem (M N : Matrix ι ι K) (h : ∀ i j, M i j ∈ O) (h' : ∀ i j, N i j ∈ O) (i j : ι) : (M * N) i j ∈ O := by
  rw [Matrix.mul_apply]
  exact O.sum_mem fun l _ => O.mul_mem (h _ _) (h' _ _)
end gen

variable {K : Type} [NormedField K] {n : ℕ} (y y' κ : Matrix (Fin n) (Fin n) K) (t : Fin n → K)

abbrev I (n m : ℕ) : Type := {i : Fin n // m ≤ i.val}

def mA (m : ℕ) : Matrix (I n m) (I n m) K := of fun i j => y (Fin.rev i.1) (Fin.rev j.1)
def mB (m : ℕ) : Matrix (I n m) (I n m) K := of fun i l => y' i.1 l.1 * t l.1
def mC (m : ℕ) : Matrix (I n m) (I n m) K := of fun l j => κ l.1 (Fin.rev j.1)

variable {y y' κ t}
variable (hy : ∀ a b : Fin n, b ≤ a → y a b = if a = b then 1 else 0) (hy' : ∀ a b : Fin n, b ≤ a → y' a b = if a = b then 1 else 0)
  (hz : ∀ i b, y (Fin.rev i) b = ∑ l, y' i l * t l * κ l b)

include hy' hz in
theorem row (m : ℕ) (i : I n m) (b : Fin n) : y (Fin.rev i.1) b = ∑ l : I n m, mB y' t m i l * κ l.1 b := by
  rw [hz]
  have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin n => m ≤ l.val), y' i.1 l * t l * κ l b = ∑ l : I n m, y' i.1 l.1 * t l.1 * κ l.1 b :=
    Finset.sum_subtype _ (by simp) _
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin n => m ≤ l.val), y' i.1 l * t l * κ l b = ∑ l, y' i.1 l * t l * κ l b := by
    apply Finset.sum_filter_of_ne
    intro l _ hne
    by_contra hl
    apply hne
    have hlt : l < i.1 := Fin.lt_def.2 (lt_of_lt_of_le (not_le.1 hl) i.2)
    rw [hy' _ _ hlt.le, if_neg hlt.ne']; simp
  rw [← h2, h1]; rfl

include hy' hz in
theorem mA_eq_mB_mul_mC (m : ℕ) : mA y m = mB y' t m * mC κ m := by
  ext i j
  rw [Matrix.mul_apply]
  exact row hy' hz m i _

include hy in
theorem det_mA_eq_one (m : ℕ) : (mA y m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [mA, hy _ _ le_rfl]
  · intro i j hij
    have hij' : i.1 < j.1 := hij
    have h : Fin.rev j.1 < Fin.rev i.1 := Fin.rev_lt_rev.2 hij'
    simp only [mA, of_apply]
    rw [hy _ _ h.le, if_neg h.ne']

include hy' in
theorem det_mB_eq_prod (m : ℕ) : (mB y' t m).det = ∏ i : I n m, t i.1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [mB, hy' _ _ le_rfl]
  · intro i j hij
    have hij' : j.1 < i.1 := hij
    simp only [mB, of_apply]
    rw [hy' _ _ hij'.le, if_neg hij'.ne']; simp

include hy hy' hz in
theorem one_eq (m : ℕ) : 1 = (∏ i : I n m, t i.1) * (mC κ m).det := by
  rw [← det_mB_eq_prod hy', ← Matrix.det_mul, ← mA_eq_mB_mul_mC hy' hz, det_mA_eq_one hy]

end GeneralLinearForms.Proofs₂.SphericalVectorCone
