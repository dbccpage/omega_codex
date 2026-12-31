import Mathlib
namespace ArtinSoluble.C.Rec.UnitDeterminants
open Matrix
variable {F : Type} [Field F] {n : ℕ} {r : Fin (n + 1) → F} {m : Fin n → Fin (n + 1) → F}

theorem exists_dot (hr : r ≠ 0) : ∃ u, r ⬝ᵥ u = 1 :=
  let ⟨i, hi⟩ := Function.ne_iff.1 hr; ⟨Pi.single i (r i)⁻¹, by simpa using mul_inv_cancel₀ hi⟩

theorem det_cons (m : Fin n → Fin (n + 1) → F) (u) :
    (of (vecCons u m)).det = (fun j => (-1) ^ j.1 * (of fun i l => m i (j.succAbove l)).det) ⬝ᵥ u :=
  (det_succ_row_zero _).trans (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)

theorem det_comm (b : Fin (n + 1) → F) (m : Fin n → Fin (n + 1) → F) (β : F) (a : Fin n → F) :
    (of (vecCons b fun i j => β * m i j - a i * b j)).det = β ^ n * (of (vecCons b m)).det := by
  refine (det_eq_of_forall_row_eq_smul_add_const (vecCons 0 (-a)) 0 rfl fun i j => ?_).trans
    ((det_mul_column (vecCons 1 fun _ => β) (of (vecCons b m))).trans (by simp [Fin.prod_univ_succ]))
  cases i using Fin.cases <;> simp [sub_eq_add_neg]

variable (hr : r ≠ 0) (hm : ∀ i, r ⬝ᵥ m i = 0)
include hr hm

theorem exists_wedge : ∃ c, ∀ u, (of (vecCons u m)).det = c * (r ⬝ᵥ u) := by
  obtain ⟨v, hv⟩ := exists_dot hr
  refine ⟨(of (vecCons v m)).det, fun u => ?_⟩
  have : (of (vecCons (u - (r ⬝ᵥ u) • v) m)).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨r, hr, funext fun i => by
    refine (dotProduct_comm (vecCons _ m i) r).trans ?_
    cases i using Fin.cases <;> simp [hv, hm]⟩
  rwa [det_cons, dotProduct_sub, dotProduct_smul, ← det_cons, ← det_cons, sub_eq_zero, smul_eq_mul, mul_comm] at this

variable {c : F} (hc : ∀ u, (of (vecCons u m)).det = c * (r ⬝ᵥ u))
include hc

theorem det_dot (f : Fin n → Fin (n + 1) → F) : (of fun i j => f j ⬝ᵥ m i).det = c * (of (vecCons r f)).det := by
  obtain ⟨v, hv⟩ := exists_dot hr
  rw [← mul_one c, ← hv, ← hc, ← det_transpose (of (vecCons r f)), ← det_mul,
    show of (vecCons v m) * (of (vecCons r f))ᵀ = of fun i j => vecCons r f j ⬝ᵥ vecCons v m i from
      funext₂ fun _ _ => dotProduct_comm _ _, det_succ_column_zero]
  simp [Fin.sum_univ_succ, hm, hv, submatrix]

theorem exists_sum (h0 : c ≠ 0) {w} (hw : r ⬝ᵥ w = 0) : ∃ a : Fin n → F, w = ∑ i, a i • m i := by
  obtain ⟨v, hv⟩ := exists_dot hr
  obtain ⟨a, ha⟩ := (vecMul_surjective_iff_isUnit (A := of (vecCons v m))).2 (by simpa [isUnit_iff_isUnit_det, hc, hv]) w
  obtain rfl : w = a 0 • v + ∑ i, a i.succ • m i := by
    rw [← ha]; ext j; simp [vecMul, dotProduct, Fin.sum_univ_succ]
  exact ⟨(a ·.succ), by simp [show a 0 = 0 by simpa [dotProduct_sum, hm, hv] using hw]⟩

end ArtinSoluble.C.Rec.UnitDeterminants
