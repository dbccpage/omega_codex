import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Hadamard
noncomputable section
namespace ArtinAllFields.EF.An.Circ
open IsUltrametricDist Matrix
variable {L : Type} [NormedField L] {N : ℕ} {A B : Matrix (Fin N) (Fin N) L} {r r' : ℝ}

def Bd (r : ℝ) (A : Matrix (Fin N) (Fin N) L) : Prop := ∀ i j, ‖A i j‖ ≤ r

def Low (A : Matrix (Fin N) (Fin N) L) : Prop := ∀ i j, i ≤ j → A i j = if i = j then 1 else 0

theorem Low.det (h : Low A) : A.det = 1 := by
  rw [det_of_lowerTriangular A fun i j (l : i < j) => (h i j l.le).trans (if_neg l.ne)]
  exact Finset.prod_eq_one fun i _ => (h i i le_rfl).trans (if_pos rfl)

theorem diag_mul (h : A.BlockTriangular id) (k : B.BlockTriangular id) (i) : (A * B) i i = A i i * B i i := by
  rw [mul_apply]
  exact Fintype.sum_eq_single i fun j n => n.lt_or_gt.elim (fun l => by rw [h l, zero_mul]) fun l => by rw [k l, mul_zero]

theorem Bd.mono (h : Bd r A) (l : r ≤ r') : Bd r' A := fun i j => (h i j).trans l
theorem Bd.one : Bd 1 (1 : Matrix (Fin N) (Fin N) L) := fun i j => by rw [one_apply]; split_ifs <;> simp

variable [IsUltrametricDist L]

theorem norm_near {a b : L} (h : ‖a - b‖ < 1) (k : ‖b‖ = 1) : ‖a‖ = 1 := by
  rw [← sub_add_cancel a b, norm_add_eq_max_of_norm_ne_norm (k ▸ h.ne), k, max_eq_right h.le]

namespace Bd
theorem add (h : Bd r A) (k : Bd r B) : Bd r (A + B) := fun i j => add_le (h i j) (k i j)
theorem sub (h : Bd r A) (k : Bd r B) : Bd r (A - B) := fun i j => sub_le (h i j) (k i j)
theorem mul (h : Bd r A) (k : Bd r' B) : Bd (r * r') (A * B) := fun i j =>
  norm_sum_le_of_forall_le_of_nonempty ⟨i, Finset.mem_univ i⟩ fun _ _ => norm_mul_le_of_le (h _ _) (k _ _)
theorem of_sub (h : Bd r (A - 1)) (l : r ≤ 1) : Bd 1 A := by simpa using (h.mono l).add one

theorem inv (h : Bd r A) (r1 : 1 ≤ r) (d : ‖A.det‖ = 1) : Bd (r ^ N) A⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine mul_le (by simp [d]) ((ArtinSoluble.C.Hadamard.norm_det_le _ (fun _ => r) fun a b => ?_).trans (by simp))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa, by simpa using zero_le_one.trans r1, h _ _]

theorem conj (h : Bd r A) (r1 : 1 ≤ r) (d : ‖A.det‖ = 1) (k : Bd r' (B - 1)) : Bd (r ^ (N + 1) * r') (A * B * A⁻¹ - 1) := by
  have := (h.mul k).mul (h.inv r1 d)
  rw [mul_sub, sub_mul, mul_one, mul_nonsing_inv _ (Ne.isUnit fun h => by simp [h] at d)] at this
  exact this.mono (le_of_eq (by ring))

theorem conj₁ (h : Bd 1 A) (d : ‖A.det‖ = 1) (k : Bd r (B - 1)) : Bd r (A * B * A⁻¹ - 1) := by simpa using h.conj le_rfl d k
end Bd

structure IsLUDecomposition (r : ℝ) (A l b : Matrix (Fin N) (Fin N) L) : Prop where
  eq : A = l * b
  low : Low l
  bd : Bd r (l - 1)
  up : b.BlockTriangular id
  det : IsUnit b.det

theorem exists_isLU (r0 : 0 ≤ r) (r1 : r < 1) (h : Bd 1 A) (k : ∀ i j, j ≤ i → ‖(A - 1) i j‖ ≤ r) : ∃ l b, IsLUDecomposition r A l b := by
  have dg {b : Matrix (Fin N) (Fin N) L} (k : ∀ i j, j ≤ i → ‖(b - 1) i j‖ ≤ r) (i) : ‖b i i‖ = 1 := norm_near ((k i i le_rfl).trans_lt r1) (by simp)
  have key (n) (hn : n ≤ N) : ∃ l b, A = l * b ∧ Low l ∧ Bd r (l - 1) ∧ Bd 1 b ∧ (∀ i j, j ≤ i → ‖(b - 1) i j‖ ≤ r) ∧ ∀ i j : Fin N, j < i → j.1 < n → b i j = 0 := by
    induction n with
    | zero => exact ⟨1, A, by simp, fun _ _ _ => one_apply, by simp [Bd, r0], h, k, by simp⟩
    | succ n ih =>
      obtain ⟨l, b, e, lo, l1, b1, b2, z⟩ := ih (by omega)
      obtain ⟨c, rfl⟩ : ∃ c : Fin N, c.1 = n := ⟨⟨n, hn⟩, rfl⟩
      let E : Matrix (Fin N) (Fin N) L := of fun i j => if j = c then if c < i then b i c / b c c else 0 else 0
      have hE (M : Matrix (Fin N) (Fin N) L) (i j) : (E * M) i j = if c < i then b i c / b c c * M c j else 0 := by simp [mul_apply, E]
      have E2 : E * E = 0 := by ext i j; rw [hE]; simp [E]
      have Er : Bd r E := fun i j => by
        simp only [E, of_apply]; split_ifs with _ h
        exacts [by simpa [dg b2, h.ne'] using b2 i c h.le, by simpa, by simpa]
      have Eb : Bd r (E * b) := by simpa using Er.mul b1
      refine ⟨l + l * E, b - E * b, ?_, fun i j ij => ?_, ?_, b1.sub (Eb.mono r1.le), fun i j ij => ?_, fun i j ij jn => ?_⟩
      · rw [show (l + l * E) * (b - E * b) = l * b - l * (E * E) * b by noncomm_ring, E2, e]; simp
      · rw [Matrix.add_apply, lo i j ij, add_eq_left, mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [E, of_apply]; split_ifs
        exacts [by rw [lo i m (by omega), if_neg (by omega), zero_mul], mul_zero _, mul_zero _]
      · rw [add_sub_right_comm]; exact l1.add (by simpa using (l1.of_sub r1.le).mul Er)
      · rw [sub_right_comm]; exact sub_le (b2 i j ij) (Eb i j)
      rw [Matrix.sub_apply, hE]
      obtain lt | rfl : j < c ∨ j = c := by omega
      · simp [z i j ij lt, z c j lt lt]
      · rw [if_pos ij, div_mul_cancel₀ _ fun h => by simpa [h] using dg b2 j, sub_self]
  obtain ⟨l, b, e, lo, l1, -, b2, z⟩ := key N le_rfl
  have up : b.BlockTriangular id := fun i j h => z i j h j.2
  refine ⟨l, b, e, lo, l1, up, ?_⟩
  rw [det_of_upperTriangular up]
  exact (Finset.prod_ne_zero_iff.2 fun j _ h => by simpa [h] using dg b2 j).isUnit

end ArtinAllFields.EF.An.Circ
