import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.Jets
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.CasimirSums
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

lemma Pmat_mul_self : ProjectionOffZeroMatrix n * ProjectionOffZeroMatrix n = ProjectionOffZeroMatrix n := by
  ext i l; simp only [mul_apply, ProjectionOffZeroMatrix, of_apply]; exact P_sq i l

lemma symplecticFormMatrix_mul_self : DegenerateAlternatingMatrix n * DegenerateAlternatingMatrix n = -ProjectionOffZeroMatrix n := by
  ext i l; simp only [mul_apply, ProjectionOffZeroMatrix, of_apply, Matrix.neg_apply]; exact J_sq i l

lemma transpose_Pmat : (ProjectionOffZeroMatrix n)ᵀ = ProjectionOffZeroMatrix n := by
  ext i j; simp only [transpose_apply, ProjectionOffZeroMatrix, of_apply]; exact Pm_apply_comm i j

lemma transpose_Jm_eq_neg : (DegenerateAlternatingMatrix n)ᵀ = -DegenerateAlternatingMatrix n := by
  ext i j; simp only [transpose_apply, Matrix.neg_apply]; exact Jm_apply_swap_eq_neg i j

section grp
variable (g : grp n False)

lemma column_zero_apply (i : Fin (2 * n + 1)) : g.val.val i 0 = if i = 0 then 1 else 0 := by
  have h := congrFun (compactSymplecticGroup_mulVec_single_zero g) i
  simp only [mulVec_single_one, Pi.single_apply] at h
  simpa [col] using h

lemma compactSymplecticGroup_row_zero (j : Fin (2 * n + 1)) : g.val.val 0 j = if j = 0 then 1 else 0 := by
  have hu : star g.val.val * g.val.val = 1 := mem_unitaryGroup_iff'.1 g.val.2
  have h1 : star g.val.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    conv_lhs => rw [← compactSymplecticGroup_mulVec_single_zero g]
    rw [mulVec_mulVec, hu, one_mulVec]
  have h := congrFun h1 j
  simp only [mulVec_single_one, Pi.single_apply] at h
  simp only [col, star_apply, transpose_apply] at h
  have h2 := congrArg star h
  rw [star_star] at h2
  rw [h2]; split_ifs <;> simp

lemma g_P : g.val.val * ProjectionOffZeroMatrix n = ProjectionOffZeroMatrix n * g.val.val := by
  ext i j
  simp only [mul_apply, ProjectionOffZeroMatrix, of_apply]
  rw [sum_P_right, sum_P_left]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [hi, hj]
  · have : i = 0 := Fin.ext hi
    rw [if_pos hi, if_neg hj, this, compactSymplecticGroup_row_zero, if_neg (fun h => hj (by rw [h]; rfl))]
  · have : j = 0 := Fin.ext hj
    rw [if_neg hi, if_pos hj, this, column_zero_apply, if_neg (fun h => hi (by rw [h]; rfl))]
  · rw [if_neg hi, if_neg hj]

lemma transpose_mul_symplecticFormMatrix : g.val.valᵀ * DegenerateAlternatingMatrix n = DegenerateAlternatingMatrix n * star g.val.val := by
  have hu : g.val.val * star g.val.val = 1 := mem_unitaryGroup_iff.1 g.val.2
  calc g.val.valᵀ * DegenerateAlternatingMatrix n = g.val.valᵀ * DegenerateAlternatingMatrix n * (g.val.val * star g.val.val) := by rw [hu, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, compactSymplecticGroup_preserves_form g]

lemma transpose_pow_mul_J (k : ℕ) : (g.val.val ^ k)ᵀ * DegenerateAlternatingMatrix n = DegenerateAlternatingMatrix n * star g.val.val ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, transpose_mul_symplecticFormMatrix, Matrix.mul_assoc, ← pow_succ']

lemma J_mul_transpose_pow_mul_J (k : ℕ) : DegenerateAlternatingMatrix n * (g.val.val ^ k)ᵀ * DegenerateAlternatingMatrix n = -(ProjectionOffZeroMatrix n * star g.val.val ^ k) := by
  rw [Matrix.mul_assoc, transpose_pow_mul_J, ← Matrix.mul_assoc, symplecticFormMatrix_mul_self, Matrix.neg_mul]

def qn (g : grp n False) (k : ℕ) : ℂ := trace (ProjectionOffZeroMatrix n * g.val.val ^ k)

lemma trace_P_star_pow (k : ℕ) : trace (ProjectionOffZeroMatrix n * star g.val.val ^ k) = qn g k := by
  have h := congrArg trace (J_mul_transpose_pow_mul_J g k)
  rw [trace_neg, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, symplecticFormMatrix_mul_self, Matrix.mul_neg, trace_neg] at h
  have h2 : trace ((g.val.val ^ k)ᵀ * ProjectionOffZeroMatrix n) = qn g k := by
    rw [← transpose_Pmat, ← transpose_mul, trace_transpose]; rfl
  rw [h2] at h
  exact (neg_inj.1 h).symm

lemma P_comm_pow (k : ℕ) : g.val.val ^ k * ProjectionOffZeroMatrix n = ProjectionOffZeroMatrix n * g.val.val ^ k :=
  ((Commute.pow_left (g_P g) k) : _)

lemma P_comm_star_pow (k : ℕ) : star g.val.val ^ k * ProjectionOffZeroMatrix n = ProjectionOffZeroMatrix n * star g.val.val ^ k := by
  have h : star g.val.val * ProjectionOffZeroMatrix n = ProjectionOffZeroMatrix n * star g.val.val := by
    have := congrArg star (g_P g)
    rw [star_mul, star_mul] at this
    have hP : star (ProjectionOffZeroMatrix n) = ProjectionOffZeroMatrix n := by
      rw [star_eq_conjTranspose]; ext i j; simp only [conjTranspose_apply, ProjectionOffZeroMatrix, of_apply]
      rw [Pm_apply_comm i j]; exact conj_projectionOffZeroEntry i j
    rw [hP] at this; exact this.symm
  exact ((Commute.pow_left h k) : _)

lemma pow_star_pow (b : ℕ) : g.val.val ^ b * star g.val.val ^ b = 1 := by
  have hu : g.val.val * star g.val.val = 1 := mem_unitaryGroup_iff.1 g.val.2
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (g.val.val), hu, Matrix.one_mul, ih]

lemma trace_pow_P_star (a b : ℕ) :
    trace (g.val.val ^ a * ProjectionOffZeroMatrix n * star g.val.val ^ b) = qn g (Int.natAbs ((a : ℤ) - b)) := by
  rcases le_total b a with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((b + c : ℕ) : ℤ) - b = c by push_cast; ring, Int.natAbs_natCast]
    have e : g.val.val ^ (b + c) * ProjectionOffZeroMatrix n * star g.val.val ^ b = g.val.val ^ c * ProjectionOffZeroMatrix n := by
      calc g.val.val ^ (b + c) * ProjectionOffZeroMatrix n * star g.val.val ^ b
          = g.val.val ^ c * (g.val.val ^ b * ProjectionOffZeroMatrix n) * star g.val.val ^ b := by
            rw [show b + c = c + b from Nat.add_comm b c, pow_add, Matrix.mul_assoc (g.val.val ^ c)]
        _ = g.val.val ^ c * (ProjectionOffZeroMatrix n * g.val.val ^ b) * star g.val.val ^ b := by rw [P_comm_pow]
        _ = g.val.val ^ c * ProjectionOffZeroMatrix n * (g.val.val ^ b * star g.val.val ^ b) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [pow_star_pow, Matrix.mul_one]
    rw [e, trace_mul_comm]; rfl
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (a : ℤ) - ((a + c : ℕ) : ℤ) = -c by push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast, pow_add]
    have e : g.val.val ^ a * ProjectionOffZeroMatrix n * (star g.val.val ^ a * star g.val.val ^ c) = ProjectionOffZeroMatrix n * star g.val.val ^ c := by
      calc g.val.val ^ a * ProjectionOffZeroMatrix n * (star g.val.val ^ a * star g.val.val ^ c)
          = (g.val.val ^ a * ProjectionOffZeroMatrix n) * star g.val.val ^ a * star g.val.val ^ c := by simp only [Matrix.mul_assoc]
        _ = ProjectionOffZeroMatrix n * g.val.val ^ a * star g.val.val ^ a * star g.val.val ^ c := by rw [P_comm_pow]
        _ = ProjectionOffZeroMatrix n * (g.val.val ^ a * star g.val.val ^ a) * star g.val.val ^ c := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [pow_star_pow, Matrix.mul_one]
    rw [e, trace_P_star_pow]

end grp

end ArtinGaloisProofs.SymplecticWeylMoments
