import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.GaussianBound

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

lemma entrySumNorm_nonneg {a b S : Type} [Fintype a] [Fintype b] [SeminormedAddCommGroup S]
    (X : Matrix a b S) :
    0 ≤ nm X := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

lemma real_dotProduct_self_nonneg (v : Fin g → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_eq_sum_sq]; positivity

lemma im_quadratic_form_nonneg_of_reg {H : ℝ} (hH : 0 ≤ H) {Ω : Mat ℂ g} (h : Reg H Ω) (v : Fin g → ℝ) :
    0 ≤ v ⬝ᵥ Ω.map im *ᵥ v := by
  by_contra hq
  push_neg at hq
  have h1 := h v
  have h2 : v ⬝ᵥ v ≤ 0 := h1.trans (mul_nonpos_of_nonneg_of_nonpos hH hq.le)
  have h3 : v ⬝ᵥ v = 0 := le_antisymm h2 (real_dotProduct_self_nonneg v)
  have h4 : v = 0 := dotProduct_self_eq_zero.mp h3
  subst h4
  simp at hq

lemma reg_mono_of_le {H H' : ℝ} (hH : 0 ≤ H) (hle : H ≤ H') {Ω : Mat ℂ g} (h : Reg H Ω) :
    Reg H' Ω := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right hle (im_quadratic_form_nonneg_of_reg hH h v))

lemma abs_im_quadratic_form_le (D : Mat ℂ g) (v : Fin g → ℝ) : |v ⬝ᵥ D.map im *ᵥ v| ≤ nm D * (v ⬝ᵥ v) := by
  have hsq : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => by
    simp only [dotProduct]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  have hpair : ∀ i j, |v i| * |v j| ≤ v ⬝ᵥ v := fun i j => by
    have := hsq i; have := hsq j
    nlinarith [abs_mul_abs_self (v i), abs_mul_abs_self (v j), sq_nonneg (|v i| - |v j|)]
  have key : ∀ i j, |v i * ((D i j).im * v j)| ≤ ‖D i j‖ * (v ⬝ᵥ v) := fun i j => by
    rw [abs_mul, abs_mul, mul_left_comm]
    exact mul_le_mul (Complex.abs_im_le_norm _) (hpair i j) (by positivity) (norm_nonneg _)
  calc |v ⬝ᵥ D.map im *ᵥ v| = |∑ i, ∑ j, v i * ((D i j).im * v j)| := by
        simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |v i * ((D i j).im * v j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ‖D i j‖ * (v ⬝ᵥ v) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = nm D * (v ⬝ᵥ v) := by simp only [nm, Finset.sum_mul]

lemma one_le_mul_matrixNorm_of_reg (hg : 0 < g) {H : ℝ} (hH : 0 ≤ H) {Ω : Mat ℂ g} (h : Reg H Ω) :
    1 ≤ H * nm Ω := by
  set i0 : Fin g := ⟨0, hg⟩
  have h1 := h (Pi.single i0 1)
  have e1 : (Pi.single i0 (1 : ℝ) : Fin g → ℝ) ⬝ᵥ Pi.single i0 1 = 1 := by simp
  have e2 : (Pi.single i0 (1 : ℝ) : Fin g → ℝ) ⬝ᵥ Ω.map im *ᵥ Pi.single i0 1 = (Ω i0 i0).im := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have e3 : ‖Ω i0 i0‖ ≤ nm Ω := by
    unfold nm
    exact (Finset.single_le_sum (f := fun j => ‖Ω i0 j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i0)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖Ω i j‖)
      (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i0))
  have e4 : (Ω i0 i0).im ≤ ‖Ω i0 i0‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rw [e1, e2] at h1
  have := mul_le_mul_of_nonneg_left (e4.trans e3) hH
  linarith

lemma sq_le_sq_mul_pow_six {C X : ℝ} (hC : 1 ≤ C) (hX0 : 0 ≤ X) (h6 : 1 ≤ C ^ 2 * X ^ 6) :
    X ^ 2 ≤ C ^ 2 * X ^ 6 := by
  rcases le_total 1 X with h | h
  · have a1 : X ^ 2 ≤ X ^ 6 := pow_le_pow_right₀ h (by norm_num)
    have a2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have a3 : 0 ≤ X ^ 6 := by positivity
    nlinarith
  · have h46 : X ^ 6 ≤ X ^ 4 := pow_le_pow_of_le_one hX0 h (by norm_num)
    have h4 : 1 ≤ C ^ 2 * X ^ 4 := h6.trans (mul_le_mul_of_nonneg_left h46 (sq_nonneg C))
    calc X ^ 2 = X ^ 2 * 1 := by ring
      _ ≤ X ^ 2 * (C ^ 2 * X ^ 4) := mul_le_mul_of_nonneg_left h4 (sq_nonneg X)
      _ = C ^ 2 * X ^ 6 := by ring

lemma submatrix_id_mul_columns₂ {m : ℕ} (A : Mat ℂ g) (X : Matrix (Fin g) (Fin m) ℂ) (f : Fin g → Fin m) :
    (A * X).submatrix id f = A * X.submatrix id f := by
  ext i j; simp [Matrix.mul_apply]

lemma period_eq_of_sim {T T' : Mat ℂ (g + g)} (h : Sim T T') : per T = per T' := by
  obtain ⟨A, hA, hX⟩ := h
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  unfold per
  rw [hX, submatrix_id_mul_columns₂, submatrix_id_mul_columns₂, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

lemma period_block_det_ne_zero_of_sim {T T' : Mat ℂ (g + g)} (h : Sim T T')
    (h' : ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T').submatrix id (Fin.natAdd g)).det ≠ 0) :
    ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T).submatrix id (Fin.natAdd g)).det ≠ 0 := by
  obtain ⟨A, hA, hX⟩ := h
  rw [hX, submatrix_id_mul_columns₂, Matrix.det_mul]
  exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero h'

lemma period_block_det_ne_zero_of_symplectic (s : Mat ℝ (g + g)) (hs : IsSymplecticMatrix s) :
    ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s).submatrix id (Fin.natAdd g)).det ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := per_bound g
  have hreg := (hb s hs).2
  intro hdet
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    rw [Matrix.det_isEmpty] at hdet
    exact one_ne_zero hdet
  · have hper : per (cx s) = 0 := by
      unfold per
      rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet]; exact not_isUnit_zero),
        Matrix.zero_mul]
    have h1 := one_le_mul_matrixNorm_of_reg hg (mul_nonneg (by linarith) (sq_nonneg _)) hreg
    rw [hper] at h1
    simp [nm] at h1
    linarith

lemma differentiable_matrix_entry {m p : ℕ} (k : Fin m) (c : Fin p) :
    Differentiable ℂ fun M : Fin m → Fin p → ℂ => M k c := by
  first | fun_prop | exact (differentiable_apply c).comp (differentiable_apply k)

lemma differentiable_finset_prod_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) (f : ι → E → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun M => ∏ i ∈ s, f i M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiable_const (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

lemma differentiable_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (F : E → Mat ℂ m) (hF : ∀ i j, Differentiable ℂ fun M => F M i j) :
    Differentiable ℂ fun M => (F M).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ =>
    (differentiable_finset_prod_complex _ (fun i M => F M (σ i) i) fun i => hF _ _).const_mul _

lemma differentiableAt_period_map {T : Mat ℂ (g + g)}
    (hT : ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T).submatrix id (Fin.natAdd g)).det ≠ 0) :
    DifferentiableAt ℂ (fun M : Fin (g + g) → Fin (g + g) → ℂ => of.symm (per (of M))) (of.symm T) := by
  have hentry : ∀ (f : Fin g → Fin (g + g)) a b, Differentiable ℂ
      fun M : Fin (g + g) → Fin (g + g) → ℂ => ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id f) a b := by
    intro f a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, id]
    exact Differentiable.fun_sum fun k _ =>
      (differentiable_matrix_entry k (f b)).const_mul _
  have hdet := differentiable_det_of_entries (fun M : Fin (g + g) → Fin (g + g) → ℂ =>
    (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id (Fin.natAdd g)) (hentry _)
  have hadj : ∀ a b, Differentiable ℂ fun M : Fin (g + g) → Fin (g + g) → ℂ =>
      ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id (Fin.natAdd g)).adjugate a b := fun a b => by
    simp only [Matrix.adjugate_apply]
    refine differentiable_det_of_entries _ fun c d => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiable_const _
    · exact hentry _ c d
  rw [differentiableAt_pi]
  intro i
  rw [differentiableAt_pi]
  intro j
  have e : (fun M : Fin (g + g) → Fin (g + g) → ℂ => of.symm (per (of M)) i j) = fun M =>
      ∑ k, (((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id (Fin.natAdd g)).det)⁻¹ *
        ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id (Fin.natAdd g)).adjugate i k *
        ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * of M).submatrix id (Fin.castAdd g)) k j := by
    funext M
    simp only [per, Matrix.of_symm_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact DifferentiableAt.fun_sum fun k _ =>
    (((hdet _).inv hT).mul (hadj i k _)).mul (hentry _ k j _)

end MumfordTateTateForms
