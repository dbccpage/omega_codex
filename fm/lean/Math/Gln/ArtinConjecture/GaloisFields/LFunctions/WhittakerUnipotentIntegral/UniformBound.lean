import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Integrability
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6int2
variable {x : LF}

theorem q_pos (x : LF) : 0 < x.q := Nat.pos_of_ne_zero fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem eps_pos (x : LF) (m : ℕ) : (0 : ℝ) < (x.q : ℝ) ^ (-(m : ℤ)) :=
  zpow_pos (by exact_mod_cast q_pos x) _

theorem eps_le_one (x : LF) (m : ℕ) : (x.q : ℝ) ^ (-(m : ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by exact_mod_cast q_pos x) (neg_nonpos.2 (Nat.cast_nonneg _))

theorem cm_zero_row {k : ℕ} (c : Fin (k + 1) → x.K) (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K)
    (b : Fin (k + 1)) : (cm c * Q) 0 b = c 0 * Q (Fin.last k) b := by
  have hk : ∀ l : Fin k, (l : ℕ) ≠ k := fun l => l.isLt.ne
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [cm, hk]

theorem cm_succ_row {k : ℕ} (c : Fin (k + 1) → x.K) (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K)
    (a : Fin k) (b : Fin (k + 1)) : (cm c * Q) a.succ b = Q a.castSucc b + c a.succ * Q (Fin.last k) b := by
  have hk : ∀ l : Fin k, (l : ℕ) ≠ k := fun l => l.isLt.ne
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [cm, hk, Fin.val_inj, add_comm]

theorem cm_det {k : ℕ} (c : Fin (k + 1) → x.K) : ‖(cm c).det‖ = ‖c 0‖ := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last k)]
  · have e : (cm c).submatrix Fin.succ (Fin.last k).succAbove = 1 := by
      ext a b
      have hk : (b : ℕ) ≠ k := b.isLt.ne
      simp [cm, Matrix.one_apply, hk, Fin.val_inj]
    rw [e]
    simp [cm]
  · intro l _ hl
    have : (l : ℕ) ≠ k := fun h => hl (Fin.ext (by simp; omega))
    simp [cm, this]
  · simp

theorem unip_mul_dg_column {k : ℕ} (v : UnipotentIndex (k + 1) → x.K) (t : x.K) (i : Fin (k + 1)) :
    (unip v * dg (n := k + 1) t : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K) i 0 = if i = 0 then t else 0 := by
  simp only [dg, Matrix.mul_diagonal]
  by_cases h : i = 0
  · subst h; simp [unip]
  · simp [unip, h]

theorem det_unip_mul_firstDiagonal {k : ℕ} (v : UnipotentIndex (k + 1) → x.K) (t : x.K) : (unip v * dg (n := k + 1) t).det = t := by
  simp only [dg]
  rw [det_mul, det_unip, det_diagonal, Fin.prod_univ_succ]
  simp

theorem inK_mul_of_norm_sub_one_le {n m : ℕ} {j h : Matrix (Fin n) (Fin n) x.K} (hj : InPrincipalCongruenceSubgroup m j)
    (hh : ∀ a b, ‖(h - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ))) : InPrincipalCongruenceSubgroup m (j * h) := by
  intro a b
  have e : j * h - 1 = (j - 1) + j * (h - 1) := by rw [mul_sub, mul_one]; abel
  have hε0 := (eps_pos x m).le
  have hε1 := eps_le_one x m
  have hj1 : ∀ l, ‖j a l‖ ≤ 1 := fun l => by
    have e2 : j a l = (j - 1) a l + (1 : Matrix (Fin n) (Fin n) x.K) a l := by simp
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hj a l).trans hε1) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [e, Matrix.add_apply, Matrix.mul_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hj a b) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun l _ => ?_
  rw [norm_mul]
  calc ‖j a l‖ * ‖(h - 1) l b‖ ≤ 1 * (x.q : ℝ) ^ (-(m : ℤ)) :=
        mul_le_mul (hj1 l) (hh l b) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

variable {n : ℕ} {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n}

theorem phi_mul (hE : IsElementaryFunction D f m Φ) (g : x.G n) (hg : Φ g.val ≠ 0) (h : Matrix (Fin n) (Fin n) x.K)
    (hh : ∀ a b, ‖(h - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ))) : Φ (g.val * h) = Φ g.val := by
  obtain ⟨v, t, j, ht, hj, e⟩ := hE.2.2.2.2 g hg
  rw [e, mul_assoc, hE.2.2.2.1 v t (j * h) ht (inK_mul_of_norm_sub_one_le hj hh), hE.2.2.2.1 v t j ht hj]

theorem phi_eq (hE : IsElementaryFunction D f m Φ) (g h : x.G n)
    (hh : ∀ a b, ‖(h.val - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ)))
    (hh' : ∀ a b, ‖((h⁻¹ : x.G n).val - 1) a b‖ ≤ (x.q : ℝ) ^ (-(m : ℤ))) :
    Φ (g * h).val = Φ g.val := by
  by_cases h1 : Φ g.val = 0
  · by_cases h2 : Φ (g * h).val = 0
    · rw [h1, h2]
    · have := phi_mul hE (g * h) h2 _ hh'
      rw [← Units.val_mul, mul_inv_cancel_right] at this
      exact this.symm
  · rw [Units.val_mul]; exact phi_mul hE g h1 _ hh

theorem phi_bound (hE : IsElementaryFunction D f m Φ) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) (hC0 : 0 ≤ C) (g : x.G n) :
    ‖Φ g.val‖ ≤ C := by
  by_cases h : Φ g.val = 0
  · rw [h, norm_zero]; exact hC0
  obtain ⟨v, t, j, ht, hj, e⟩ := hE.2.2.2.2 g h
  rw [e, hE.2.2.2.1 v t j ht hj, norm_mul, norm_inv, psiN, Circle.norm_coe, inv_one, one_mul]
  exact hC t

end ArtinGaloisProofs.z6int2
