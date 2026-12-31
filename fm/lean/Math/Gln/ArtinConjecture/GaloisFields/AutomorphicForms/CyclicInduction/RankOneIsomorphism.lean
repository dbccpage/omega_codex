import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.RankOneHeckeRestriction
open DworkFamily.St (Fld Qb AbsGaloisRat Rep Ql)
open LocalCorrespondence (lf)

section wd
variable {x : LocalCorrespondence.LF}

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  unfold LocalCorrespondence.LF.deg
  rw [Subgroup.coe_mul, Prod.snd_mul, toAdd_mul]

theorem deg_zpow (a : x.W) (m : ℤ) : LocalCorrespondence.LF.deg (a ^ m) = m * LocalCorrespondence.LF.deg a := by
  unfold LocalCorrespondence.LF.deg
  rw [Subgroup.coe_zpow, Prod.pow_snd, toAdd_zpow, smul_eq_mul]

theorem deg_one : LocalCorrespondence.LF.deg (1 : x.W) = 0 := rfl

theorem nrm_zero (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by
  unfold LocalCorrespondence.LF.nrm
  rw [mul_zero, Complex.cpow_zero]

theorem matrix_fin_one_ext {R : Type} {A B : Matrix (Fin 1) (Fin 1) R} (h : A 0 0 = B 0 0) : A = B := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h

theorem matrix_fin_one_eq_zero_of_isNilpotent {A : Matrix (Fin 1) (Fin 1) ℂ} (h : IsNilpotent A) : A = 0 := by
  obtain ⟨k, hk⟩ := h
  apply matrix_fin_one_ext
  have e : ∀ n : ℕ, (A ^ n) 0 0 = A 0 0 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  have := e k
  rw [hk] at this
  simp only [Matrix.zero_apply] at this ⊢
  exact pow_eq_zero_iff'.1 this.symm |>.1

theorem N1 (V : LocalCorrespondence.WD x 1) : V.N = 0 := matrix_fin_one_eq_zero_of_isNilpotent V.nil

theorem gl_fin_one_eq_one_of_unipotent {u : GL (Fin 1) ℂ} (h : IsNilpotent (u.val - 1)) : u = 1 := by
  have := matrix_fin_one_eq_zero_of_isNilpotent h
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have h0 := congrFun (congrFun this 0) 0
  simp only [Matrix.sub_apply, Matrix.zero_apply] at h0
  rw [Units.val_one]
  exact sub_eq_zero.1 h0

theorem GL1_ne (X : GL (Fin 1) ℂ) : X.val 0 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun X.mul_inv 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, h, zero_mul, Matrix.one_apply_eq] at this
  exact zero_ne_one this

variable {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime]

theorem entry_eq_of_isWeilDeligneAwayFromP {ι : Ql p ≃+* ℂ} {ρ : Rep p 1} {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {V : LocalCorrespondence.WD (lf v) 1}
    (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) : ∀ (w : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g → V.ρ w 0 0 = ι ((ρ g).val 0 0) := by
  obtain ⟨Φ, t, u, X, hΦ, -, -, -, hu, -, -, hmain⟩ := h
  intro w g hg
  have hu1 := gl_fin_one_eq_one_of_unipotent hu
  subst hu1
  set m : ℤ := - LocalCorrespondence.LF.deg w with hm
  have hw : Φ ^ m * (Φ ^ (-m) * w) = w := by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have hd : LocalCorrespondence.LF.deg (Φ ^ (-m) * w) = 0 := by rw [deg_mul, deg_zpow, hΦ, hm]; ring
  have := hmain m (Φ ^ (-m) * w) g hd (by rw [hw]; exact hg)
  rw [hw, N1 V, nrm_zero, smul_zero, IsNilpotent.exp_zero, one_zpow, Units.val_one, mul_one, mul_one, one_smul] at this
  have e := congrFun (congrFun this 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at e
  have hX := GL1_ne X
  rw [mul_comm] at e
  exact (mul_left_cancel₀ hX e).symm

theorem isWeilDeligne_of_rank_one {ι : Ql p ≃+* ℂ} {ρ : Rep p 1} {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {V : LocalCorrespondence.WD (lf v) 1}
    (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (t : (lf v).W → Ql p)
    (ht1 : ∀ a b, LocalCorrespondence.LF.deg a = 0 → LocalCorrespondence.LF.deg b = 0 → t (a * b) = t a + t b)
    (ht2 : ContinuousOn t {a | LocalCorrespondence.LF.deg a = 0}) (ht3 : ∃ a, LocalCorrespondence.LF.deg a = 0 ∧ t a ≠ 0)
    (h : ∀ (w : (lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g → V.ρ w 0 0 = ι ((ρ g).val 0 0)) : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0 := by
  refine ⟨Φ, t, 1, 1, hΦ, ht1, ht2, ht3, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_⟩
  intro m a g _ hg
  rw [N1 V, nrm_zero, smul_zero, IsNilpotent.exp_zero, one_zpow, Units.val_one, mul_one, mul_one, one_smul, mul_one,
    one_mul]
  apply matrix_fin_one_ext
  rw [Matrix.map_apply]
  exact (h _ g hg).symm

theorem iso1 {V U : LocalCorrespondence.WD x 1} (h : V.Iso U) (w : x.W) : U.ρ w 0 0 = V.ρ w 0 0 := by
  obtain ⟨X, -, hX⟩ := h
  have e := congrFun (congrFun (hX w) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, mul_comm] at e
  exact mul_left_cancel₀ (GL1_ne X) e

end wd
end ArtinGaloisProofs.RankOneHeckeRestriction
