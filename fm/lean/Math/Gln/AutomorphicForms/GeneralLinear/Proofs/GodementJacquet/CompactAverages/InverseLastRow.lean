import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {K : Type} [NormedField K] {n : ℕ}

theorem det_bd {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (h : ∀ a b, ‖A a b‖ ≤ 1) : ‖A.det‖ ≤ (m.factorial : ℝ) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), ‖((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i‖ ≤ 1 := by
    intro σ _
    rw [norm_mul, norm_prod]
    have h1 : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    rw [h1, one_mul]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _
  refine (Finset.sum_le_sum this).trans ?_
  simp [Fintype.card_perm]

theorem exists_entryBound_gl (g : GL (Fin n) K) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) this, le_trans (le_add_of_nonneg_left (norm_nonneg _)) this⟩

theorem unipotent_mul_diagonal_apply (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) (a c : Fin n) (h : c ≤ a) :
    (y * dg t).val a c = if a = c then (t a).val else 0 := by
  have : (y * dg t).val a c = y.val a c * (t c).val := by
    simp [dg, Units.val_mul, Matrix.mul_diagonal]
  rw [this, hy a c h]
  split_ifs with e
  · subst e; simp
  · simp

theorem hess : ∀ (m : ℕ) (H : Matrix (Fin (m + 1)) (Fin (m + 1)) K), (∀ a b, ‖H a b‖ ≤ 1) →
    (∀ a c : Fin m, c < a → H a.succ c.castSucc = 0) → ∀ j : Fin (m + 1),
    ‖(H.submatrix j.succAbove Fin.castSucc).det‖ ≤
      m.factorial * ∏ l : Fin m, (if j.val ≤ l.val then ‖H l.succ l.castSucc‖ else 1)
  | 0, H, _, _, j => by simp
  | m + 1, H, hB, hz, j => by
    induction j using Fin.lastCases with
    | last =>
      have h1 := det_bd (H.submatrix (Fin.last (m + 1)).succAbove Fin.castSucc) (fun i j => hB _ _)
      have e : ∏ l : Fin (m + 1), (if (Fin.last (m + 1)).val ≤ l.val then ‖H l.succ l.castSucc‖ else 1) = 1 := by
        apply Finset.prod_eq_one
        intro l _
        rw [if_neg]
        have := l.2
        simp only [Fin.val_last]; omega
      rw [e, mul_one]; exact h1
    | cast j =>
      have h0 : ∀ c : Fin (m + 1), (H.submatrix j.castSucc.succAbove Fin.castSucc) (Fin.last m) c = H (Fin.last m).succ c.castSucc := by
        intro c
        rw [submatrix_apply, Fin.succAbove_of_le_castSucc]
        exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)
      have h2 : ((H.submatrix j.castSucc.succAbove Fin.castSucc).submatrix (Fin.last m).succAbove (Fin.last m).succAbove) =
          (H.submatrix Fin.castSucc Fin.castSucc).submatrix j.succAbove Fin.castSucc := by
        ext a b
        simp only [submatrix_apply, Fin.succAbove_last, Fin.castSucc_succAbove_castSucc]
      rw [Matrix.det_succ_row _ (Fin.last m), Finset.sum_eq_single (Fin.last m)]
      · rw [h0, h2, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Fin.prod_univ_castSucc]
        have ih := hess m (H.submatrix Fin.castSucc Fin.castSucc) (fun a b => hB _ _)
          (fun a c h => by
            have := hz a.castSucc c.castSucc (Fin.castSucc_lt_castSucc_iff.2 h)
            simpa only [submatrix_apply, Fin.succ_castSucc] using this) j
        have e1 : (if (j.castSucc : Fin (m + 2)).val ≤ (Fin.last m).val then ‖H (Fin.last m).succ (Fin.last m).castSucc‖ else 1) =
            ‖H (Fin.last m).succ (Fin.last m).castSucc‖ := by
          rw [if_pos]; have := j.2; simp only [Fin.val_castSucc, Fin.val_last]; omega
        rw [e1]
        have e2 : ∏ l : Fin m, (if j.val ≤ l.val then ‖(H.submatrix Fin.castSucc Fin.castSucc) l.succ l.castSucc‖ else 1) =
            ∏ l : Fin m, (if (j.castSucc : Fin (m + 2)).val ≤ (l.castSucc : Fin (m + 1)).val then ‖H l.castSucc.succ l.castSucc.castSucc‖ else 1) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          simp only [submatrix_apply, Fin.succ_castSucc, Fin.val_castSucc]
        rw [e2] at ih
        set P := ∏ l : Fin m, (if (j.castSucc : Fin (m + 2)).val ≤ (l.castSucc : Fin (m + 1)).val then ‖H l.castSucc.succ l.castSucc.castSucc‖ else 1) with hP
        have hP0 : 0 ≤ P := Finset.prod_nonneg fun l _ => by split_ifs <;> positivity
        have hf : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ m)
        calc ‖H (Fin.last m).succ (Fin.last m).castSucc‖ * ‖((H.submatrix Fin.castSucc Fin.castSucc).submatrix j.succAbove Fin.castSucc).det‖
            ≤ ‖H (Fin.last m).succ (Fin.last m).castSucc‖ * (m.factorial * P) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          _ ≤ ‖H (Fin.last m).succ (Fin.last m).castSucc‖ * ((m + 1).factorial * P) := by gcongr
          _ = _ := by ring
      · intro c _ hc
        rw [h0, hz (Fin.last m) c (lt_of_le_of_ne (Fin.le_last c) hc)]
        simp
      · simp

theorem inv_last (g : GL (Fin (n + 1)) K) (j : Fin (n + 1)) :
    ‖g.inv (Fin.last n) j‖ * ‖g.val.det‖ = ‖(g.val.submatrix j.succAbove Fin.castSucc).det‖ := by
  have h1 : g.val.adjugate = g.val.det • g.inv := by
    have : g.inv * (g.val * g.val.adjugate) = g.inv * (g.val.det • 1) := by rw [Matrix.mul_adjugate]
    rw [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at this
    exact this
  have h2 := Matrix.adjugate_fin_succ_eq_det_submatrix g.val (Fin.last n) j
  rw [h1, Fin.succAbove_last] at h2
  have h3 := congrArg norm h2
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h3
  rw [← h3, mul_comm]

theorem prod_tri (x : Fin n → ℝ) : ∏ j : Fin (n + 1), ∏ l : Fin n, (if j.val ≤ l.val then x l else 1) = ∏ l : Fin n, x l ^ (l.val + 1) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ l.val) = Finset.Iic l.castSucc := by
    ext j; simp [Fin.le_def]
  rw [this, Fin.card_Iic]; simp

end GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
