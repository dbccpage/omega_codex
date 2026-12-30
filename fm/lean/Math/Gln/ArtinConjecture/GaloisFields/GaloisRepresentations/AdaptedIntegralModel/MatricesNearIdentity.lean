import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.PowersTendToOne
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section dets
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prod_le_one {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem det_le {M : Matrix ι ι K} (h : Int M) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rw [one_smul]; exact prod_le_one fun i _ => h _ _
  · rw [Units.neg_smul, one_smul, norm_neg]; exact prod_le_one fun i _ => h _ _

theorem Int.updateRow {M : Matrix ι ι K} (h : Int M) (j i : ι) : Int (M.updateRow j (Pi.single i 1)) := by
  intro a b
  by_cases ha : a = j
  · subst ha; rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  · rw [Matrix.updateRow_ne ha]; exact h a b

theorem inv_int {M : Matrix ι ι K} (h : Int M) (hd : ‖M.det‖ = 1) : Int M⁻¹ ∧ M * M⁻¹ = 1 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 (fun e => by rw [e, norm_zero] at hd; exact zero_ne_one hd)
  refine ⟨fun a b => ?_, Matrix.mul_nonsing_inv M hu⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one,
    one_mul, Matrix.adjugate_apply]
  exact det_le (h.updateRow b a)

theorem IsNearIdentity.det {M : Matrix ι ι K} (h : IsNearIdentity M) : ‖M.det - 1‖ < 1 := by
  have hI := h.int
  have hoff : ∀ a b, a ≠ b → ‖M a b‖ < 1 := fun a b hab => by
    have := h a b; rwa [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
  have hdiag : ∀ a, ‖M a a - 1‖ < 1 := fun a => by
    have := h a a; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
  rw [add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id]
    have key : ∀ s : Finset ι, ‖∏ a ∈ s, M a a - 1‖ < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have e : M a a * ∏ x ∈ s, M x x - 1 = (M a a - 1) * ∏ x ∈ s, M x x + (∏ x ∈ s, M x x - 1) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one fun x _ => hI x x)).trans_lt (hdiag a)
    exact key _
  · refine sum_lt fun σ hσ => ?_
    have hne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra! h'; exact hne (Equiv.ext h')
    have hsmall : ‖∏ i, M (σ i) i‖ < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one fun x _ => hI _ _)).trans_lt (hoff _ _ ha)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rwa [one_smul]
    · rwa [Units.neg_smul, one_smul, norm_neg]

theorem IsNearIdentity.inv {M : Matrix ι ι K} (h : IsNearIdentity M) : IsNearIdentity M⁻¹ ∧ M * M⁻¹ = 1 := by
  have hd : ‖M.det‖ = 1 := by
    have := h.det
    have e : M.det = (M.det - 1) + 1 := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne), norm_one,
      max_eq_right this.le]
  obtain ⟨hi, hm⟩ := inv_int h.int hd
  refine ⟨?_, hm⟩
  have hm' : M⁻¹ * M = 1 := mul_eq_one_comm.mp hm
  have e : M⁻¹ - 1 = -(M⁻¹ * (M - 1)) := by rw [Matrix.mul_sub, hm', Matrix.mul_one]; abel
  intro a b
  rw [e, Matrix.neg_apply, norm_neg]
  exact small_mul hi h a b
end dets
end ArtinGaloisProofs.SchurConjugationElimination
