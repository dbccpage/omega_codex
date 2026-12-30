import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.GluingDecompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.MatrixNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation (archComponent_decomposition_element archComponent_wb_mul_uni_mul_jE)
open GeneralLinearForms.GodementJacquet.AdelicHeight (row_le op_le)

section
variable {R : Type} [CommRing R] {i l : ℕ}
theorem t_blocks (t : Matrix (Fin (i + l)) (Fin (i + l)) R) : t = reindex (eC i l) (eC i l) (fromBlocks (t.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl)) (t.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr))
    (t.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)) (t.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr))) := by
  ext r s
  obtain ⟨r, rfl⟩ := (eC i l).surjective r
  obtain ⟨s, rfl⟩ := (eC i l).surjective s
  rcases r with r | r <;> rcases s with s | s <;> simp
theorem blockWeyl_mul_unipotent_mul_eq_fromBlocks (x : Blk (i + l) l → R) (t : GL (Fin (i + l)) R) : (wb i l * uni x * t : GL (Fin (i + l)) R).val = reindex finSumFinEquiv (eC i l)
    (fromBlocks (t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)) (t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr))
      (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) + xm x * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl))
      (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm x * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr))) := by
  rw [Units.val_mul, Units.val_mul, blockWeyl_val, unipotent_val_eq_reindex_swap_fromBlocks]
  nth_rewrite 1 [t_blocks t.val]
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp
theorem s21 (t : Matrix (Fin (i + l)) (Fin (i + l)) R) : t.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) = (t - 1).submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) := by
  ext r s; simp [Matrix.one_apply]
theorem s12 (t : Matrix (Fin (i + l)) (Fin (i + l)) R) : t.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) = (t - 1).submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) := by
  ext r s; simp [Matrix.one_apply]
theorem s22 (t : Matrix (Fin (i + l)) (Fin (i + l)) R) : 1 - t.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr) = -(t - 1).submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr) := by
  ext r s; simp [Matrix.one_apply, (eC i l).injective.eq_iff]
theorem s11 (t : Matrix (Fin (i + l)) (Fin (i + l)) R) : t.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) = 1 + (t - 1).submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) := by
  ext r s; simp [Matrix.one_apply, (eC i l).injective.eq_iff]
theorem rel (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (x' x : Blk (i + l) l → R) (t : GL (Fin (i + l)) R) (h : uni u * bl a d * wb i l * uni x' = wb i l * uni x * t) :
    xm x = xm x * ((1 - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) + t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) * xm x') +
      (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) * xm x' - t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr)) := by
  have h0 := congrArg Units.val h
  rw [bigCell_val_eq_fromBlocks, blockWeyl_mul_unipotent_mul_eq_fromBlocks] at h0
  obtain ⟨_, _, h3, h4⟩ := fromBlocks_inj.1 ((reindex finSumFinEquiv (eC i l)).injective h0)
  rw [h3] at h4
  have : xm x * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) * xm x' + t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) * xm x' =
      t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm x * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr) := by
    rw [← h4, Matrix.add_mul, add_comm]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
  have e : xm x * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) * xm x' = t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr) + xm x * t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr) - t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) * xm x' :=
    eq_sub_of_add_eq this
  rw [e]; abel
end

section
variable {E : Type} [SeminormedAddCommGroup E] {n : Type} [Fintype n] {m m' : Type} [Fintype m] [Fintype m']
theorem sub_le (A : Matrix n n E) (f : m → n) (g : m' → n) (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  refine op_le _ _ (norm_nonneg _) fun r => ?_
  refine le_trans ?_ (row_le A (f r))
  have : ∑ s, ‖A.submatrix f g r s‖ = ∑ s ∈ Finset.univ.map ⟨g, hg⟩, ‖A (f r) s‖ := by rw [Finset.sum_map]; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
end

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem inj_l : Function.Injective (eC i l ∘ Sum.inl) := (eC i l).injective.comp Sum.inl_injective
theorem inj_r : Function.Injective (eC i l ∘ Sum.inr) := (eC i l).injective.comp Sum.inr_injective

theorem bound_x (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ ε₀ R₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 ≤ R₁ ∧ ∀ (u : Blk (i + l) i → EE k) (a : GL (Fin i) (EE k)) (d : GL (Fin l) (EE k)) (x' x : Blk (i + l) l → EE k) (t : GL (Fin (i + l)) (EE k)),
    ‖t.val - 1‖ ≤ ε₀ → ‖xm x'‖ ≤ ρ → uni u * bl a d * wb i l * uni x' = wb i l * uni x * t → ∀ p, ‖x p‖ ≤ R₁ := by
  set c₁ := ‖(1 : Matrix (Fin l) (Fin l) (EE k))‖ with hc1
  have e0 : 0 < 1 / (2 * (1 + ρ)) := by positivity
  have e1 : 1 / (2 * (1 + ρ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨1 / (2 * (1 + ρ)), 2 * ((c₁ + 1) * ρ + 1), e0, e1, by positivity, fun u a d x' x t ht hx' h p => ?_⟩
  set ε₀ := 1 / (2 * (1 + ρ)) with hε
  have r := rel u a d x' x t h
  have b21 : ‖t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)‖ ≤ ε₀ := by
    rw [s21]; exact (sub_le _ _ _ inj_l).trans ht
  have b12 : ‖t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr)‖ ≤ ε₀ := by
    rw [s12]; exact (sub_le _ _ _ inj_r).trans ht
  have b22 : ‖1 - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)‖ ≤ ε₀ := by
    rw [s22, norm_neg]; exact (sub_le _ _ _ inj_r).trans ht
  have b11 : ‖t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl)‖ ≤ c₁ + ε₀ := by
    rw [s11]; exact (norm_add_le _ _).trans (add_le_add le_rfl ((sub_le _ _ _ inj_l).trans ht))
  have n1 : ‖(1 - t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inr)) + t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl) * xm x'‖ ≤ 1 / 2 := by
    refine (norm_add_le _ _).trans ?_
    have := Matrix.linfty_opNorm_mul (t.val.submatrix (eC i l ∘ Sum.inr) (eC i l ∘ Sum.inl)) (xm x')
    have h2 : ε₀ + ε₀ * ρ = 1 / 2 := by rw [hε]; field_simp
    calc _ ≤ ε₀ + ε₀ * ρ := add_le_add b22 (this.trans (mul_le_mul b21 hx' (norm_nonneg _) e0.le))
      _ = 1 / 2 := h2
  have n2 : ‖t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl) * xm x' - t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inr)‖ ≤ (c₁ + 1) * ρ + 1 := by
    refine (norm_sub_le _ _).trans ?_
    have := Matrix.linfty_opNorm_mul (t.val.submatrix (eC i l ∘ Sum.inl) (eC i l ∘ Sum.inl)) (xm x')
    have c0 : 0 ≤ c₁ := norm_nonneg _
    refine add_le_add (this.trans (mul_le_mul (b11.trans (by linarith)) hx' (norm_nonneg _) (by linarith))) (b12.trans (by linarith))
  have n3 : ‖xm x‖ ≤ ‖xm x‖ * (1 / 2) + ((c₁ + 1) * ρ + 1) := by
    nth_rewrite 1 [r]
    refine (norm_add_le _ _).trans (add_le_add ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left n1 (norm_nonneg _))) n2)
  have n4 : ‖xm x‖ ≤ 2 * ((c₁ + 1) * ρ + 1) := by linarith
  have hp : x p = xm x ⟨p.1.1.val, p.2.1⟩ ⟨p.1.2.val - l, by have := p.1.2.2; have := p.2.2; omega⟩ := by
    simp only [xm, of_apply]
    congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [val_eC_inl, val_eC_inr]
    have := p.2.2; omega
  rw [hp]
  refine le_trans ?_ ((row_le (xm x) ⟨p.1.1.val, p.2.1⟩).trans n4)
  exact Finset.single_le_sum (f := fun s => ‖xm x ⟨p.1.1.val, p.2.1⟩ s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

end GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
