import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)

variable {k : Type} [Field k] [NumberField k]

theorem Km_le_integralGL {w : Pl k} {N m : ℕ} : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem conj_mem_congruenceSubgroup {w : Pl k} {N m : ℕ} {a g : GLv (Fin N) w} (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) :
    a * g * a⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := by
  suffices UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m).comap (MulAut.conj a).toMonoidHom from this hg
  refine (Subgroup.closure_le _).2 fun x hx => Subgroup.subset_closure ?_
  refine ⟨mul_mem (mul_mem ha hx.1) (inv_mem ha), ?_⟩
  have e : (a * x * a⁻¹).val - 1 = a.val * (x.val - 1) * a⁻¹.val := by
    simp [mul_sub, sub_mul]
  intro i j
  show ‖((a * x * a⁻¹).val - 1) i j‖ ≤ _
  rw [e, Matrix.mul_apply]
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 ha
  have hq : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (le_trans zero_le_two (SymplecticTransfer.two_le_residueCard₃ w))) m
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hq fun r _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (h2 r j)).trans ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hq fun s _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h1 i s)).trans (hx.2 s r)

variable {w : Pl k} {N : ℕ}

theorem diag_inv {b : GLv (Fin N) w} (hb : b.val.BlockTriangular id) :
    b⁻¹.val.BlockTriangular id ∧ ∀ j, b⁻¹.val j j * b.val j j = 1 := by
  haveI : Invertible b.val := b.invertible
  have hi : b⁻¹.val.BlockTriangular id := by
    have := Matrix.blockTriangular_inv_of_blockTriangular hb
    rwa [Matrix.coe_units_inv]
  refine ⟨hi, fun j => ?_⟩
  have h := congrFun (congrFun b.inv_mul j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at h
  · exact h
  · intro r _ hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [hi hlt, zero_mul]
    · rw [hb hgt, mul_zero]
  · simp

theorem uniformiserDiagonal_val (i : ℕ) : (UnitaryTraceFormula.tk w N i).val = Matrix.diagonal (fun j => if j.val < i then ((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w) else 1) := by
  show Matrix.diagonal _ = _
  congr 1
  funext j
  by_cases h : j.val < i <;> simp [h]

theorem uniformiserDiagonal_inv_val (i : ℕ) : (UnitaryTraceFormula.tk w N i)⁻¹.val =
    Matrix.diagonal (fun j => if j.val < i then (((SymplecticTransfer.unif w)⁻¹ : (Fv k w)ˣ) : Fv k w) else 1) := by
  show Matrix.diagonal _ = _
  congr 1
  funext j
  by_cases h : j.val < i <;> simp [h]

theorem upper_coset {i : ℕ} (hi : i ≤ N) {b : GLv (Fin N) w} (hb : b.val.BlockTriangular id)
    {x y : GLv (Fin N) w} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N))
    (e : b = x * (UnitaryTraceFormula.tk w N i)⁻¹ * y) :
    (∀ j, ‖b.val j j‖ = 1 ∨ ‖b.val j j‖ = SymplecticTransfer.qv w) ∧
    (Finset.univ.filter fun j => ‖b.val j j‖ = SymplecticTransfer.qv w).card = i ∧
    ((∀ j : Fin N, j.val < i → ‖b.val j j‖ = SymplecticTransfer.qv w) → UnitaryTraceFormula.tk w N i * b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) := by
  have hq : (2 : ℝ) ≤ SymplecticTransfer.qv w := SymplecticTransfer.two_le_residueCard₃ w
  have hu : ‖((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w)‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w
  have hu' : ‖(((SymplecticTransfer.unif w)⁻¹ : (Fv k w)ˣ) : Fv k w)‖ = SymplecticTransfer.qv w := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_inv]
  obtain ⟨x1, x2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  obtain ⟨y1, y2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hy
  have hb1 : ∀ r s, ‖b.val r s‖ ≤ SymplecticTransfer.qv w := by
    intro r s
    rw [e, Units.val_mul, Units.val_mul, uniformiserDiagonal_inv_val, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun c _ => ?_
    rw [norm_mul, Matrix.mul_diagonal, norm_mul]
    refine (mul_le_of_le_one_right (by positivity) (y1 c s)).trans ((mul_le_of_le_one_left (norm_nonneg _) (x1 r c)).trans ?_)
    split
    · rw [hu']
    · rw [norm_one]; linarith
  have hb2 : ∀ r s, ‖b⁻¹.val r s‖ ≤ 1 := by
    intro r s
    rw [e, mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, uniformiserDiagonal_val, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun c _ => ?_
    rw [norm_mul, Matrix.mul_diagonal, norm_mul]
    refine mul_le_one₀ (mul_le_one₀ (y2 r c) (norm_nonneg _) ?_) (norm_nonneg _) (x2 c s)
    split
    · rw [hu]; exact inv_le_one_of_one_le₀ (by linarith)
    · rw [norm_one]
  obtain ⟨hbi, hd⟩ := diag_inv hb
  have hdn : ∀ j, ‖b⁻¹.val j j‖ * ‖b.val j j‖ = 1 := fun j => by rw [← norm_mul, hd, norm_one]
  have hne : ∀ j, b.val j j ≠ 0 := fun j h => by simpa [h] using hd j
  have hor : ∀ j, ‖b.val j j‖ = 1 ∨ ‖b.val j j‖ = SymplecticTransfer.qv w := by
    intro j
    obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow (hne j)
    have h1 : (1 : ℝ) ≤ ‖b.val j j‖ := by
      calc (1 : ℝ) = ‖b⁻¹.val j j‖ * ‖b.val j j‖ := (hdn j).symm
        _ ≤ 1 * ‖b.val j j‖ := mul_le_mul_of_nonneg_right (hb2 j j) (norm_nonneg _)
        _ = _ := one_mul _
    have hq1 : (1 : ℝ) < SymplecticTransfer.qv w := by linarith
    have h2 := hb1 j j
    rw [hm] at h1 h2 ⊢
    have m0 : 0 ≤ m := (one_le_zpow_iff_right₀ hq1).1 h1
    have m1 : m ≤ 1 := (zpow_le_zpow_iff_right₀ hq1).1 (h2.trans (zpow_one _).symm.le)
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact Or.inl (zpow_zero _)
    · exact Or.inr (zpow_one _)
  have hdet : ∏ j, ‖b.val j j‖ = SymplecticTransfer.qv w ^ i := by
    rw [← norm_prod, ← Matrix.det_of_isUpperTriangular hb, e, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
      norm_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hx, SymplecticTransfer.norm_det_integralGLSubgroup hy, uniformiserDiagonal_inv_val, Matrix.det_diagonal, norm_prod, one_mul, mul_one]
    rw [Finset.prod_congr rfl fun j _ => show ‖if (j : Fin N).val < i then (((SymplecticTransfer.unif w)⁻¹ : (Fv k w)ˣ) : Fv k w) else 1‖ =
      if j.val < i then SymplecticTransfer.qv w else 1 by split <;> first | exact hu' | exact norm_one]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fin.card_filter_val_lt, min_eq_right hi]
  have hcard : (Finset.univ.filter fun j => ‖b.val j j‖ = SymplecticTransfer.qv w).card = i := by
    have : ∏ j, ‖b.val j j‖ = SymplecticTransfer.qv w ^ (Finset.univ.filter fun j => ‖b.val j j‖ = SymplecticTransfer.qv w).card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      split
      · assumption
      · exact (hor j).resolve_right (by assumption)
    rw [hdet] at this
    exact (pow_right_injective₀ (by linarith) (by linarith) this).symm
  refine ⟨hor, hcard, fun hfirst => SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨?_, ?_⟩⟩
  · have hset : (Finset.univ.filter fun j : Fin N => j.val < i) = Finset.univ.filter fun j => ‖b.val j j‖ = SymplecticTransfer.qv w := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hfirst j hj
      · rw [hcard, Fin.card_filter_val_lt, min_eq_right hi]
    have hge : ∀ j : Fin N, i ≤ j.val → ‖b.val j j‖ = 1 := fun j hj =>
      (hor j).resolve_right fun h => by
        have : j ∈ Finset.univ.filter fun j : Fin N => j.val < i := hset ▸ by simp [h]
        simp at this; omega
    have hlow : ∀ (s : ℕ) (r c : Fin N), c.val = s → i ≤ r.val → ‖b.val r c‖ ≤ 1 := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro r c hc hr
        rcases lt_trichotomy r c with hlt | heq | hgt
        · have h := congrFun (congrFun b.mul_inv r) c
          rw [Matrix.mul_apply, Matrix.one_apply_ne hlt.ne, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
          have hic : ‖b⁻¹.val c c‖ = 1 := by
            have := hdn c
            rwa [hge c (le_trans hr (le_of_lt (Fin.lt_def.1 hlt))), mul_one] at this
          calc ‖b.val r c‖ = ‖b.val r c * b⁻¹.val c c‖ := by rw [norm_mul, hic, mul_one]
            _ = ‖∑ j ∈ Finset.univ.erase c, b.val r j * b⁻¹.val j c‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
            _ ≤ 1 := by
              refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j hj => ?_
              rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hjc | hjc
              · rw [norm_mul]
                exact mul_le_one₀ (ih j.val (hc ▸ Fin.lt_def.1 hjc) r j rfl hr) (norm_nonneg _) (hb2 _ _)
              · rw [hbi hjc, mul_zero, norm_zero]; exact zero_le_one
        · subst heq; rw [hge r hr]
        · rw [hb hgt, norm_zero]; exact zero_le_one
    intro r s
    rw [Units.val_mul, uniformiserDiagonal_val, Matrix.diagonal_mul, norm_mul]
    split
    · rw [hu, inv_mul_le_iff₀ (by linarith), mul_one]
      exact hb1 r s
    · rw [norm_one, one_mul]
      exact hlow s.val r s rfl (by omega)
  · rw [Units.val_mul, Matrix.det_mul, norm_mul, uniformiserDiagonal_val, Matrix.det_diagonal, norm_prod,
      Matrix.det_of_isUpperTriangular hb, norm_prod, hdet,
      Finset.prod_congr rfl fun j _ => show ‖if (j : Fin N).val < i then ((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w) else 1‖ =
        if j.val < i then (SymplecticTransfer.qv w)⁻¹ else 1 by split <;> first | exact hu | exact norm_one]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fin.card_filter_val_lt, min_eq_right hi, ← mul_pow,
      inv_mul_cancel₀ (by linarith), one_pow]

end ArtinAllFieldsProofs.ResidualEigenfunction
