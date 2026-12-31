import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition

open Complex Matrix Polynomial
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
variable {d : ℕ}

theorem roots_conj {V : Matrix (Fin d) (Fin d) ℂ} (h : Vᴴ * V = 1) (l : Fin d → ℂ) : (V * diagonal l * Vᴴ).charpoly.roots = Finset.univ.val.map l := by
  rw [charpoly_mul_comm, ← mul_assoc, h, one_mul, charpoly_diagonal, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map l), Multiset.map_map]
  rfl

theorem uni_diag (U : unitaryGroup (Fin d) ℂ) : ∃ (V : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ U.val = V * diagonal l * Vᴴ := by
  obtain ⟨U, h1, h2⟩ := U
  rw [star_eq_conjTranspose] at h1 h2
  have inf : (Set.range fun t : Set.Ioo (0 : ℝ) 1 => (⟨t, √(1 - t ^ 2)⟩ : ℂ)).Infinite :=
    have := (Set.Ioo_infinite (zero_lt_one' ℝ)).to_subtype
    Set.infinite_range_of_injective fun s t h => Subtype.ext (congrArg re h)
  obtain ⟨c, ⟨t, ht⟩, hc⟩ := inf.exists_notMem_finite U.finite_spectrum
  have c1 : star c * c = 1 := by
    have : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [t.2.1, t.2.2]
    rw [star_def, mul_comm, mul_conj, ← ht, normSq_mk, Real.mul_self_sqrt this]
    push_cast; ring
  obtain ⟨M, hM⟩ := (spectrum.notMem_iff.1 hc).exists_left_inv
  rw [Algebra.algebraMap_eq_smul_one] at hM
  have hM' := congrArg conjTranspose (mul_eq_one_comm.1 hM)
  rw [conjTranspose_mul, conjTranspose_one] at hM'
  have e : (c • 1 - U)ᴴ * (I • (c • 1 + U)) = I • (star c • U - c • Uᴴ) := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, sub_mul, mul_add, smul_mul, one_mul, mul_one, h1, smul_sub, smul_smul, mul_comm c, c1, one_smul]
    module
  obtain ⟨V, l, v1, v2, hV⟩ := herm_diag (A := Mᴴ * (I • (star c • U - c • Uᴴ)) * M) (by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_sub, star_star, mul_assoc]
    congr 2
    simp only [star_def, conj_I]
    module)
  have k : diagonal l * (c • 1 - Vᴴ * U * V) = I • (c • 1 + Vᴴ * U * V) := by
    have a : V * diagonal l * Vᴴ * (c • 1 - U) = I • (c • 1 + U) := by
      rw [← hV, mul_assoc, hM, mul_one, ← e, ← mul_assoc, hM', one_mul]
    have b := congrArg (fun X => Vᴴ * X * V) a
    simp only [← mul_assoc, v1, one_mul, Matrix.mul_smul, smul_mul, mul_sub, sub_mul, mul_add, add_mul, mul_one] at b ⊢
    rwa [mul_assoc (diagonal l) Vᴴ V, v1, mul_one] at b
  have c0 : c ≠ 0 := right_ne_zero_of_mul_eq_one c1
  refine ⟨V, fun a => (Vᴴ * U * V) a a, v1, v2, ?_⟩
  have : Vᴴ * U * V = diagonal fun a => (Vᴴ * U * V) a a := by
    ext a b
    by_cases ab : a = b
    · rw [ab, diagonal_apply_eq]
    have x := congrFun (congrFun k a) b
    have y := congrFun (congrFun k a) a
    simp only [diagonal_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne ab, smul_eq_mul] at x y
    rw [diagonal_apply_ne _ ab]
    refine mul_left_cancel₀ (mul_ne_zero c0 I_ne_zero) ?_
    linear_combination (-(1 / 2) * (c - (Vᴴ * U * V) a a)) * x - (1 / 2) * (Vᴴ * U * V) a b * y
  rw [← this]
  simp only [← mul_assoc, v2, one_mul]
  rw [mul_assoc, v2, mul_one]

theorem uni_conj (U U' : unitaryGroup (Fin d) ℂ) (h : U.val.charpoly.roots = U'.val.charpoly.roots) : ∃ W, U' = W * U * W⁻¹ := by
  obtain ⟨V, l, v1, v2, e⟩ := uni_diag U
  obtain ⟨V', l', v1', v2', e'⟩ := uni_diag U'
  rw [e, e', roots_conj v1, roots_conj v1'] at h
  have c : ∀ z, Fintype.card {a // l a = z} = Fintype.card {a // l' a = z} := fun z => by
    have := congrArg (Multiset.count z) h
    simpa only [Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val, eq_comm (a := z)] using this
  let σ := Equiv.ofFiberEquiv fun z => Fintype.equivOfCardEq (c z)
  have hσ : diagonal l = (diagonal l').submatrix σ σ := by
    rw [submatrix_diagonal_equiv]; exact congrArg _ (funext fun a => (Equiv.ofFiberEquiv_map _ a).symm)
  have p2 : V'.submatrix id σ * (V'.submatrix id σ)ᴴ = 1 := by rw [conjTranspose_submatrix, submatrix_mul_equiv, v2', submatrix_id_id]
  refine ⟨⟨V'.submatrix id σ * Vᴴ, mem_unitaryGroup_iff.2 ?_⟩, Subtype.ext ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc Vᴴ, v1, one_mul, p2]
  · show U'.val = V'.submatrix id σ * Vᴴ * U.val * (V'.submatrix id σ * Vᴴ)ᴴ
    rw [e, e', conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [mul_assoc]
    rw [← mul_assoc Vᴴ V, ← mul_assoc Vᴴ V, v1, one_mul, one_mul, hσ, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

theorem lift_roots {s m : ℕ} {n : Fin s → ℕ} (r : Param (UnitaryGroupProduct n) m) {U U' : UnitaryGroupProduct n} (h : ∀ i, (U i).val.charpoly.roots = (U' i).val.charpoly.roots) :
    (r U).val.charpoly.roots = (r U').val.charpoly.roots := by
  choose W hW using fun i => uni_conj _ _ (h i)
  rw [show U' = W * U * W⁻¹ from funext hW, map_mul r (W * U), Submonoid.coe_mul, charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]

theorem uni_pow (U : unitaryGroup (Fin d) ℂ) (j : ℕ) : (U.val.charpoly.roots.map (· ^ j)).sum = (U ^ j).val.trace := by
  obtain ⟨V, l, v1, v2, e⟩ := uni_diag U
  have : (U ^ j).val = V * diagonal l ^ j * Vᴴ := by
    induction j with
    | zero => simp [v2]
    | succ j ih =>
      rw [pow_succ, Submonoid.coe_mul, ih, e, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc Vᴴ V, v1, one_mul]
  rw [this, trace_mul_comm, ← mul_assoc, v1, one_mul, diagonal_pow, trace_diagonal, e, roots_conj v1, Multiset.map_map]
  rfl

theorem uni_ex (a : Multiset ℂ) (h : a.card = d) (h1 : ∀ z ∈ a, ‖z‖ = 1) : ∃ U : unitaryGroup (Fin d) ℂ, U.val.charpoly.roots = a := by
  induction a using Quotient.inductionOn with | h l => ?_
  obtain rfl : l.length = d := h
  refine ⟨⟨diagonal l.get, mem_unitaryGroup_iff.2 ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    simp only [Pi.star_apply, star_def, mul_conj, normSq_eq_norm_sq, h1 (l.get i) (List.get_mem l i)]
    simp
  · have := roots_conj (V := 1) (by simp) l.get
    simp only [one_mul, conjTranspose_one, mul_one] at this
    rw [this, Fin.univ_val_map, List.ofFn_get]
    rfl

theorem uni_card (U : unitaryGroup (Fin d) ℂ) : U.val.charpoly.roots.card = d := by
  obtain ⟨V, l, v1, -, e⟩ := uni_diag U
  simp [e, roots_conj v1]

end GeneralLinearForms.LanglandsGroupStatements
