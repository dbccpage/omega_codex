import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.ConvolutionPointwise
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.SmoothExtension

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem up_cs (h : GL (Fin n) 𝕜) (g : GL (Fin (n + 1)) 𝕜) (a : Fin n) (c : Fin (n + 1)) : (up (Nat.le_succ n) h * g).val a.castSucc c = ∑ d, h.val a d * g.val d.castSucc c := by
  have e : ∀ d : Fin n, ((inc 𝕜 (n + 1) n)ᵀ * g.val) d c = g.val d.castSucc c := by
    intro d
    rw [Matrix.mul_apply, Finset.sum_eq_single d.castSucc]
    · simp [inc]
    · intro b _ hb
      have : ¬ b.val = d.val := fun e => hb (Fin.ext e)
      simp [inc, this]
    · simp
  rw [Units.val_mul, BigCellCoordinateEquivariance.up_val, add_mul, one_mul, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_assoc, BigCellCoordinateEquivariance.inc_l, Matrix.mul_apply]
  simp only [e, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem up_last (h : GL (Fin n) 𝕜) (g : GL (Fin (n + 1)) 𝕜) (c : Fin (n + 1)) : (up (Nat.le_succ n) h * g).val (Fin.last n) c = g.val (Fin.last n) c := by
  rw [Units.val_mul, BigCellCoordinateEquivariance.up_val, add_mul, one_mul, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_assoc, BigCellCoordinateEquivariance.inc_l0, add_zero]

theorem lastRowCoordinate_upperBlock_mul (h : GL (Fin n) 𝕜) (g : GL (Fin (n + 1)) 𝕜) : cx (up (Nat.le_succ n) h * g) = cx g := by
  funext j; simp only [cx, up_last]

theorem chh_up_mul (h : GL (Fin n) 𝕜) (g : GL (Fin (n + 1)) 𝕜) (h0 : g.val (Fin.last n) 0 ≠ 0) : chh (up (Nat.le_succ n) h * g) = h * chh g := by
  have h1 : (up (Nat.le_succ n) h * g).val (Fin.last n) 0 ≠ 0 := by rw [up_last]; exact h0
  ext a b
  rw [(CellCoordinates.main JacquetUnipotentRow.main 𝕜 n _ h1).1, lastRowCoordinate_upperBlock_mul, up_cs, up_cs, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(CellCoordinates.main JacquetUnipotentRow.main 𝕜 n _ h0).1]
  ring

theorem key {M : List CharacterEntry} {f : GL (Fin (n + 1)) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries M) (o : GL (Fin (n + 1)) 𝕜) (h0 : o.val (Fin.last n) 0 ≠ 0) (h : GL (Fin n) 𝕜) :
    f (up (Nat.le_succ n) (h * (chh o)⁻¹) * o) = ch (M.getD n 0) (Units.mk0 _ h0) * mp (o.val (Fin.last n) 0) (-(n : ℂ) / 2) * f (up (Nat.le_succ n) h * sg (n + 1) * ur (cx o)) := by
  have h1 : (up (Nat.le_succ n) (h * (chh o)⁻¹) * o).val (Fin.last n) 0 ≠ 0 := by rw [up_last]; exact h0
  rw [UniquenessOpenCellFormula.induced_apply_eq_bruhat_decomposition hf _ h1, chh_up_mul _ _ h0, lastRowCoordinate_upperBlock_mul, inv_mul_cancel_right]
  have e2 : Units.mk0 _ h1 = Units.mk0 _ h0 := Units.ext (up_last _ _ _)
  rw [e2, up_last]

theorem exists_entry_bound_gl {m : ℕ} (g : GL (Fin m) 𝕜) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, max ‖g.val a b‖ ‖g.inv a b‖, fun a b => ?_⟩
  have h1 : max ‖g.val a b‖ ‖g.inv a b‖ ≤ ∑ b, max ‖g.val a b‖ ‖g.inv a b‖ :=
    Finset.single_le_sum (f := fun b => max ‖g.val a b‖ ‖g.inv a b‖) (fun _ _ => le_max_of_le_left (norm_nonneg _)) (Finset.mem_univ b)
  have h2 : ∑ b, max ‖g.val a b‖ ‖g.inv a b‖ ≤ ∑ a, ∑ b, max ‖g.val a b‖ ‖g.inv a b‖ :=
    Finset.single_le_sum (f := fun a => ∑ b, max ‖g.val a b‖ ‖g.inv a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_of_le_left (norm_nonneg _)) (Finset.mem_univ a)
  exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩

theorem pt (k2 : St_k2) (x : Fin n → 𝕜) : ∃ o : GL (Fin (n + 1)) 𝕜, IsUnitaryGL o ∧ o.val (Fin.last n) 0 ≠ 0 ∧ cx o = x := by
  obtain ⟨C, hC⟩ := exists_entry_bound_gl (up (Nat.le_succ n) 1 * sg (n + 1) * ur x : GL (Fin (n + 1)) 𝕜)
  obtain ⟨y, t, o, hy, ho, e, -⟩ := (k2 𝕜 (n + 1)).2.2 _ C hC
  obtain ⟨c1, c2, -⟩ := BigCellCoordinateEquivariance.main JacquetUnipotentRow.main (CellCoordinates.main JacquetUnipotentRow.main) 𝕜 n 1 x
  have h0 : o.val (Fin.last n) 0 ≠ 0 := by
    intro h
    rw [e, CellSectionSmoothness.last_row y t o hy, h, mul_zero] at c1
    exact zero_ne_one c1
  refine ⟨o, ho, h0, ?_⟩
  rw [← ((CellCoordinates.main JacquetUnipotentRow.main 𝕜 n o h0).2.2.1 y t hy).2.1, ← e, c2]

theorem norm_sq_mul_normWeight_eq_one_of_unitary {o : GL (Fin (n + 1)) 𝕜} (ho : IsUnitaryGL o) (h0 : o.val (Fin.last n) 0 ≠ 0) : ‖o.val (Fin.last n) 0‖ ^ 2 * nx (cx o) = 1 := by
  have e : (∑ k, ‖o.val (Fin.last n) k‖ ^ 2 : ℝ) = 1 := by
    have := congrFun (congrFun ho (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply] at this
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq, RCLike.star_def, RCLike.mul_conj] at this
    exact_mod_cast this
  rw [Fin.sum_univ_succ] at e
  rw [← e, nx, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cx, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))]

end GeneralLinearForms.Proofs₂.JacquetRestrictionBound
