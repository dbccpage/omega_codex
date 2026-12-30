import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BruhatCellMinorBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {K : Type} [NormedField K] {n : ℕ}

def IsUpperTriangularWithDiagonal₂ (b : GL (Fin n) K) (t : Fin n → Kˣ) : Prop := ∀ a c : Fin n, c ≤ a → b.val a c = if a = c then (t a).val else 0

theorem Tg_uni_mul_dg (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) : IsUpperTriangularWithDiagonal₂ (y * dg t) t := by
  intro a c h
  have : (y * dg t).val a c = y.val a c * (t c).val := by
    simp [dg, Units.val_mul, Matrix.mul_diagonal]
  rw [this, hy a c h]
  split_ifs with e
  · subst e; simp
  · simp

theorem det_eq_prod_of_Tg (b : GL (Fin n) K) (t : Fin n → Kˣ) (hb : IsUpperTriangularWithDiagonal₂ b t) : b.val.det = ∏ a, (t a).val := by
  rw [Matrix.det_of_upperTriangular]
  · exact Finset.prod_congr rfl fun a _ => by rw [hb a a le_rfl, if_pos rfl]
  · intro a c h
    have h' : c < a := h
    rw [hb a c h'.le, if_neg h'.ne']

theorem mn_mul_left_of_Tg (b g : GL (Fin n) K) (t : Fin n → Kˣ) (hb : IsUpperTriangularWithDiagonal₂ b t) (i : Fin n) (s : Fin i → Fin n) :
    mn (b * g) i s = (∏ a : Fin i, (t ⟨n - i + a, by omega⟩).val) * mn g i s := by
  unfold mn
  set r : Fin i → Fin n := fun a : Fin i => ⟨n - i + a, by omega⟩ with hr
  have e : (b * g).val.submatrix r s = b.val.submatrix r r * g.val.submatrix r s := by
    ext a c
    simp only [Units.val_mul, submatrix_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective r ?_ _ _ ?_ fun _ => rfl
    · intro x y h
      have := congrArg Fin.val h
      simp only [hr] at this
      exact Fin.ext (by omega)
    · intro j hj
      have hlt : j.val < n - i := by
        by_contra hc
        exact hj ⟨⟨j.val - (n - i), by omega⟩, Fin.ext (by simp only [hr]; omega)⟩
      have h1 : j < r a := by
        rw [Fin.lt_def]; simp only [hr]; omega
      rw [hb _ _ h1.le, if_neg h1.ne', zero_mul]
  rw [e, Matrix.det_mul, Matrix.det_of_upperTriangular]
  · congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [submatrix_apply, hb _ _ le_rfl, if_pos rfl]
  · intro a c h
    have h' : c < a := h
    have h1 : r c < r a := by
      rw [Fin.lt_def]; simp only [hr]; have := Fin.lt_def.1 h'; omega
    rw [submatrix_apply, hb _ _ h1.le, if_neg h1.ne']

theorem mn_mul_right_of_Tg (b g : GL (Fin n) K) (t : Fin n → Kˣ) (hb : IsUpperTriangularWithDiagonal₂ b t) (i : Fin n) :
    mn (g * b) i (Fin.castLE i.2.le) = mn g i (Fin.castLE i.2.le) * ∏ a : Fin i, (t (Fin.castLE i.2.le a)).val := by
  unfold mn
  set r : Fin i → Fin n := fun a : Fin i => ⟨n - i + a, by omega⟩ with hr
  set c : Fin i → Fin n := Fin.castLE i.2.le with hc
  have e : (g * b).val.submatrix r c = g.val.submatrix r c * b.val.submatrix c c := by
    ext a x
    simp only [Units.val_mul, submatrix_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective c (Fin.castLE_injective _) _ _ ?_ fun _ => rfl
    intro j hj
    have hlt : i.val ≤ j.val := by
      by_contra hh
      exact hj ⟨⟨j.val, by omega⟩, Fin.ext (by simp [hc])⟩
    have h1 : c x < j := by
      rw [Fin.lt_def]; simp only [hc, Fin.val_castLE]; omega
    rw [hb _ _ h1.le, if_neg h1.ne', mul_zero]
  rw [e, Matrix.det_mul, Matrix.det_of_upperTriangular (M := b.val.submatrix c c)]
  · congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [submatrix_apply, hb _ _ le_rfl, if_pos rfl]
  · intro a x h
    have h' : x < a := h
    have h1 : c x < c a := by
      rw [Fin.lt_def]; simp only [hc, Fin.val_castLE]; exact Fin.lt_def.1 h'
    rw [submatrix_apply, hb _ _ h1.le, if_neg h1.ne']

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

theorem exists_bn (g : GL (Fin n) K) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) this, le_trans (le_add_of_nonneg_left (norm_nonneg _)) this⟩

theorem continuous_bt₂ : Continuous (bt : GL (Fin n) K → ℝ) := by
  unfold bt mn
  refine continuous_finsetProd _ fun i _ => ?_
  refine Continuous.norm (Continuous.matrix_det ?_)
  exact Continuous.matrix_submatrix Units.continuous_val _ _

end
end GeneralLinearForms.GodementJacquet.BruhatCellMinorBound
