import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelVectorSection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

section pure
variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

def tv (i j : Fin n) (h : i ≠ j) (x : R) : GL (Fin n) R :=
  ⟨transvection i j x, transvection i j (-x),
    by rw [transvection_mul_transvection_same (h := h), add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same (h := h), neg_add_cancel, transvection_zero]⟩

theorem transvection_unipotent_of_lt (i j : Fin n) (h : i < j) (x : R) : Uni (tv i j h.ne x) := by
  intro a b hab
  have e : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact absurd h (not_lt.2 hab)
  show transvection i j x a b = _
  rw [transvection, Matrix.add_apply, single_apply, one_apply, if_neg e, add_zero]

theorem diagonal_units_one (M : ReductionTheory.MatApi R n) : dg (1 : Fin n → Rˣ) = 1 := by
  have h := M.dg.1 1 1
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem diagonal_inv_eq_inv_diagonal (M : ReductionTheory.MatApi R n) (t : Fin n → Rˣ) : dg t⁻¹ = (dg t)⁻¹ := by
  have h := M.dg.1 t t⁻¹
  rw [mul_inv_cancel, diagonal_units_one M] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem uni_one (M : ReductionTheory.MatApi R n) : Uni (1 : GL (Fin n) R) := ((M.z0 1).2.1).2 (M.zs 0).1

theorem uni_mul (M : ReductionTheory.MatApi R n) {g h : GL (Fin n) R} (hg : Uni g) (hh : Uni h) : Uni (g * h) :=
  ((M.z0 _).2.1).2 ((M.zs 0).2.1 g h (((M.z0 _).2.1).1 hg) (((M.z0 _).2.1).1 hh))

theorem unipotent_diagonal_mul_mul_inv (M : ReductionTheory.MatApi R n) (t : Fin n → Rˣ) {y : GL (Fin n) R} (hy : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  have h := M.dg.2.2.2 0 t⁻¹ y (((M.z0 _).2.1).1 hy)
  rw [diagonal_inv_eq_inv_diagonal M, inv_inv] at h
  exact ((M.z0 _).2.1).2 h

theorem scalar_one_spinor (T : SpinorGroup.LeviEmbeddingProperties R n) : (blockScalarDiagonal (2 ^ n) (1 : Rˣ) : SpinorGL R n) = 1 := by
  have h := ((T.mem false 1 1).2.2.2.2) 1
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem pp_fst_one_one_eq_nn (T : SpinorGroup.LeviEmbeddingProperties R n) (x : RadicalRoot d n → R) : pp ((x, 1, 1) : ParabolicCoordinates d n R) = nn x := by
  show nn x * blockScalarDiagonal (2 ^ n) 1 * lv 1 = _
  rw [scalar_one_spinor T, T.mul.1, mul_one, mul_one]

theorem pp_zero_eq_dia_mul_lv (_T : SpinorGroup.LeviEmbeddingProperties R n) (N : SpinorGroup.UnipotentElementProperties R n d) (z : Rˣ) (u : GL (Fin n) R) : pp ((0, z, u) : ParabolicCoordinates d n R) = blockScalarDiagonal (2 ^ n) z * lv u := by
  show nn 0 * blockScalarDiagonal (2 ^ n) z * lv u = _
  rw [N.mul.1, one_mul]

theorem ro_false_true_eq_lv_tv (T : SpinorGroup.LeviEmbeddingProperties R n) (O : SpinorGroup.Rot R n d) (i j : Fin n) (h : i < j) (y : R) :
    ro (i, false) (some (j, true)) y = lv (tv i j h.ne y) := by
  apply Units.ext
  rw [(O.val (i, false) (some (j, true)) y (show j ≠ i from h.ne')).1, T.el (tv i j h.ne y) i j y h.ne rfl]
  rfl

theorem exists_ro_false_false_eq_nn (O : SpinorGroup.Rot R n d) (i j : Fin n) (h : i ≠ j) (y : R) :
    ∃ x : RadicalRoot d n → R, ro (i, false) (some (j, false)) y = nn x := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · refine ⟨Pi.single ⟨(i, j), .inl h1⟩ y, ?_⟩
    rw [(O.nn ⟨(i, j), .inl h1⟩ y).1, if_neg h]
  · refine ⟨Pi.single ⟨(j, i), .inl h1⟩ (-y), ?_⟩
    rw [(O.nn ⟨(j, i), .inl h1⟩ (-y)).1, if_neg h.symm, O.swap (i, false) (j, false) y h.symm]

theorem exists_rootElement_eq_parabolic (T : SpinorGroup.LeviEmbeddingProperties R n) (N : SpinorGroup.UnipotentElementProperties R n d) (O : SpinorGroup.Rot R n d) (W : SpinorGroup.St_wall) (M : ReductionTheory.MatApi R n)
    (a : Fin n × Bool) (b : Option (Fin n × Bool)) (y : R) (h : IsPositiveRoot d 0 a b) :
    ∃ (x : RadicalRoot d n → R) (u : GL (Fin n) R), Uni u ∧ ro a b y = pp ((x, 1, u) : ParabolicCoordinates d n R) := by
  obtain ⟨i, s⟩ := a
  rcases (W n d).2.2.1 (i, s) b h with ⟨h1, h2⟩ | ⟨h1, j, hj, rfl⟩
  · obtain rfl : s = false := h1
    rcases b with _ | ⟨j, s'⟩
    · have hd : d = true := h.1
      refine ⟨Pi.single ⟨(i, i), .inr ⟨rfl, hd⟩⟩ y, 1, uni_one M, ?_⟩
      rw [pp_fst_one_one_eq_nn T, (O.nn ⟨(i, i), .inr ⟨rfl, hd⟩⟩ y).1, if_pos rfl]
    · have hji : j ≠ i := h.1
      cases s'
      · obtain ⟨x, hx⟩ := exists_ro_false_false_eq_nn O i j hji.symm y
        exact ⟨x, 1, uni_one M, by rw [pp_fst_one_one_eq_nn T, hx]⟩
      · have hij : i < j := h2 (j, true) rfl rfl
        exact ⟨0, _, transvection_unipotent_of_lt i j hij y, by rw [pp_zero_eq_dia_mul_lv T N, scalar_one_spinor T, one_mul, ro_false_true_eq_lv_tv T O i j hij]⟩
  · obtain rfl : s = true := h1
    refine ⟨0, _, transvection_unipotent_of_lt j i hj (-y), ?_⟩
    rw [pp_zero_eq_dia_mul_lv T N, scalar_one_spinor T, one_mul, O.swap (i, true) (j, false) y hj.ne, ro_false_true_eq_lv_tv T O j i hj]
end pure

end GeneralLinearForms.Proofs₂.BorelVectorSection
