import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistsOfForms

section gen
variable {A : Type} [CommRing A] {n : ℕ}

def sc : A →* Matrix (Fin 1) (Fin 1) A := (Matrix.scalar (Fin 1) : A →+* _).toMonoidHom

def dt : GL (Fin n) A →* GL (Fin 1) A := (Units.map sc).comp Matrix.GeneralLinearGroup.det

theorem dia_one_eq_units_map (t : Aˣ) : (blockScalarDiagonal 1 t : GL (Fin 1) A) = Units.map sc t := by
  ext i j; fin_cases i; fin_cases j; simp [blockScalarDiagonal, sc]

theorem dt_eq_dia_one_det (g : GL (Fin n) A) : dt g = blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det g) := by
  rw [dia_one_eq_units_map]; rfl

theorem gl_one_mul_comm₇ (x y : GL (Fin 1) A) : x * y = y * x := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]

theorem gl_one_eq_dia_det (x : GL (Fin 1) A) : x = blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det x) := by
  ext i j; fin_cases i; fin_cases j; simp [blockScalarDiagonal, Matrix.det_fin_one]

theorem det_uni {i : ℕ} (x : Blk n i → A) : Matrix.GeneralLinearGroup.det (uni x) = 1 := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  rw [Matrix.det_of_upperTriangular]
  · apply Finset.prod_eq_one
    intro a _
    have h1 : ¬ (a.val < i ∧ i ≤ a.val) := by omega
    simp [uni, blk, h1]
  · intro a b hab
    have hab' : b.val < a.val := hab
    have h1 : ¬ (a.val < i ∧ i ≤ b.val) := by omega
    have h2 : a ≠ b := fun h => by subst h; omega
    simp [uni, blk, h1, Matrix.one_apply_ne h2]

theorem dt_uni_eq_one {i : ℕ} (x : Blk n i → A) : dt (uni x) = 1 := by
  simp [dt, det_uni]

theorem det_partialScalar₄ {i : ℕ} (hi : i ≤ n) (t : Aˣ) :
    Matrix.GeneralLinearGroup.det (blockScalarDiagonal i t : GL (Fin n) A) = t ^ i := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val]
  show (Matrix.diagonal fun a : Fin n => if a.val < i then (t : A) else 1).det = _
  rw [Matrix.det_diagonal, Fin.prod_univ_eq_prod_range (fun m => if m < i then (t : A) else 1) n,
    ← Finset.prod_range_mul_prod_Ico _ hi,
    Finset.prod_congr rfl (fun m hm => if_pos (Finset.mem_range.mp hm)), Finset.prod_const,
    Finset.card_range,
    Finset.prod_congr rfl (fun m hm => if_neg (by simp at hm; omega)), Finset.prod_const_one, mul_one]

theorem detGLOne_map {B : Type} [CommRing B] (f : A →+* B) (g : GL (Fin n) A) :
    dt (Matrix.GeneralLinearGroup.map f g) = Matrix.GeneralLinearGroup.map f (dt g) := by
  ext i j; fin_cases i; fin_cases j
  simp [dt, sc, Matrix.GeneralLinearGroup.map, RingHom.map_det]

theorem sc_cont [TopologicalSpace A] [IsTopologicalRing A] : Continuous (sc : A → Matrix (Fin 1) (Fin 1) A) := by
  show Continuous fun a : A => Matrix.diagonal fun _ : Fin 1 => a
  exact (continuous_pi fun _ => continuous_id).matrix_diagonal

theorem continuous_dt₂ [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (dt : GL (Fin n) A → GL (Fin 1) A) :=
  (Units.continuous_map sc_cont).comp Matrix.GeneralLinearGroup.continuous_det

end gen
end GeneralLinearForms.Proofs₂.TwistsOfForms
