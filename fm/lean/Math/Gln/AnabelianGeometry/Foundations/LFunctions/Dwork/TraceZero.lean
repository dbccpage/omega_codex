import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
noncomputable section
open PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.TraceZero₂
variable {A : Type} [Ring A] {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
def PowerSeriesMatrixMap (φ : A →+* Matrix ι ι R) : A⟦X⟧ →+* Matrix ι ι R⟦X⟧ where
  toFun u := Matrix.of fun a b => mk fun n => φ (coeff n u) a b
  map_one' := by
    ext a b n
    by_cases h : a = b <;> by_cases h' : n = 0 <;> simp [coeff_one, Matrix.one_apply, h, h']
  map_mul' u v := by
    ext a b n
    simp only [Matrix.of_apply, coeff_mk, coeff_mul, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
    exact Finset.sum_comm
  map_zero' := by ext; simp
  map_add' u v := by ext; simp
theorem coeff_Ph_apply (φ : A →+* Matrix ι ι R) (u : A⟦X⟧) (a b : ι) (n : ℕ) : coeff n (PowerSeriesMatrixMap φ u a b) = φ (coeff n u) a b := by
  simp [PowerSeriesMatrixMap]
theorem Ph_one_add_X_pow_mul (φ : A →+* Matrix ι ι R) (n : ℕ) (y : A⟦X⟧) : PowerSeriesMatrixMap φ (1 + X ^ n * y) = 1 + (X ^ n : R⟦X⟧) • PowerSeriesMatrixMap φ y := by
  rw [map_add, map_one]
  congr 1
  ext a b m
  rw [coeff_Ph_apply, Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_Ph_apply]
  split_ifs <;> simp
theorem det_X (φ : A →+* Matrix ι ι R) (n : ℕ) (y : A⟦X⟧) : ∃ z, constantCoeff z = (φ (constantCoeff y)).trace ∧
    (PowerSeriesMatrixMap φ (1 + X ^ (n + 1) * y)).det = 1 + X ^ (n + 1) * z := by
  rw [Ph_one_add_X_pow_mul, Matrix.det_one_add_smul]
  refine ⟨(PowerSeriesMatrixMap φ y).trace + _ * X ^ (n + 1), ?_, by rw [mul_add, add_assoc, mul_comm (X ^ _), mul_comm (X ^ _), mul_assoc, sq]⟩
  simp only [map_add, map_mul, map_pow, constantCoeff_X, Matrix.trace, map_sum, Matrix.diag]
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_Ph_apply]
  simp
def One (v : A⟦X⟧) : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] (φ : A →+* Matrix ι ι R), (PowerSeriesMatrixMap φ v).det = 1
def CommutatorAddSubgroup (A : Type) [Ring A] : AddSubgroup A := AddSubgroup.closure {x | ∃ a b, x = a * b - b * a}
theorem one_mul' {u v : A⟦X⟧} (h : One u) (h' : One v) : One (u * v) := fun R _ ι _ _ φ => by
  rw [map_mul, Matrix.det_mul, h, h', one_mul]
theorem mul (n : ℕ) (y z : A⟦X⟧) : ∃ w, constantCoeff w = constantCoeff y + constantCoeff z ∧
    (1 + X ^ (n + 1) * y) * (1 + X ^ (n + 1) * z) = 1 + X ^ (n + 1) * w :=
  ⟨y + z + y * X ^ (n + 1) * z, by simp, by noncomm_ring⟩
theorem inv (n : ℕ) (y : A⟦X⟧) : ∃ z, constantCoeff z = - constantCoeff y ∧ (1 + X ^ (n + 1) * y) * (1 + X ^ (n + 1) * z) = 1 := by
  have h := mul_invOfUnit (1 + X ^ (n + 1) * y) 1 (by simp)
  refine ⟨-(y * invOfUnit (1 + X ^ (n + 1) * y) 1), by simp, ?_⟩
  refine Eq.trans ?_ h
  congr 1
  rw [add_mul, one_mul, mul_assoc] at h
  rw [mul_neg, add_neg_eq_iff_eq_add, h]
theorem ex (n : ℕ) (x : A) (hx : x ∈ CommutatorAddSubgroup A) : ∃ y, constantCoeff y = x ∧ One (1 + X ^ (n + 1) * y) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨z, hz, e⟩ := inv n (C b * C a)
    obtain ⟨w, hw, e'⟩ := mul n (C a * C b) z
    refine ⟨w, by simp [hw, hz, sub_eq_add_neg], fun R _ ι _ _ φ => ?_⟩
    have := congrArg (fun u => (PowerSeriesMatrixMap φ u).det) e
    simp only [map_one, Matrix.det_one] at this
    rw [← e', ← this, map_mul, map_mul, Matrix.det_mul, Matrix.det_mul]
    congr 1
    rw [Ph_one_add_X_pow_mul, Ph_one_add_X_pow_mul, map_mul, map_mul, ← smul_mul_assoc, Matrix.det_one_add_mul_comm, mul_smul_comm]
  | zero => exact ⟨0, by simp, fun R _ ι _ _ φ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, rfl, hy⟩ := ha
    obtain ⟨z, rfl, hz⟩ := hb
    obtain ⟨w, hw, e⟩ := mul n y z
    exact ⟨w, hw, e ▸ one_mul' hy hz⟩
  | neg a _ ha =>
    obtain ⟨y, rfl, hy⟩ := ha
    obtain ⟨z, hz, e⟩ := inv n y
    refine ⟨z, hz, fun R _ ι _ _ φ => ?_⟩
    have := congrArg (fun u => (PowerSeriesMatrixMap φ u).det) e
    simp only [map_one, Matrix.det_one] at this
    rwa [map_mul, Matrix.det_mul, hy, one_mul] at this
theorem main (u : A⟦X⟧) (h0 : constantCoeff u = 1)
    (hc : ∀ n v y, One v → u * v = 1 + X ^ (n + 1) * y → constantCoeff y ∈ CommutatorAddSubgroup A) : One u := by
  have key : ∀ n, ∃ v y, One v ∧ u * v = 1 + X ^ (n + 1) * y := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy⟩ := (X_dvd_iff (φ := u - 1)).2 (by simp [h0])
      exact ⟨1, y, fun R _ ι _ _ φ => by simp, by simp [← hy]⟩
    | succ n ih =>
      obtain ⟨v, y, hv, e⟩ := ih
      obtain ⟨z, hz, h1⟩ := ex n _ (neg_mem (hc n v y hv e))
      obtain ⟨w, hw, e'⟩ := mul n y z
      obtain ⟨w', rfl⟩ := (X_dvd_iff (φ := w)).2 (by simp [hw, hz])
      exact ⟨_, w', one_mul' hv h1, by rw [← mul_assoc, e, e', ← mul_assoc, ← pow_succ]⟩
  intro R _ ι _ _ φ
  ext n
  obtain ⟨v, y, hv, e⟩ := key n
  obtain ⟨z, -, hz⟩ := det_X φ n y
  rw [← e, map_mul, Matrix.det_mul, hv, mul_one] at hz
  rw [hz, map_add, coeff_X_pow_mul']
  simp
theorem tr0 (φ : A →+* Matrix ι ι R) {u v y : A⟦X⟧} {n : ℕ} (hu : (PowerSeriesMatrixMap φ u).det = 1) (hv : One v) (e : u * v = 1 + X ^ (n + 1) * y) :
    (φ (constantCoeff y)).trace = 0 := by
  obtain ⟨z, h, hz⟩ := det_X φ n y
  rw [← e, map_mul, Matrix.det_mul, hv, hu, mul_one, left_eq_add] at hz
  have := congrArg (coeff (n + 1)) hz
  rw [coeff_X_pow_mul'] at this
  simpa [h] using this
end PadicSections.G.FunctionFieldLanglands.DworkTheory.TraceZero₂
