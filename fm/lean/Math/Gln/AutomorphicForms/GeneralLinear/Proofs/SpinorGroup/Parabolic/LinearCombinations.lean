import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem lc_zero (γ : Fin n → SpinorMatrix R n) : lc γ 0 = 0 := by simp [lc]
theorem lc_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) : lc γ (Pi.single i 1) = γ i := by
  unfold lc
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem lc_conj (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (A B : SpinorMatrix R n) : A * lc γ x * B = lc (fun i => A * γ i * B) x := by
  simp [lc, Finset.mul_sum, Finset.sum_mul]
theorem lc_lc (γ : Fin n → SpinorMatrix R n) (h : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    lc (fun j => lc γ (fun i => h i j)) x = lc γ (h *ᵥ x) := by
  simp only [lc, Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem row_single (A B : SpinorMatrix R n) (a b : Fin (2 ^ n)) (c : R) (h : ∀ k, A a k = c * (Pi.single b (1 : R) : Fin (2 ^ n) → R) k)
    (k : Fin (2 ^ n)) : (A * B) a k = c * B b k := by
  rw [Matrix.mul_apply]
  simp only [h, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem fM_row_empty (hr : Rel R n) (i : Fin n) : fM R i (oo n) = Pi.single (ix n {i}) 1 := by
  have := hr.vacuumVectorRelations.2.2 {i}
  simpa [pr] using this

theorem lc_apply (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (a b : Fin (2 ^ n)) : lc γ x a b = ∑ i, x i * γ i a b := by
  simp [lc, Matrix.sum_apply, Matrix.smul_apply]

theorem v_row (hr : Rel R n) (x y : Fin n → R) (t : R) (b : Fin (2 ^ n)) :
    (lc (eM R) x + lc (fM R) y + t • pM R n) (oo n) b =
      ∑ k, y k * (Pi.single (ix n {k}) (1 : R) : Fin (2 ^ n) → R) b + t * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) b := by
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, lc_apply, lc_apply, smul_eq_mul]
  have h1 : ∀ i, eM R i (oo n) b = 0 := fun i => congrFun (hr.vacuumVectorRelations.1 i) b
  have h2 : ∀ i, fM R i (oo n) b = (Pi.single (ix n {i}) (1 : R) : Fin (2 ^ n) → R) b := fun i => congrFun (fM_row_empty hr i) b
  have h3 : pM R n (oo n) b = (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) b := congrFun hr.vacuumVectorRelations.2.1 b
  simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, zero_add]

theorem pair (hr : Rel R n) (x y x' y' : Fin n → R) (t t' : R) :
    ((lc (eM R) x + lc (fM R) y + t • pM R n) * (lc (eM R) x' + lc (fM R) y' + t' • pM R n)) (oo n) (oo n) = y ⬝ᵥ x' + t * t' := by
  obtain ⟨c1, c2⟩ := hr.co x' y' t' _ rfl
  rw [Matrix.mul_apply]
  simp only [v_row hr, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    c1, (c2 _).2]
  rfl

theorem e_row (hr : Rel R n) (x : Fin n → R) (b : Fin (2 ^ n)) : lc (eM R) x (oo n) b = 0 := by
  have := v_row hr x 0 0 b
  simpa [lc_zero] using this

theorem inE (hr : Rel R n) (A : SpinorMatrix R n) (hA : InV d A) (h0 : ∀ b, A (oo n) b = 0) : ∃ x, A = lc (eM R) x := by
  obtain ⟨x, y, t, rfl, _⟩ := hA
  obtain ⟨c1, c2⟩ := hr.co x y t _ rfl
  have ht : t = 0 := by rw [← c1, h0]
  have hy : y = 0 := by
    ext i; rw [← (c2 i).1, h0]; rfl
  exact ⟨x, by rw [ht, hy, lc_zero, zero_smul, add_zero, add_zero]⟩

theorem e_inj (hr : Rel R n) (x x' : Fin n → R) (h : lc (eM R) x = lc (eM R) x') : x = x' := by
  ext i
  have a := ((hr.co x 0 0 (lc (eM R) x) (by simp [lc_zero])).2 i).2
  have b := ((hr.co x' 0 0 (lc (eM R) x') (by simp [lc_zero])).2 i).2
  rw [← a, ← b, h]

theorem inV_linearCombination_eM (x : Fin n → R) : InV d (lc (eM R) x) := ⟨x, 0, 0, by simp [lc_zero], fun _ => rfl⟩
theorem inV_linearCombination_fM (y : Fin n → R) : InV d (lc (fM R) y) := ⟨0, y, 0, by simp [lc_zero], fun _ => rfl⟩

end GeneralLinearForms.Proofs₂.SpinorParabolic
