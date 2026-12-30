import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Parabolic.Injectivity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem zero_row (A B : SpinorMatrix R n) (a : Fin (2 ^ n)) (h : ∀ b, A a b = 0) (k : Fin (2 ^ n)) : (A * B) a k = 0 := by
  rw [Matrix.mul_apply]; simp [h]

theorem unit_row (g : SpinorGL R n) (h0 : ∀ B ≠ oo n, g.val (oo n) B = 0) : ∃ z : Rˣ,
    (∀ k, g.val (oo n) k = z.val * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k) ∧
    ∀ k, (g⁻¹).val (oo n) k = (z⁻¹).val * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by
  have hrow : ∀ k, g.val (oo n) k = g.val (oo n) (oo n) * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by
    intro k
    by_cases hk : k = oo n
    · rw [hk, Pi.single_eq_same, mul_one]
    · rw [h0 k hk, Pi.single_eq_of_ne hk, mul_zero]
  have h1 : ∀ k, g.val (oo n) (oo n) * (g⁻¹).val (oo n) k = (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by
    intro k
    rw [← row_single _ _ _ _ _ hrow k, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply, Pi.single_apply]
    by_cases hk : k = oo n
    · rw [if_pos hk, if_pos hk.symm]
    · rw [if_neg hk, if_neg (Ne.symm hk)]
  have h2 : g.val (oo n) (oo n) * (g⁻¹).val (oo n) (oo n) = 1 := by rw [h1, Pi.single_eq_same]
  refine ⟨⟨g.val (oo n) (oo n), (g⁻¹).val (oo n) (oo n), h2, by rw [mul_comm]; exact h2⟩, hrow, fun k => ?_⟩
  show (g⁻¹).val (oo n) k = (g⁻¹).val (oo n) (oo n) * _
  rw [← h1 k, ← mul_assoc, mul_comm ((g⁻¹).val (oo n) (oo n)), h2, one_mul]

theorem stab (hr : Rel R n) (u : SpinorGL R n) (hu : u ∈ SpinorNormaliser R n d) (c : R)
    (hc : ∀ k, (u⁻¹).val (oo n) k = c * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k) (x : Fin n → R) :
    ∃ x', (u⁻¹).val * lc (eM R) x * u.val = lc (eM R) x' := by
  refine inE (d := d) hr _ ((hu _).1 (inV_linearCombination_eM x)) fun b => ?_
  rw [mul_assoc, row_single _ _ _ _ _ hc, zero_row _ _ _ (e_row hr x), mul_zero]

theorem lin (A B : SpinorMatrix R n) (h : ∀ x : Fin n → R, ∃ x', A * lc (eM R) x * B = lc (eM R) x') :
    ∃ M : Matrix (Fin n) (Fin n) R, ∀ x, A * lc (eM R) x * B = lc (eM R) (M *ᵥ x) := by
  have h' : ∀ j : Fin n, ∃ c, A * eM R j * B = lc (eM R) c := fun j => by
    obtain ⟨c, hc⟩ := h (Pi.single j 1)
    rw [lc_single] at hc
    exact ⟨c, hc⟩
  choose c hc using h'
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [lc_conj, ← lc_lc]
  congr 1
  funext j
  exact hc j

theorem exists_gl_mul_linearCombination_eM (hr : Rel R n) (g : SpinorGL R n) (hg : g ∈ SpinorNormaliser R n d) (z : Rˣ)
    (h1 : ∀ k, g.val (oo n) k = z.val * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k)
    (h2 : ∀ k, (g⁻¹).val (oo n) k = (z⁻¹).val * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k) :
    ∃ h : GL (Fin n) R, ∀ x, g.val * lc (eM R) x = lc (eM R) (h.val *ᵥ x) * g.val := by
  obtain ⟨K, hK⟩ := lin _ _ (stab hr g hg _ h2)
  have h1' : ∀ k, ((g⁻¹)⁻¹).val (oo n) k = z.val * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by rw [inv_inv]; exact h1
  obtain ⟨H, hH⟩ := lin _ _ (stab hr g⁻¹ ((SpinorNormaliser R n d).inv_mem hg) _ h1')
  rw [inv_inv] at hH
  have hHK : H * K = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, one_mulVec]
    apply e_inj hr
    rw [← hH, ← hK]
    simp only [← mul_assoc]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  refine ⟨⟨H, K, hHK, mul_eq_one_comm.1 hHK⟩, fun x => ?_⟩
  show g.val * lc (eM R) x = lc (eM R) (H *ᵥ x) * g.val
  rw [← hH, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

end GeneralLinearForms.Proofs₂.SpinorParabolic
