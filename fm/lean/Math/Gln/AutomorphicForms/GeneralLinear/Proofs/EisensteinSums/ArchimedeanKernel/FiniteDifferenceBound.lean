import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.SmoothVectorDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelFiniteDifferenceBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem matrixSize_le_near_one (x : GL (Fin n) (EE k)) (h : ‖x.val - 1‖ ≤ 1 / 2) : nm x ≤ 3 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 := by
  have h1 : ‖x.val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 := by
    have : x.val = 1 + (x.val - 1) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have h2 : ‖x.inv‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by
    have e : x.inv = 1 - x.inv * (x.val - 1) := by rw [mul_sub, x.inv_val, mul_one]; abel
    have h3 : ‖x.inv‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖x.inv‖ * (1 / 2) := by
      nth_rewrite 1 [e]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
    linarith
  unfold nm; linarith
theorem pow_le {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (f : B →L[ℂ] B) (N : ℕ) (v : B) : ‖(f ^ N) v‖ ≤ ‖f‖ ^ N * ‖v‖ := by
  induction N generalizing v with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply]
    calc _ ≤ ‖f‖ ^ N * ‖f v‖ := ih _
      _ ≤ ‖f‖ ^ N * (‖f‖ * ‖v‖) := mul_le_mul_of_nonneg_left (f.le_opNorm v) (by positivity)
      _ = _ := by ring

theorem main : SmoothVectorFiniteDifferenceBound := by
  intro k _ _ n B _ _ ρ C r φ hC hS N
  have hmod : GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap.Mod ρ := ⟨|C|, r, fun g => by
    have h0 : 0 ≤ nm g := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1 : nm g ≤ GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap.ht g := by unfold nm GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap.ht; show ‖g.val‖ + ‖g.inv‖ ≤ 1 + ‖g.val‖ + ‖(g⁻¹).val‖; have : (g⁻¹).val = g.inv := rfl; rw [this]; linarith
    exact (hC g).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0 h1 r) (pow_nonneg h0 _) (abs_nonneg _))⟩
  obtain ⟨C₁, ε, ε0, h1⟩ := GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap.fd N B ρ φ hmod hS
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 3 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨max C₁ ((|C| * K ^ r + 1) ^ N * ‖φ‖ / ε ^ N), fun y hy => ?_⟩
  by_cases hε : ‖y.val - 1‖ < ε
  · exact (h1 y hε).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have e1 : ε ≤ ‖y.val - 1‖ := not_lt.1 hε
    have n1 : nm y ≤ K := by rw [hK]; exact matrixSize_le_near_one y hy
    have n0 : 0 ≤ nm y := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have b1 : ‖ρ y - 1‖ ≤ |C| * K ^ r + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ((hC y).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ n0 n1 r) (pow_nonneg n0 _) (abs_nonneg _))) ContinuousLinearMap.norm_id_le)
    have b2 : ‖((ρ y - 1) ^ N) φ‖ ≤ (|C| * K ^ r + 1) ^ N * ‖φ‖ := (pow_le _ N φ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b1 N) (norm_nonneg _))
    have b3 : (|C| * K ^ r + 1) ^ N * ‖φ‖ = (|C| * K ^ r + 1) ^ N * ‖φ‖ / ε ^ N * ε ^ N := by field_simp
    calc _ ≤ (|C| * K ^ r + 1) ^ N * ‖φ‖ / ε ^ N * ε ^ N := b3 ▸ b2
      _ ≤ (|C| * K ^ r + 1) ^ N * ‖φ‖ / ε ^ N * ‖y.val - 1‖ ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ε0.le e1 N) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end GeneralLinearForms.Proofs₂.KernelFiniteDifferenceBound
