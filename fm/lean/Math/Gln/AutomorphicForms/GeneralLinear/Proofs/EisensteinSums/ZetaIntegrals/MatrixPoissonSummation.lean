import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Poisson.MatrixSummation
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MatrixPoissonSummation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology Kronecker

noncomputable section
namespace GeneralLinearForms.Proofs₂.NonsingularMatrixPoissonSummation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.MatrixPoissonSummationKronecker

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_poi → GeneralLinearForms.EisensteinSums.MatrixPoissonSummationNonsingular := by
  intro hln hom hpoi k _ _ _ n Φ g h hc hs hz hsum
  have E1 : ∀ X : Matrix (Fin n) (Fin n) k, ra (MatrixZetaIntegrals.vec X) ᵥ* (krU h⁻¹ g).val =
      MatrixZetaIntegrals.vec (h⁻¹.val * X.map (algebraMap k (Ad k)) * g.val) := fun X => by
    rw [rationalVector_vec]; exact vec_vecMul_kroneckerMatrix _ _ _
  have E2 : ∀ X : Matrix (Fin n) (Fin n) k, (krU h⁻¹ g).inv *ᵥ ra (MatrixZetaIntegrals.vec X) =
      MatrixZetaIntegrals.vec (g⁻¹.val * (X.map (algebraMap k (Ad k)))ᵀ * h.val)ᵀ := fun X => by
    rw [rationalVector_vec]
    have : (krU h⁻¹ g).inv = kr h.val g⁻¹.val := by
      show kr (h⁻¹)⁻¹.val g⁻¹.val = _
      rw [inv_inv]
    rw [this]; exact kroneckerMatrix_mulVec_vec _ _ _
  have Z1 : ∀ ξ : Fin (n * n) → k, ξ ∉ Set.range (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.val) →
      Φ (ra ξ ᵥ* (krU h⁻¹ g).val) = 0 := by
    intro ξ hξ
    obtain ⟨X, rfl, h0⟩ := exists_det_eq_zero_of_notMem_range_vec ξ hξ
    rw [E1]
    refine (hz _ ?_).1
    rw [Matrix.det_mul, Matrix.det_mul, det_map_algebraMap_eq_zero X h0]; simp
  have Z2 : ∀ ξ : Fin (n * n) → k, ξ ∉ Set.range (fun γ : GL (Fin n) k => MatrixZetaIntegrals.vec γ.valᵀ) →
      ft Φ ((krU h⁻¹ g).inv *ᵥ ra ξ) = 0 := by
    intro ξ hξ
    obtain ⟨X, rfl, h0⟩ := exists_det_eq_zero_of_notMem_range_vec_transpose ξ hξ
    rw [E2]
    refine (hz _ ?_).2
    rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_algebraMap_eq_zero X h0]; simp
  have T2 : ∀ γ : GL (Fin n) k, (krU h⁻¹ g).inv *ᵥ ra (MatrixZetaIntegrals.vec γ.valᵀ) = MatrixZetaIntegrals.vec (g⁻¹ * rat γ * h).valᵀ := by
    intro γ
    rw [E2, Matrix.transpose_map, Matrix.transpose_transpose]; rfl
  have T1 : ∀ γ : GL (Fin n) k, ra (MatrixZetaIntegrals.vec γ.val) ᵥ* (krU h⁻¹ g).val = MatrixZetaIntegrals.vec (h⁻¹ * rat γ * g).val := by
    intro γ
    rw [E1]; rfl
  have S2 : Summable (fun ξ : Fin (n * n) → k => ‖ft Φ ((krU h⁻¹ g).inv *ᵥ ra ξ)‖) := by
    refine (vec_transpose_injective.summable_iff (fun ξ hξ => by rw [Z2 ξ hξ, norm_zero])).1 ?_
    refine hsum.congr fun γ => ?_
    simp only [Function.comp, T2]
  obtain ⟨-, H⟩ := hpoi k (n * n) Φ (krU h⁻¹ g) hc hs S2
  rw [← inj1.tsum_eq (fun ξ hξ => by by_contra hn; exact hξ (Z1 ξ hn)),
    ← vec_transpose_injective.tsum_eq (fun ξ hξ => by by_contra hn; exact hξ (Z2 ξ hn))] at H
  simp only [T1, T2] at H
  rw [H, lnd_krU_inv_eq_mul_sub (hln k) (hom k n)]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast; ring

end GeneralLinearForms.Proofs₂.NonsingularMatrixPoissonSummation
