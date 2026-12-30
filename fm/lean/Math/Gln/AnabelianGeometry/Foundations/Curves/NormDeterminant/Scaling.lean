import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.CommutingMatrices
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem aeval_C_mul_X_monomial {Ω : Type} [Field Ω] {σ : Type} (c : Ω) (β : σ →₀ ℕ) (r : Ω) :
    MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i) (MvPolynomial.monomial β r) =
      MvPolynomial.monomial β (c ^ β.degree * r) := by
  rw [MvPolynomial.aeval_monomial]
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod, Finsupp.prod, ← map_prod, Finset.prod_pow_eq_pow_sum, MvPolynomial.monomial_eq,
    MvPolynomial.C_mul, Finsupp.prod, show Finsupp.degree β = ∑ i ∈ β.support, β i from rfl]
  ring

theorem coeff_aeval_C_mul_X₂ {Ω : Type} [Field Ω] {σ : Type} (c : Ω) (p : MvPolynomial σ Ω) (α : σ →₀ ℕ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i) p).coeff α = c ^ α.degree * p.coeff α := by
  induction p using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [aeval_C_mul_X_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, CompatibilityTheory.MvPolynomial.coeff_add, hp, hq, CompatibilityTheory.MvPolynomial.coeff_add, mul_add]

theorem mat_scale {Ω : Type} [Field Ω] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (N : Fin m → Matrix n n Ω) (c : Ω) :
    oneAddGenericMatrix (fun i => c • N i) =
      (MvPolynomial.aeval (R := Ω) (fun i : Fin m => (MvPolynomial.C c : MvPolynomial (Fin m) Ω) * MvPolynomial.X i)).toRingHom.mapMatrix (oneAddGenericMatrix N) := by
  ext a b
  simp [oneAddGenericMatrix, Matrix.one_apply, Matrix.sum_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coeff_det_oneAddGenericMatrix_smul {Ω : Type} [Field Ω] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (N : Fin m → Matrix n n Ω) (c : Ω) (α : Fin m →₀ ℕ) :
    (oneAddGenericMatrix (fun i => c • N i)).det.coeff α = c ^ α.degree * (oneAddGenericMatrix N).det.coeff α := by
  rw [mat_scale, ← RingHom.map_det]
  exact coeff_aeval_C_mul_X₂ c _ α

theorem pow_mul_coeff_det_oneAddGenericMatrix_mem {Ω : Type} [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) {n : Type} [Fintype n]
    [DecidableEq n] {m : ℕ} (N : Fin m → Matrix n n Ω) (hc : ∀ i j, N i * N j = N j * N i) (c : Ω)
    (hN : ∀ i, IsIntegral O (c • N i)) (α : Fin m →₀ ℕ) :
    c ^ α.degree * (oneAddGenericMatrix N).det.coeff α ∈ O := by
  rw [← coeff_det_oneAddGenericMatrix_smul]
  refine coeff_det_oneAddGenericMatrix_mem O _ (fun i j => ?_) hN α
  rw [smul_mul_smul_comm, hc i j, smul_mul_smul_comm]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
