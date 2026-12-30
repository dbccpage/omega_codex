import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerConvergence.DyadicShell
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.DiagonalMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.QuotientIntegralHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.ProductIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerDyadicConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem md_exp_pow_mul (a : ℝ) (k : ℕ) (v : 𝕜) : md (((Real.exp a : ℝ) : 𝕜) ^ k * v) = Real.exp (k * (dd 𝕜 * a)) * md v := by
  unfold md
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), mul_pow, Real.exp_nat_mul, Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm k]

theorem mp_sc (a : ℝ) (k : ℕ) (v : 𝕜) (hv : v ≠ 0) (s : ℂ) :
    ‖mp (((Real.exp a : ℝ) : 𝕜) ^ k * v) s‖ = Real.exp (s.re * (k * (dd 𝕜 * a))) * ‖mp v s‖ := by
  have h0 : md v ≠ 0 := by unfold md; exact pow_ne_zero _ (norm_ne_zero_iff.2 hv)
  rw [UnitarityDiagonalMatrices.mp_norm, UnitarityDiagonalMatrices.mp_norm, md_exp_pow_mul, Real.log_mul (Real.exp_pos _).ne' h0, Real.log_exp, ← Real.exp_add]
  congr 1; ring

theorem gauss (n : ℕ) : ∑ i : Fin n, (2 * (i.val : ℝ) - n) = -n := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * (i : ℝ)) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (i : ℝ) - n) n, Finset.sum_sub_distrib, h]
  simp; ring

theorem dg_const_mul (z : 𝕜ˣ) (u : Fin n → 𝕜ˣ) : dg (fun i => z * u i) = blockScalarDiagonal n z * dg u := by
  apply Units.ext
  ext a b
  by_cases hab : a = b
  · subst hab; simp [dg, blockScalarDiagonal]
  · simp [dg, blockScalarDiagonal, hab]

theorem det_scalar_mul (z : 𝕜ˣ) (g : GL (Fin n) 𝕜) : (blockScalarDiagonal n z * g).val.det = (z : 𝕜) ^ n * g.val.det := by
  simp [blockScalarDiagonal, det_mul]

theorem nI (F : GL (Fin n) 𝕜 → ℂ) (o : GL (Fin n) 𝕜) (t : Fin n → 𝕜) (h : ∀ i, t i ≠ 0) :
    ‖inI F o t‖ = ‖F (dg (fun i => Units.mk0 _ (h i)) * o)‖ * ∏ i : Fin n, ‖mp (t i) (2 * i.val - n)‖ := by
  unfold inI
  rw [dif_pos h, norm_mul, norm_prod]

theorem norm_scaled_integrand (a : ℝ) (F : GL (Fin n) 𝕜 → ℂ) (o : GL (Fin n) 𝕜) (t : Fin n → 𝕜) (h : ∀ i, t i ≠ 0) :
    ‖inI F o (Real.exp a • t)‖ = ‖F (blockScalarDiagonal n (Units.mk0 ((Real.exp a : ℝ) : 𝕜) (by simp [Real.exp_ne_zero])) * (dg (fun i => Units.mk0 _ (h i)) * o))‖ *
      (Real.exp (-(n * (dd 𝕜 * a))) * ∏ i : Fin n, ‖mp (t i) (2 * i.val - n)‖) := by
  have hz : ((Real.exp a : ℝ) : 𝕜) ≠ 0 := by simp [Real.exp_ne_zero]
  have e : ∀ i, (Real.exp a • t) i = ((Real.exp a : ℝ) : 𝕜) ^ 1 * t i := fun i => by
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, pow_one]
  have h' : ∀ i, (Real.exp a • t) i ≠ 0 := fun i => by rw [e]; exact mul_ne_zero (pow_ne_zero _ hz) (h i)
  rw [nI F o _ h']
  have e1 : dg (fun i => Units.mk0 _ (h' i)) = blockScalarDiagonal n (Units.mk0 _ hz) * dg (fun i => Units.mk0 _ (h i)) := by
    rw [← dg_const_mul]; congr 1; funext i; apply Units.ext; simp [e]
  rw [e1, mul_assoc]
  congr 1
  have e2 : ∀ i : Fin n, ‖mp ((Real.exp a • t) i) (2 * i.val - n)‖ = Real.exp ((2 * (i.val : ℝ) - n) * (dd 𝕜 * a)) * ‖mp (t i) (2 * i.val - n)‖ := by
    intro i
    rw [e, mp_sc a 1 _ (h i)]
    congr 2
    simp
  rw [Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul, gauss]
  congr 2; ring

end GeneralLinearForms.Proofs₂.WhittakerDyadicConvergence
