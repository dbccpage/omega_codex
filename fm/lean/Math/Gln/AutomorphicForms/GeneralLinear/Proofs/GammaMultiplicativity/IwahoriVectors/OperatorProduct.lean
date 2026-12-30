import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.JointEigenvector
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.CosetCount
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.TorusEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.ResidueCardinality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

theorem take_prod (α : List ℂ) (i : ℕ) : ∏ j ∈ Finset.range i, α.getD j 1 = (α.take i).prod := by
  induction α generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => rw [Finset.prod_range_succ', List.take_succ_cons, List.prod_cons, ← ih i, mul_comm]; simp

theorem sum_half (n : ℝ) (i : ℕ) : ∑ j ∈ Finset.range i, ((n - 1) / 2 - (j : ℝ)) = i * (n - i) / 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem pow_mul_inv_rpow_half_eq_sqrt_pow {q₀ : ℝ} (hq : 0 < q₀) (N : ℕ) : q₀ ^ N * (q₀⁻¹) ^ ((N : ℝ) / 2) = √q₀ ^ N := by
  have s0 : 0 < √q₀ := Real.sqrt_pos.2 hq
  have e1 : q₀⁻¹ = (√q₀)⁻¹ ^ (2 : ℝ) := by
    rw [Real.rpow_two, inv_pow, Real.sq_sqrt hq.le]
  have e2 : (q₀⁻¹) ^ ((N : ℝ) / 2) = (√q₀)⁻¹ ^ N := by
    rw [e1, ← Real.rpow_mul (inv_nonneg.2 s0.le), show (2 : ℝ) * ((N : ℝ) / 2) = N by ring, Real.rpow_natCast]
  have e3 : q₀ ^ N = (√q₀ * √q₀) ^ N := by rw [Real.mul_self_sqrt hq.le]
  rw [e2, e3, ← mul_pow]
  congr 1
  field_simp

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem prodF (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (i : ℕ) (hi : i ≤ n) (α : List ℂ) :
    ∏ j : Fin n, chU v α j (if j.val < i then ϖ else 1) * ((‖((if j.val < i then ϖ else 1 : (v.adicCompletion k)ˣ)).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ) =
      (α.take i).prod * (((q v)⁻¹ ^ (((i * (n - i) : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
  have hq : 0 < q v := by linarith [GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q v]
  have hn := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.nrm_unif hb v hϖ
  have h1 := Fin.prod_univ_eq_prod_range (fun j : ℕ => chU v α j (if j < i then ϖ else 1) * ((‖((if j < i then ϖ else 1 : (v.adicCompletion k)ˣ)).val‖ ^ (((n : ℝ) - 1) / 2 - j) : ℝ) : ℂ)) n
  rw [h1, ← Finset.prod_subset (Finset.range_subset_range.2 hi) fun j _ hj => by
    have : ¬ j < i := by simpa using hj
    rw [if_neg this, GeneralLinearForms.Proofs₂.GammaLimitFunction.unramifiedCharacter_one]; simp]
  rw [Finset.prod_congr rfl (g := fun j => α.getD j 1 * (((q v)⁻¹ ^ (((n : ℝ) - 1) / 2 - j) : ℝ) : ℂ)) fun j hj => by
    rw [if_pos (Finset.mem_range.1 hj), GeneralLinearForms.Proofs₂.GammaLimitFunction.unramifiedCharacter_eq_zpow α j ϖ 1 (by rw [hn]; simp), zpow_one, hn]]
  rw [Finset.prod_mul_distrib, take_prod, ← Complex.ofReal_prod, ← Real.rpow_sum_of_pos (inv_pos.2 hq), sum_half]
  congr 3
  rw [Nat.cast_mul, Nat.cast_sub hi]

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → IwahoriSumOnBorelEquivariant := by
  intro hb hm k _ _ v n ϖ i α F hϖ hi _ hU hT g
  have hq : 0 < q v := by linarith [GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q v]
  have h1 : ∀ b : Blk n i → 𝓞 k ⧸ v.asIdeal, F (uni (IwahoriForms.lf v b) * blockScalarDiagonal i ϖ * g) = F (blockScalarDiagonal i ϖ * g) := fun b => by
    rw [mul_assoc, hU _ _ (GeneralLinearForms.Proofs₂.HeckeCosetCount₂.uni_Uni _)]
  simp only [h1]
  rw [GeneralLinearForms.Proofs₂.HeckeCosetCount₂.sum_blk i hi, (hm _ n).dg.2.2.1 i ϖ, hT, prodF hb hϖ i hi α, ← pow_mul_inv_rpow_half_eq_sqrt_pow hq]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.IwahoriOperatorProduct
