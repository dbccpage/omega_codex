import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.IntegralMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem od_det_unipotent_mul_dg_mul_eq_sum (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) {y κ : GL (Fin n) (kv v)} (hy : Uni y)
    (hκ : κ ∈ KO v n) (l : Fin n → ℕ) :
    od (GeneralLinearGroup.det (y * dg (fun i => ϖ ^ l i) * κ)).val = ∑ i, (l i : ℤ) := by
  rw [map_mul, map_mul, od_units_mul_eq_add hm, od_units_mul_eq_add hm, det_uni hy, det_diagonalUnit₄, order_prod₂ hm, GindikinKarpelevichZonalFunction.order_det_of_mem_integralGL κ hκ]
  rw [Units.val_one, GindikinKarpelevichZonalFunction.order_one_eq_zero₂, zero_add, add_zero]
  exact Finset.sum_congr rfl (fun i _ => od_uniformizer_pow ϖ hU (l i))

theorem unipotent_mul_diagonal_apply_diag {y : GL (Fin n) (kv v)} (hy : Uni y) (t : Fin n → (kv v)ˣ) (i : Fin n) :
    (y * dg t).val i i = (t i).val := by
  rw [Units.val_mul]
  show (y.val * diagonal fun j => (t j : kv v)) i i = _
  rw [mul_diagonal]
  have := hy i i le_rfl
  rw [if_pos rfl] at this
  rw [this, one_mul]

theorem type_nonneg (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {ϖ : (kv v)ˣ} (hU : Unif v ϖ)
    {g y κ : GL (Fin n) (kv v)} (hg : MatrixZetaIntegrals.Inv g) (hy : Uni y) (hκ : κ ∈ KO v n) (m : Fin n → ℤ)
    (e : g = y * dg (fun j => ϖ ^ m j) * κ) (i : Fin n) : 0 ≤ m i := by
  have hκ' : κ⁻¹ ∈ KO v n := inv_mem hκ
  have e2 : g * κ⁻¹ = y * dg (fun j => ϖ ^ m j) := by rw [e]; group
  have hI : MatrixZetaIntegrals.Inv (y * dg (fun j => ϖ ^ m j)) := by
    rw [← e2]; exact (inv_mul_right hc hκ').2 hg
  have h2 := hI i i
  rw [unipotent_mul_diagonal_apply_diag hy] at h2
  have hn := ((hm k v).2.2.2.1 (ϖ ^ m i)).2.1
  rw [hn, order_uniformizer_zpow ϖ hU] at h2
  have hq : 1 < q v := lt_of_lt_of_le one_lt_two ((h1 k).1 v)
  by_contra hneg
  have : 1 < q v ^ (-m i) := one_lt_zpow₀ hq (by omega)
  linarith

theorem borel_val (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) {z : Fin n → ℂ} {ω : GL (Fin n) (kv v) → ℂ}
    (hB : IsBorelSphericalVector z ω) {y κ : GL (Fin n) (kv v)} (hy : Uni y) (hκ : κ ∈ KO v n) (l : Fin n → ℕ) :
    ω (y * dg (fun i => ϖ ^ l i) * κ) = ∏ i, (z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n)) ^ l i := by
  rw [hB y _ κ hy hκ]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [od_uniformizer_pow ϖ hU, zpow_natCast]

theorem scal (x : ℝ) (hx : 0 < x) (i : Fin n) :
    (x : ℂ) ^ (n - 1 - i.val) * (√x : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) = (√x : ℂ) ^ ((n : ℤ) - 1) := by
  have hs0 : (√x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have hq : (x : ℂ) = (√x : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  rw [hq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ hs0]
  congr 1
  have := i.2
  push_cast
  omega

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
