import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GindikinKarpelevich.Fubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def mb (A : Matrix (Fin n) (Fin n) (kv v)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r

theorem entryBound_mul₇ {A B : Matrix (Fin n) (Fin n) (kv v)} {r s : ℝ} (h : mb A r) (h' : mb B s) : mb (A * B) (r * s) :=
  fun a b => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg ((norm_nonneg _).trans (h a b)) ((norm_nonneg _).trans (h' a b)))
    fun c _ => norm_mul_le_of_le (h a c) (h' c b)

theorem entryBound_of_mem_maximalCompact₂ (hc : AdelicAnalysis.St_cmp) {κ : GL (Fin n) (kv v)} (hκ : κ ∈ KO v n) : mb κ.val 1 ∧ mb (κ⁻¹).val 1 :=
  ⟨fun a b => (((hc k n).ko v κ).1 hκ a b).1, fun a b => (((hc k n).ko v κ).1 hκ a b).2⟩

theorem inv_mul_right (hc : AdelicAnalysis.St_cmp) {g κ : GL (Fin n) (kv v)} (hκ : κ ∈ KO v n) :
    MatrixZetaIntegrals.Inv (g * κ) ↔ MatrixZetaIntegrals.Inv g := by
  constructor
  · intro h
    have e : g = (g * κ) * κ⁻¹ := by group
    have := entryBound_mul₇ (A := (g * κ).val) h (entryBound_of_mem_maximalCompact₂ hc hκ).2
    rw [mul_one, ← Units.val_mul, ← e] at this
    exact this
  · intro h
    have := entryBound_mul₇ (A := g.val) h (entryBound_of_mem_maximalCompact₂ hc hκ).1
    rw [mul_one, ← Units.val_mul] at this
    exact this

theorem inv_mul_left (hc : AdelicAnalysis.St_cmp) {g κ : GL (Fin n) (kv v)} (hκ : κ ∈ KO v n) :
    MatrixZetaIntegrals.Inv (κ * g) ↔ MatrixZetaIntegrals.Inv g := by
  constructor
  · intro h
    have e : g = κ⁻¹ * (κ * g) := by group
    have := entryBound_mul₇ (B := (κ * g).val) (entryBound_of_mem_maximalCompact₂ hc hκ).2 h
    rw [one_mul, ← Units.val_mul, ← e] at this
    exact this
  · intro h
    have := entryBound_mul₇ (B := g.val) (entryBound_of_mem_maximalCompact₂ hc hκ).1 h
    rw [one_mul, ← Units.val_mul] at this
    exact this

theorem od_units_mul_eq_add (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (c c' : (kv v)ˣ) : od (c * c').val = od c.val + od c'.val :=
  ((hm k v).2.2.2.1 c).2.2.2.2 c'

theorem order_uniformizer_zpow (ϖ : (kv v)ˣ) (hϖ : Unif v ϖ) (j : ℤ) : od (ϖ ^ j).val = j := by
  unfold od
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, WithZero.log_exp]; simp

theorem od_uniformizer_pow (ϖ : (kv v)ˣ) (hϖ : Unif v ϖ) (j : ℕ) : od (ϖ ^ j).val = j := by
  rw [← zpow_natCast, order_uniformizer_zpow ϖ hϖ]

theorem order_prod₂ (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (t : Fin n → (kv v)ˣ) : od (∏ i, t i).val = ∑ i, od (t i).val := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [GindikinKarpelevichZonalFunction.order_one_eq_zero₂]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, od_units_mul_eq_add hm, ih]

theorem det_diagonalUnit₄ (t : Fin n → (kv v)ˣ) : GeneralLinearGroup.det (dg t) = ∏ i, t i := by
  ext
  simp [dg, GeneralLinearGroup.val_det_apply, det_diagonal, Units.coe_prod]

theorem det_uni {y : GL (Fin n) (kv v)} (hy : Uni y) : GeneralLinearGroup.det y = 1 := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, Units.val_one]
  have hb : (y.val).BlockTriangular id := fun i j hij => by
    have := hy i j hij.le
    rwa [if_neg (show i ≠ j from fun h => by simp [h] at hij)] at this
  rw [Matrix.det_of_isUpperTriangular hb]
  refine Finset.prod_eq_one (fun i _ => ?_)
  have := hy i i le_rfl
  rwa [if_pos rfl] at this

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
