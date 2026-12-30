import Gln.AutomorphicForms.GeneralLinear.PeriodLemmas.FactorizableFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiLocalElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FinitePlaceFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.PeriodLemmas GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {n N : ℕ} {d : Bool} {v : Pl k}

def iv (v : Pl k) (t : (kv v)ˣ) : (Ad k)ˣ := GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)

theorem comm (hc : AdelicGLComponentProperties k N) (g : G k N) (hg : gv v g = 1) (y : GL (Fin N) (kv v)) : g * finitePlaceEmbedding v y = finitePlaceEmbedding v y * g := by
  refine hc.ext _ _ (by rw [map_mul, map_mul, (hc.jF v y).1, mul_one, one_mul]) fun w => ?_
  rw [map_mul, map_mul]
  by_cases hw : w = v
  · subst hw; rw [hg, mul_one, one_mul]
  · rw [(hc.jF v y).2.2 w hw, mul_one, one_mul]

theorem fa (hc' : AdelicGLComponentProperties k n) {ω : GL (Fin n) (kv v) → ℂ} {P : G k n → ℂ} (hFa : Fa v ω P)
    (hω : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) (h1 : ω 1 = 1) (H : G k n) (hH : gv v H ∈ KO v n) (h : GL (Fin n) (kv v)) :
    P (finitePlaceEmbedding v h * H) = ω h * P H := by
  have g0 : gv v (H * (finitePlaceEmbedding v (gv v H))⁻¹) = 1 := by rw [map_mul, map_inv, (hc'.jF v _).2.1, mul_inv_cancel]
  have e : H = H * (finitePlaceEmbedding v (gv v H))⁻¹ * finitePlaceEmbedding v (gv v H) := by rw [inv_mul_cancel_right]
  have e1 : P H = P (H * (finitePlaceEmbedding v (gv v H))⁻¹) := by
    conv_lhs => rw [e]
    rw [hFa _ _ g0]
    have := hω _ hH 1
    rw [one_mul, h1] at this
    rw [this, mul_one]
  have e2 : finitePlaceEmbedding v h * H = H * (finitePlaceEmbedding v (gv v H))⁻¹ * finitePlaceEmbedding v (h * gv v H) := by
    rw [map_mul, ← mul_assoc, comm hc' _ g0 h, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  rw [e2, hFa _ _ g0, hω _ hH, e1, mul_comm]

theorem character_localIdele_eq_zpow_order (hmuv : LocalHaarMeasureProperties) {χ : (Ad k)ˣ →* ℂ} {e : ℂ} (hch : IsUnramifiedWithValueAt χ v e) (t : (kv v)ˣ) : χ (iv v t) = e ^ od t.val :=
  hch t _ ((hmuv k v).2.2.2.1 t).2.2.1

theorem exp_logNormDet_finiteEmbedding_eq_normPower_zpow (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) (hc1 : AdelicGLComponentProperties k 1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hmuv : LocalHaarMeasureProperties) (S : ℂ) (h : GL (Fin n) (kv v)) :
    exp (S * lnd (finitePlaceEmbedding v h : G k n)) = qs v S ^ od (GeneralLinearGroup.det h).val := by
  have hq0 : (0 : ℝ) < q v := by linarith [(hq k).1 v]
  unfold lnd
  rw [AsaiPeriod.det_jFin hp, AsaiPeriod.ln_det_jFin_dia_eq_neg_mul_log hb hc1 v _ _ ((hmuv k v).2.2.2.1 _).2.2.1]
  unfold qs
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), ← Complex.exp_int_mul, ← Complex.ofReal_log hq0.le]
  congr 1; push_cast; ring

end GeneralLinearForms.Proofs₂.FinitePlaceFactorisation
