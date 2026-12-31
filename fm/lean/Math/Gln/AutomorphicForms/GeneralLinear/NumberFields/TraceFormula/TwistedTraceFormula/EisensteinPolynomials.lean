import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HilbertNinetySemilocal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ}

open IwahoriMatrixBounds in
theorem s_eis (k : Type) [Field k] [NumberField k] : St_eis k := by
  intro m hm u δ ϖ J χ g hϖ A x hx
  constructor
  · have m0 : m ≠ 0 := by omega
    obtain ⟨T, T0, T1, Tm⟩ : ∃ T : ℝ, 0 < T ∧ T < 1 ∧ T ^ (m : ℤ) = (q u)⁻¹ :=
      ⟨(q u)⁻¹ ^ (m : ℝ)⁻¹, Real.rpow_pos_of_pos (inv_pos.2 q0) _, Real.rpow_lt_one (inv_pos.2 q0).le (inv_lt_one_of_one_lt₀ hq) (by positivity),
        by rw [zpow_natCast, Real.rpow_inv_natCast_pow (inv_pos.2 q0).le m0]⟩
    have d0 : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
    let w : Fin m → ℝ := fun a => (‖δ.val‖ / T) ^ (a.val : ℤ)
    have hw : ∀ a, 0 < w a := fun a => by positivity
    have e : ∀ (M : Matrix (Fin m) (Fin m) _) a b, sz w M a b = ‖M a b / δ.val ^ ((b.val : ℤ) - a.val)‖ * T ^ ((b.val : ℤ) - a.val) := fun M a b => by
      simp only [sz, w, norm_div, norm_zpow, div_zpow, zpow_sub₀ d0.ne', zpow_sub₀ T0.ne']; field_simp
    have bx : Bd w 1 x.val := fun a b => by
      obtain ⟨c, c1, hc⟩ := (A.mem x).1 hx
      have hc := hc a b
      have p : 0 < ‖δ.val‖ ^ ((b.val : ℤ) - a.val) := by positivity
      rw [e]
      split_ifs at hc with h h'
      · exact mul_le_one₀ (by rwa [norm_div, norm_zpow, div_le_one p]) (by positivity) (zpow_le_one₀ T0 T1.le (by omega))
      · subst h'
        simpa using (IsUltrametricDist.norm_add_le_max (x.val a a - c) c).trans (max_le hc.le c1.le)
      · refine (mul_le_mul_of_nonneg_right (nrm_lt (by rwa [norm_div, norm_zpow, div_lt_one p])) (by positivity)).trans ?_
        rw [← Tm, ← zpow_add₀ T0.ne']
        exact zpow_le_one₀ T0 T1.le (by omega)
    have bg : Bd w T g.val := fun a b => by
      rw [e, (A.uniformiserRootSpec.1 g).2 rfl a b]
      split_ifs with h h'
      · rw [show (b.val : ℤ) - a.val = 1 by omega]; simp
      · rw [show (b.val : ℤ) - a.val = 1 - m by omega, zpow_sub₀ δ.ne_zero, zpow_one, zpow_natCast, mul_div_assoc,
          mul_div_cancel_right₀ _ (by simp), nrm_unif hϖ, ← Tm, ← zpow_add₀ T0.ne']
        simp
      · simpa using T0.le
    refine irr ⟨charpoly_monic _, ?_, fun i hi => bd_coeff hw (bd_mul hw bx bg) (by positivity) (by linarith) (by simpa using hi)⟩
    have : ‖(x * g).val.det‖ = (q u)⁻¹ := by rw [Units.val_mul, det_mul, norm_mul, (A.mul x hx).2.1, A.uniformiserRootSpec.2.2, one_mul]
    rw [det_eq_sign_charpoly_coeff] at this
    simpa using this
  · have p : ∀ n : ℕ, g ^ n * x * (g ^ n)⁻¹ ∈ J := fun n => by
      induction n with
      | zero => simpa
      | succ n ih => convert (A.nor _ ih).1 using 1; rw [pow_succ']; group
    have c : g ^ m * x = x * g ^ m := by
      rw [A.uniformiserRootSpec.2.1]; ext a b; simp [blockScalarDiagonal, mul_comm]
    have e : g ^ (m - 1) = g⁻¹ * g ^ m := by rw [eq_inv_mul_iff_mul_eq, ← pow_succ']; congr 1; omega
    convert p (m - 1) using 1
    rw [e, mul_assoc g⁻¹ _ x, c]; group

end GeneralLinearForms.TwistedTrace
