import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.SphereVolume
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.SupportInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateDiagonalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

def ValuationShell (v : Pl k) (e : ℤ) : Set (v.adicCompletion k) := {x | Valued.v x = WithZero.exp (-e)}

theorem sh_norm (B : AdeleComponentProperties k) {v : Pl k} {e : ℤ} {x : v.adicCompletion k} : x ∈ ValuationShell v e ↔ ‖x‖ = q v ^ (-e) := (B.nrm v x).2.1 e

theorem sh_meas (B : AdeleComponentProperties k) (v : Pl k) (e : ℤ) : MeasurableSet (ValuationShell v e) := by
  have : ValuationShell v e = {x | ‖x‖ = q v ^ (-e)} := Set.ext fun x => sh_norm B
  rw [this]; exact (isClosed_eq continuous_norm continuous_const).measurableSet

theorem sh_disj (v : Pl k) : Pairwise (Function.onFun Disjoint (ValuationShell v)) := fun a b hab =>
  Set.disjoint_left.2 fun x (h1 : Valued.v x = _) (h2 : Valued.v x = _) => hab (by
    have := WithZero.exp_injective (h1.symm.trans h2)
    omega)

theorem sh_union (v : Pl k) (x : v.adicCompletion k) : x ∉ ⋃ e, ValuationShell v e → x = 0 := by
  intro h
  by_contra hx
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  exact h (Set.mem_iUnion.2 ⟨-(WithZero.log (Valued.v x)), by
    show Valued.v x = _
    rw [neg_neg, WithZero.exp_log h0]⟩)

theorem dE_eq_zpow_of_mem_shell (B : AdeleComponentProperties k) {v : Pl k} (hq : 1 < q v) (z s : ℂ) (hz : z ≠ 0) {e : ℤ} {x : v.adicCompletion k} (hx : x ∈ ValuationShell v e) :
    dE v z s x = (z * qs v s * q v) ^ e := by
  have hn := sh_norm B |>.1 hx
  have q0 : 0 < q v := by linarith
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq).ne'
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hn
    exact (zpow_pos q0 _).ne hn
  have e1 : Real.log ‖x‖ = -e * Real.log (q v) := by rw [hn, Real.log_zpow]; push_cast; ring
  have e2 : -Real.log ‖x‖ / Real.log (q v) = (e : ℝ) := by rw [e1]; field_simp
  have a1 : (q v : ℂ) = exp (Real.log (q v) : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log q0]
  have a3 : (q v : ℂ) ^ (-s) = exp ((Real.log (q v) : ℂ) * (-s)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast q0.ne'), Complex.ofReal_log q0.le]
  have e3 : qs v s * q v = exp (-(s - 1) * Real.log (q v)) := by
    rw [qs, a3]
    calc exp ((Real.log (q v) : ℂ) * (-s)) * (q v : ℂ) = exp ((Real.log (q v) : ℂ) * (-s)) * exp (Real.log (q v) : ℂ) := by rw [← a1]
      _ = _ := by rw [← Complex.exp_add]; congr 1; ring
  have c1 : z ^ (((e : ℝ)) : ℂ) = z ^ e := by
    rw [show (((e : ℝ)) : ℂ) = (e : ℂ) by push_cast; rfl, Complex.cpow_intCast]
  rw [IwahoriForms.dE, if_neg x0, e2, e1, mul_assoc z, e3, mul_zpow, ← Complex.exp_int_mul, c1]
  congr 2; push_cast; ring

theorem sh_ball (B : AdeleComponentProperties k) (v : Pl k) (e : ℤ) : ValuationShell v e ⊆ Metric.closedBall 0 (q v ^ (-e)) := fun x hx => by
  rw [mem_closedBall_zero_iff, (sh_norm B).1 hx]

theorem hasSum_shell_closedForm (X : ℂ) (hX : ‖X‖ < 1) (X0 : X ≠ 0) (Q : ℂ) (Q0 : Q ≠ 0) (c₀ : ℂ) (d : ℤ) :
    HasSum (fun e : ℤ => c₀ * X ^ e * (if d ≤ e then 1 - Q⁻¹ else if e + 1 = d then -Q⁻¹ else 0))
      (c₀ * X ^ d * (1 - (Q * X)⁻¹) / (1 - X)) := by
  have hinj : Function.Injective fun j : ℕ => d - 1 + (j : ℤ) := fun a b h => by simpa using h
  refine (Function.Injective.hasSum_iff hinj fun e he => ?_).1 ?_
  · have h1 : e < d - 1 := by
      by_contra h
      exact he ⟨(e - (d - 1)).toNat, by show d - 1 + ((e - (d - 1)).toNat : ℤ) = e; omega⟩
    rw [if_neg (by omega), if_neg (by omega), mul_zero]
  · have h1 : 1 - X ≠ 0 := fun h => by
      have : X = 1 := (sub_eq_zero.1 h).symm
      rw [this, norm_one] at hX; exact lt_irrefl _ hX
    have g1 := ((hasSum_geometric_of_norm_lt_one hX).mul_left (c₀ * X ^ (d - 1) * (1 - Q⁻¹))).sub
      (hasSum_ite_eq (0 : ℕ) (c₀ * X ^ (d - 1)))
    have e2 : c₀ * X ^ (d - 1) * (1 - Q⁻¹) * (1 - X)⁻¹ - c₀ * X ^ (d - 1) = c₀ * X ^ d * (1 - (Q * X)⁻¹) / (1 - X) := by
      rw [zpow_sub_one₀ X0]; field_simp; ring
    rw [e2] at g1
    have ef : ((fun e : ℤ => c₀ * X ^ e * (if d ≤ e then 1 - Q⁻¹ else if e + 1 = d then -Q⁻¹ else 0)) ∘ fun j : ℕ => d - 1 + (j : ℤ)) =
        fun b : ℕ => c₀ * X ^ (d - 1) * (1 - Q⁻¹) * X ^ b - if b = 0 then c₀ * X ^ (d - 1) else 0 := by
      funext j
      show c₀ * X ^ (d - 1 + (j : ℤ)) * (if d ≤ d - 1 + (j : ℤ) then 1 - Q⁻¹ else if d - 1 + (j : ℤ) + 1 = d then -Q⁻¹ else 0) = _
      by_cases hj : j = 0
      · subst hj
        rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega), if_pos rfl]
        push_cast; rw [add_zero, pow_zero]; ring
      · rw [if_pos (by omega), if_neg hj, zpow_add₀ X0, zpow_natCast]; ring
    rw [ef]; exact g1

end GeneralLinearForms.Proofs₂.TateDiagonalIntegral
