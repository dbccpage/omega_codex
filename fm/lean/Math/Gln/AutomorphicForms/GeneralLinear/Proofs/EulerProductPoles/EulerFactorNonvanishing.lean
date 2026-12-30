import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open Complex Filter Topology Set Metric NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem eul_ne (B : Multiset ℂ) (X : ℂ) (h : ∀ z ∈ B, ‖z * X‖ < 1) : eulerFactorPolynomial B X ≠ 0 := by
  unfold eulerFactorPolynomial
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
  have h1 : z * X = 1 := by linear_combination -hz0
  have h2 := h z hz
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

theorem diff_eul (B : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial B) := by
  induction B using Multiset.induction_on with
  | empty => unfold eulerFactorPolynomial; simp
  | cons z B ih =>
    have e : eulerFactorPolynomial (z ::ₘ B) = fun X => (1 - z * X) * eulerFactorPolynomial B X := by
      funext X; unfold eulerFactorPolynomial; rw [Multiset.map_cons, Multiset.prod_cons]
    rw [e]
    exact (by fun_prop : Differentiable ℂ fun X : ℂ => 1 - z * X).mul ih

theorem analyticAt_eulerFactor_qs {k : Type} [Field k] [NumberField k] (hq1 : NumberFieldPlaces.St_q1) (B : Multiset ℂ) (v : Pl k) (s : ℂ) :
    AnalyticAt ℂ (fun s => eulerFactorPolynomial B (qs v s)) s := by
  have hq : (q v : ℂ) ≠ 0 := by
    have := (hq1 k).1 v
    exact_mod_cast (show q v ≠ 0 by linarith)
  have hd : ∀ s : ℂ, DifferentiableAt ℂ (fun s => qs v s) s := fun s => by
    unfold qs; exact (differentiableAt_id.neg).const_cpow (Or.inl hq)
  exact Differentiable.analyticAt (f := fun s => eulerFactorPolynomial B (qs v s)) (fun s => (diff_eul B (qs v s)).comp s (hd s)) s

theorem norm_residueCard_cpow_neg_le_inv {k : Type} [Field k] [NumberField k] (hq1 : NumberFieldPlaces.St_q1) (v : Pl k) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖qs v s‖ ≤ (q v)⁻¹ := by
  have h2 := (hq1 k).1 v
  unfold qs
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem small {k : Type} [Field k] [NumberField k] (hq1 : NumberFieldPlaces.St_q1) (v : Pl k) (s : ℂ) (hs : 1 ≤ s.re) (z : ℂ)
    (hz : ‖z‖ < q v) : ‖z * qs v s‖ < 1 := by
  have h2 := (hq1 k).1 v
  have hq0 : 0 < q v := by linarith
  rw [norm_mul]
  calc ‖z‖ * ‖qs v s‖ ≤ ‖z‖ * (q v)⁻¹ := mul_le_mul_of_nonneg_left (norm_residueCard_cpow_neg_le_inv hq1 v s hs) (norm_nonneg _)
    _ < q v * (q v)⁻¹ := mul_lt_mul_of_pos_right hz (inv_pos.2 hq0)
    _ = 1 := mul_inv_cancel₀ hq0.ne'

end GeneralLinearForms.Proofs₂.EulerFactorNonvanishing
