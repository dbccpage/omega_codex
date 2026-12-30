import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TransposeMeasurable
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.Shift
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem chn {χ : (Ad k)ˣ →* ℂ} {u : Pl k} {e : ℂ} (hχ : IsChar χ) (h : IsUnramifiedWithValueAt χ u e) : ‖e‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  have := h ϖ 1 hϖ
  rw [zpow_one] at this
  rw [← this]; exact hχ.abs _

theorem entire_eq_zero_of_eq_zero_on_halfPlane (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → Z s = 0) : Z = 0 := by
  have hA : AnalyticOnNhd ℂ Z Set.univ := fun z _ => hZ.analyticAt z
  have hB : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun z _ => analyticAt_const
  refine hA.eq_of_eventuallyEq hB (z₀ := ((σ + 1 : ℝ) : ℂ)) ?_
  have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (show σ < (((σ + 1 : ℝ) : ℂ)).re by simp)] with s hs
  exact h s hs

theorem norm_qs_eq_exp (v : Pl k) (hq : 0 < q v) (s : ℂ) : ‖qs v s‖ = Real.exp (-s.re * Real.log (q v)) := by
  rw [LocalIntegralShift.qsE v hq, Complex.norm_exp]; simp

theorem nz (v : Pl k) (hq : 1 < q v) (A : ℂ → ℂ) (hA : Differentiable ℂ A) (hA0 : A ≠ 0) (P : ℂ[X]) (hP : P ≠ 0) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (σ : ℝ) :
    ∃ s : ℂ, σ < s.re ∧ P.eval (ζ * qs v s) ≠ 0 ∧ A s ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨δ, hδ, hs⟩ := LocalIntegralShift.small P hP
  have hL : 0 < Real.log (q v) := Real.log_pos hq
  have hq0 : 0 < q v := by linarith
  refine hA0 (entire_eq_zero_of_eq_zero_on_halfPlane A hA (max σ (-Real.log δ / Real.log (q v))) fun s hs' => ?_)
  have h1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs'
  have h2 : -Real.log δ / Real.log (q v) < s.re := lt_of_le_of_lt (le_max_right _ _) hs'
  refine hn s h1 (hs _ ?_ ?_)
  · refine mul_ne_zero (fun h => by simp [h] at hζ) ?_
    rw [LocalIntegralShift.qsE v hq0]; exact Complex.exp_ne_zero _
  · rw [norm_mul, hζ, one_mul, norm_qs_eq_exp v hq0, ← Real.lt_log_iff_exp_lt hδ]
    rw [div_lt_iff₀ hL] at h2
    linarith

theorem eulerPoly_map_mul (a : Multiset ℂ) (e X : ℂ) : eulerFactorPolynomial (a.map (e * ·)) X = eulerFactorPolynomial a (e * X) := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; ring

theorem lex (hlog : RankinSelbergIntegrals.St_log) (S : Finset (Pl k)) (γ : Sys k) (e : Pl k → ℂ) (n : ℕ) (h : ∀ v ∉ S, (γ v).card ≤ n ∧ ∀ z ∈ γ v, ‖z‖ ≤ q v)
    (he : ∀ v ∉ S, ‖e v‖ = 1) (s : ℂ) (hs : 2 < s.re) : ∃ L : ℂ, L ≠ 0 ∧ HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial (γ u) (e u * qs u.1 s))⁻¹) L := by
  obtain ⟨h1, h2⟩ := hlog k S (fun v => (γ v).map (e v * ·))
  have h3 := h1 n 1 ((2 + s.re) / 2) (fun v hv => ⟨by rw [Multiset.card_map]; exact (h v hv).1, fun z hz => by
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, he v hv, one_mul, Real.rpow_one]; exact (h v hv).2 z' hz'⟩) (by linarith)
  have h4 := (h2 _ h3).2.2 s (by linarith)
  simp only [eulerPoly_map_mul] at h4
  exact ⟨_, Complex.exp_ne_zero _, h4⟩
