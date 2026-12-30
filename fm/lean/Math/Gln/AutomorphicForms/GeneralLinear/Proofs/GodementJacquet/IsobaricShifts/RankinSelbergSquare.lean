import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.GodementJacquet.RankinSelbergSquare
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem lw_mul_conj_eq_ofReal_norm {k : Type} [Field k] [NumberField k] (hq2 : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (a : Sys k) (p : PlaceExponentPair k) :
    lw S (fun p => ps 1 a p * conj (ps 1 a p)) p = ((‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖ : ℝ) : ℂ) := by
  unfold lw
  split_ifs
  · simp
  · dsimp only
    rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (Complex.normSq_nonneg _) (Real.log_nonneg (by linarith [hq2 p.1]))

theorem main : DirichletAnalysis.St_pole → DirichletAnalysis.St_landau → NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → EulerProductPoles.St_pair → St_sq := by
  intro _ hL hq hok hP k _ _ S a ha s hs
  have hq2 : ∀ v : Pl k, 2 ≤ q v := (hq k).1
  have hQ : ∀ p : PlaceExponentPair k, 1 < Qp p := fun p => one_lt_pow₀ (by linarith [hq2 p.1]) p.2.ne_zero
  obtain ⟨g, hg, hsum⟩ : GeneralLinearForms.DirichletAnalysis.PoleOn Qp (Set.Ici 1) (lw S fun p => ps 1 a p * conj (ps 1 a p))
      (if EqOff S a a then 1 else 0) := hP satakeSystemTheory hok k S a a ha ha
  set c : ℂ := if EqOff S a a then 1 else 0
  have hana : ∀ x : ℝ, 1 < x → AnalyticAt ℂ (fun z : ℂ => g z + c / (z - 1)) x := by
    intro x hx
    refine (hg x (Set.mem_Ici.mpr hx.le)).add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) ?_)
    show (x : ℂ) - 1 ≠ 0
    rw [sub_ne_zero]; exact_mod_cast hx.ne'
  have hev : ∀ᶠ x : ℝ in atTop, HasSum (fun p => ((‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖ * Qp p ^ (-x) : ℝ) : ℂ))
      ((fun z : ℂ => g z + c / (z - 1)) x) := by
    filter_upwards [hsum] with x hx
    have he : (fun p => ((‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖ * Qp p ^ (-x) : ℝ) : ℂ)) =
        fun p => lw S (fun p => ps 1 a p * conj (ps 1 a p)) p * ((Qp p ^ (-x) : ℝ) : ℂ) := by
      funext p; rw [Complex.ofReal_mul, ← lw_mul_conj_eq_ofReal_norm hq2 S a p]
    rw [he]; exact hx
  have h := hL (PlaceExponentPair k) Qp (fun p => ‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖) _ 1 hQ (fun p => norm_nonneg _) hana hev s hs
  exact Complex.summable_ofReal.mp h.summable

end GeneralLinearForms.GodementJacquet.RankinSelbergSquare
