import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalReproducingKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem solve {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hsym : ∀ x y, B x y = B y x) (lam : V →ₗ[ℂ] ℂ) (hk : ∀ x, (∀ y, B x y = 0) → lam x = 0) : ∃ c, ∀ y, B c y = lam y := by
  have h1 : lam ∈ (LinearMap.ker B).dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 fun x hx =>
    hk x fun y => by rw [LinearMap.mem_ker.1 hx]; rfl
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
  obtain ⟨ξ, hξ⟩ := h1
  obtain ⟨c, rfl⟩ := (Module.evalEquiv ℂ V).surjective ξ
  refine ⟨c, fun y => ?_⟩
  rw [hsym, ← hξ]
  simp [LinearMap.dualMap_apply]

variable {ν : Measure (GL (Fin n) ℝ)}

theorem int_cont (hν : IsHaarProbabilityOn (OO n) ν) (hc : IsCompact (OO n : Set (GL (Fin n) ℝ))) (f : GL (Fin n) ℝ → ℂ) (hf : Continuous f) :
    Integrable f ν := by
  have := hν.prob
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hν.ae.mono fun κ hκ => hC κ hκ)

theorem zero_of_int (hν : IsHaarProbabilityOn (OO n) ν) (hc : IsCompact (OO n : Set (GL (Fin n) ℝ))) (f : GL (Fin n) ℝ → ℂ) (hf : Continuous f)
    (h0 : ∫ κ, f κ * conj (f κ) ∂ν = 0) : ∀ κ ∈ OO n, f κ = 0 := by
  have e1 : (fun κ => f κ * conj (f κ)) = fun κ => ((‖f κ‖ ^ 2 : ℝ) : ℂ) := by
    funext κ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e1, integral_complex_ofReal] at h0
  have h1 : ∫ κ, ‖f κ‖ ^ 2 ∂ν = 0 := by exact_mod_cast h0
  have hi : Integrable (fun κ => ‖f κ‖ ^ 2) ν := by
    have := int_cont hν hc (fun κ => ((‖f κ‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (hf.norm.pow 2))
    exact this.re
  have h2 := (integral_eq_zero_iff_of_nonneg (fun κ => sq_nonneg _) hi).1 h1
  intro κ hκ
  by_contra hne
  have h3 := hν.pos {x | f x ≠ 0} (isOpen_ne_fun hf continuous_const) ⟨κ, hκ, hne⟩
  have h4 : ν {x | f x ≠ 0} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h2)
    show ¬ (‖f x‖ ^ 2 = 0)
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [h4] at h3
  exact lt_irrefl _ h3

theorem int_left (hν : IsHaarProbabilityOn (OO n) ν) (κ₀ : GL (Fin n) ℝ) (h0 : κ₀ ∈ OO n) (f : GL (Fin n) ℝ → ℂ) (hf : Continuous f) :
    ∫ κ, f (κ₀ * κ) ∂ν = ∫ κ, f κ ∂ν := by
  have hm : Measurable fun κ : GL (Fin n) ℝ => κ₀ * κ := (continuous_const.mul continuous_id).measurable
  conv_rhs => rw [← (hν.inv κ₀ h0).1]
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]

end GeneralLinearForms.GodementJacquet.OrthogonalReproducingKernel
