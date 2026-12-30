import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SelfDualMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (ex Rep curve1 ex_zero)

theorem ex_add {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) : ex X (t + s) = ex X t * ex X s := by
  apply Units.ext
  show NormedSpace.exp (((t + s : ℝ) : ℝ) • X) = NormedSpace.exp ((t : ℝ) • X) * NormedSpace.exp ((s : ℝ) • X)
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left t |>.smul_right s)

theorem lie_has {H : Type} [Group H] {n : ℕ} (j : GL (Fin n) ℝ →* H) (v : H → ℂ) (hs : SmoothAt j v) (X : Matrix (Fin n) (Fin n) ℝ) (g : H) :
    HasDerivAt (fun t : ℝ => v (g * j (ex X t))) (lie j X v g) 0 := by
  obtain ⟨Φ, h1, h2⟩ := hs g
  have H : Rep (fun h => v (g * j h)) Φ := ⟨h1, h2⟩
  have h3 := H.chain (curve1 1 X)
  simp only [one_mul] at h3
  have := h3.differentiableAt.hasDerivAt
  exact this

theorem ode {H : Type} [Group H] {n : ℕ} (j : GL (Fin n) ℝ →* H) (v : H → ℂ) (hs : SmoothAt j v) (X : Matrix (Fin n) (Fin n) ℝ) (z : ℂ)
    (hz : ∀ g, lie j X v g = z * v g) (g : H) (t : ℝ) : v (g * j (ex X t)) = exp (z * t) * v g := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => v (g * j (ex X t))) (z * v (g * j (ex X t))) t := by
    intro t
    have h := lie_has j v hs X (g * j (ex X t))
    rw [hz] at h
    have h2 : HasDerivAt (fun u : ℝ => v (g * j (ex X t) * j (ex X (u - t)))) (z * v (g * j (ex X t))) t := by
      exact HasDerivAt.comp_sub_const t t (f := fun u : ℝ => v (g * j (ex X t) * j (ex X u))) (by simpa using h)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    show v (g * j (ex X u)) = v (g * j (ex X t) * j (ex X (u - t)))
    rw [mul_assoc, ← map_mul, ← ex_add]; simp
  have hk : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-(z * t)) * v (g * j (ex X t))) 0 t := by
    intro t
    have e1 : HasDerivAt (fun t : ℝ => exp (-(z * t))) (exp (-(z * t)) * (-(z * 1))) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul z).neg).cexp
    have := e1.mul (hd t)
    have e : exp (-(z * t)) * (-(z * 1)) * v (g * j (ex X t)) + exp (-(z * t)) * (z * v (g * j (ex X t))) = 0 := by ring
    rw [e] at this
    exact this
  have hc := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt) (fun t => (hk t).deriv) t 0
  simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, one_mul, ex_zero, map_one, mul_one] at hc
  rw [← hc, ← mul_assoc, ← exp_add]; simp

theorem re0 {H : Type} [Group H] {n : ℕ} (hn : n = 1) (j : GL (Fin n) ℝ →* H) (v : H → ℂ) (C : ℝ) (hC : ∀ g, ‖v g‖ ≤ C) (z : ℂ)
    (hI : InfAt j v {z}) (g₀ : H) (h0 : v g₀ ≠ 0) : z.re = 0 := by
  subst hn
  obtain ⟨-, hs, hc⟩ := hI
  have hz : ∀ g, lie j (single 0 0 1) v g = z * v g := by
    intro g
    have := hc 0 g
    have l0 : lie j (0 : Matrix (Fin 1) (Fin 1) ℝ) v g = 0 := by simp [lie]
    simpa [capelli, elementaryLieDerivative, List.finRange_succ, l0] using this
  have hb : ∀ t : ℝ, Real.exp (z.re * t) * ‖v g₀‖ ≤ C := fun t => by
    have := hC (g₀ * j (ex (single 0 0 1) t))
    rw [ode j v hs _ z hz, norm_mul, Complex.norm_exp] at this
    simpa using this
  have hp : 0 < ‖v g₀‖ := norm_pos_iff.2 h0
  by_contra hne
  have h1 := hb ((C / ‖v g₀‖) / z.re)
  rw [mul_div_cancel₀ _ hne] at h1
  have h2 := Real.add_one_lt_exp (x := C / ‖v g₀‖)
  have hC0 : 0 < C := lt_of_lt_of_le hp (hC g₀)
  have h3 : C / ‖v g₀‖ < Real.exp (C / ‖v g₀‖) := by
    have := h2 (by positivity); linarith
  have := (div_lt_iff₀ hp).1 h3
  linarith

end GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
