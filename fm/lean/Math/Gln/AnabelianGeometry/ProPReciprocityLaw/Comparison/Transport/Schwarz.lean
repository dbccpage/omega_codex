import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Base
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Derivations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries MumfordTateTateForms.LG Function Topology Holomorphic

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {y : Fin n → ℂ} {u : Fin g → ℂ}
  {G : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}

variable (Φ) in
def tangent (ν : Fin n) (y : Fin n → ℂ) : Fin n → ℂ := fderiv ℂ (Φ.sec y) 0 (Pi.single ν 1)

theorem partialDeriv_comp_section (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) {F : Fn n} (hF : DifferentiableAt ℂ F y) (ν : Fin n) :
    MumfordTateTateForms.partialDerivAt ν (fun ξ => F (Φ.sec y ξ)) 0 = fderiv ℂ F y (tangent Φ ν y) := by
  obtain ⟨h, h0, -⟩ := hΦ.chart.2 y hy
  rw [MumfordTateTateForms.partialDerivAt, ← comp_def F, fderiv_comp 0 (by rwa [h0]) h.differentiableAt, h0]
  rfl

theorem fderiv_base (h : AnalyticAt ℂ (uncurry G) (y, u)) (v : Fin n → ℂ) :
    fderiv ℂ (G · u) y v = fderiv ℂ (uncurry G) (y, u) (v, 0) := by
  have := h.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℂ) y u)
  exact DFunLike.congr_fun this.fderiv v

theorem partialDeriv_fibre (h : AnalyticAt ℂ (uncurry G) (y, u)) (k : Fin g) :
    MumfordTateTateForms.partialDerivAt k (G y) u = fderiv ℂ (uncurry G) (y, u) (0, Pi.single k 1) :=
  congrArg (· (Pi.single k 1))
    (h.differentiableAt.hasFDerivAt.comp u (hasFDerivAt_prodMk_right y u)).fderiv

theorem fderiv_base_eventuallyEq (h : AnalyticAt ℂ (uncurry G) (y, u)) (v : Fin n → ℂ) :
    (uncurry fun y u => fderiv ℂ (G · u) y v) =ᶠ[𝓝 (y, u)] fun w => fderiv ℂ (uncurry G) w (v, 0) :=
  h.eventually_analyticAt.mono fun _ h => fderiv_base h v

theorem partialDeriv_fibre_eventuallyEq (h : AnalyticAt ℂ (uncurry G) (y, u)) (k : Fin g) :
    (uncurry fun y => MumfordTateTateForms.partialDerivAt k (G y)) =ᶠ[𝓝 (y, u)]
      fun w => fderiv ℂ (uncurry G) w (0, Pi.single k 1) :=
  h.eventually_analyticAt.mono fun _ h => partialDeriv_fibre h k

theorem analyticAt_fderiv_base (h : AnalyticAt ℂ (uncurry G) (y, u)) (v : Fin n → ℂ) :
    AnalyticAt ℂ (uncurry fun y u => fderiv ℂ (G · u) y v) (y, u) :=
  (((ContinuousLinearMap.apply ℂ ℂ (v, (0 : Fin g → ℂ))).analyticAt _).comp h.fderiv).congr
    (fderiv_base_eventuallyEq h v).symm

theorem analyticAt_partialDeriv_fibre (h : AnalyticAt ℂ (uncurry G) (y, u)) (k : Fin g) :
    AnalyticAt ℂ (uncurry fun y => MumfordTateTateForms.partialDerivAt k (G y)) (y, u) :=
  (((ContinuousLinearMap.apply ℂ ℂ ((0 : Fin n → ℂ), (Pi.single k 1 : Fin g → ℂ))).analyticAt _).comp
    h.fderiv).congr (partialDeriv_fibre_eventuallyEq h k).symm

theorem analyticAt_foldr (h : AnalyticAt ℂ (uncurry G) (y, u)) (s : List (Fin g)) :
    AnalyticAt ℂ (uncurry fun y => s.foldr MumfordTateTateForms.partialDerivAt (G y)) (y, u) := by
  induction s with
  | nil => exact h
  | cons k s ih => exact analyticAt_partialDeriv_fibre ih k

theorem fderiv_partialDeriv_schwarz (h : AnalyticAt ℂ (uncurry G) (y, u)) (v : Fin n → ℂ) (k : Fin g) :
    fderiv ℂ (fun y => MumfordTateTateForms.partialDerivAt k (G y) u) y v = MumfordTateTateForms.partialDerivAt k (fun u => fderiv ℂ (G · u) y v) u := by
  rw [fderiv_base (analyticAt_partialDeriv_fibre h k), partialDeriv_fibre (analyticAt_fderiv_base h v),
    (partialDeriv_fibre_eventuallyEq h k).fderiv_eq, (fderiv_base_eventuallyEq h v).fderiv_eq]
  simp only [fderiv_clm_apply h.fderiv.differentiableAt (differentiableAt_const _)]
  simpa using h.contDiffAt.isSymmSndFDerivAt_of_omega (v, 0) (0, Pi.single k 1)

theorem fderiv_foldr (h : ∀ u, AnalyticAt ℂ (uncurry G) (y, u)) (v : Fin n → ℂ) (s : List (Fin g)) :
    (fun u => fderiv ℂ (fun y => s.foldr MumfordTateTateForms.partialDerivAt (G y) u) y v) =
      s.foldr MumfordTateTateForms.partialDerivAt fun u => fderiv ℂ (G · u) y v := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [List.foldr_cons, ← ih]
    exact funext fun u => fderiv_partialDeriv_schwarz (analyticAt_foldr (h u) s) v k

theorem exists_series (hΦ : Φ.Fam l) (h : ∀ y ∈ Φ.T, ∀ u, AnalyticAt ℂ (uncurry G) (y, u)) :
    ∃ f : MvPowerSeries (Fin g) (Holomorphic hΦ), ∀ y : Φ.T, map (value hΦ y) f = MumfordTateTateForms.tc (G y) ∧
      ∀ ν, map (value hΦ y) (mapDeriv (Holomorphic.deriv hΦ ν) f) =
        MumfordTateTateForms.tc fun u => fderiv ℂ (G · u) y (tangent Φ ν y) := by
  have an (s : List (Fin g)) : AnalyticOnNhd ℂ (fun y => s.foldr MumfordTateTateForms.partialDerivAt (G y) 0) Φ.T := fun y hy =>
    (analyticAt_foldr (h y hy 0) s).curry_left
  have an' (d) : AnalyticOnNhd ℂ (fun y => coeff d (MumfordTateTateForms.tc (G y))) Φ.T := fun y hy =>
    (an _ y hy).div_const
  refine ⟨fun d => of hΦ _ (an' d), fun y => ⟨rfl, fun ν => MvPowerSeries.ext fun d => ?_⟩⟩
  refine (value_deriv (F := fun y => coeff d (MumfordTateTateForms.tc (G y))) (value_of · (an' d)) ν y).trans ?_
  rw [partialDeriv_comp_section hΦ y.2 (an' d y y.2).differentiableAt]
  simp only [MumfordTateTateForms.coeff_taylorSeries_apply, ← fderiv_foldr (h y y.2), div_eq_inv_mul]
  rw [fderiv_const_mul (an _ y y.2).differentiableAt]
  rfl

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
