import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.ExponentArithmetic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SortingReducibleStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.BolIdentity (dd2 adjustedList_getD complexChar_ne_zero)

variable {n : ℕ}

theorem lam_congr {μ : Measure ℂ} {c : ℂ} (hl : IsLam (n := n) μ c (lam μ c)) {L M : List CharacterEntry} (h : ∀ i : Fin n, L.getD i 0 = M.getD i 0) :
    lam (n := n) μ c L = lam μ c M := by
  rw [hl.nrm L, hl.nrm M]
  congr 1
  unfold auxiliaryItem₄
  congr 1
  funext i; rw [h i]

theorem inducedSpace_congr (lst : ExponentListShiftRules) {L M : List CharacterEntry} (h : ∀ i : Fin n, L.getD i 0 = M.getD i 0) : NormalisedPrincipalSeries (𝕜 := ℂ) (n := n) L = NormalisedPrincipalSeries M :=
  (lst n M 0 0 0 0).2.2.2.2.2.2 ℂ L (fun i hi => h ⟨i, hi⟩)

theorem shiftExponents_getD (lst : ExponentListShiftRules) (L : List CharacterEntry) (z : Fin n → ℂ) (i : Fin n) : (auxiliaryItem₄ L z).getD i 0 = ((L.getD i 0).1, (L.getD i 0).2 + z i) :=
  (lst n L z 0 0 0).2.1 i

theorem shl_zero_smul_getD (lst : ExponentListShiftRules) (L : List CharacterEntry) (v : Fin n → ℂ) (i : Fin n) : (auxiliaryItem₄ L ((0 : ℂ) • v)).getD i 0 = L.getD i 0 := by
  rw [shiftExponents_getD lst]; simp

theorem k1 (lst : ExponentListShiftRules) {p q : Fin n} (hne : p ≠ q) {L₁ L : List CharacterEntry} (hsw : ∀ i : Fin n, L₁.getD (Equiv.swap p q i) 0 = L.getD i 0) (s : ℂ) (i : Fin n) :
    (swL n p q (parameterCoordinateLine L₁ p s)).getD i 0 = (auxiliaryItem₄ L (s • (Pi.single q 1 : Fin n → ℂ))).getD i 0 := by
  rw [swapExponents_getD, parameterCoordinateLine, shiftExponents_getD lst, shiftExponents_getD lst, hsw i]
  congr 2
  simp only [Pi.smul_apply, Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

theorem chi_eq (lst : ExponentListShiftRules) {p q : Fin n} (hne : p ≠ q) {L₁ L : List CharacterEntry} (hsw : ∀ i : Fin n, L₁.getD (Equiv.swap p q i) 0 = L.getD i 0) (s : ℂ) :
    (parameterCoordinateLine L₁ p s).getD p 0 - (parameterCoordinateLine L₁ p s).getD q 0 = ((L.getD q 0 - L.getD p 0).1, (L.getD q 0 - L.getD p 0).2 + s) := by
  have h1 := hsw q
  have h2 := hsw p
  rw [Equiv.swap_apply_right] at h1
  rw [Equiv.swap_apply_left] at h2
  rw [parameterCoordinateLine, shiftExponents_getD lst, shiftExponents_getD lst, h1, h2]
  refine Prod.ext ?_ ?_
  · simp
  · simp [hne.symm]; ring

theorem Ctk_II_of_isEl (ellc : SimpleRootFunctionalBounded) {μ : Measure ℂ} (c : ℂ) {p q : Fin n} {ρ : ℝ → ℝ} (hμ : IsSelfDualMeasure μ) (hpq : p.val + 1 = q.val) (hρ : IsNormalizedRadialCutoff μ ρ) (M : List CharacterEntry) (χ : CharacterEntry)
    {ℓ : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] ℂ} (hℓ : IsSimpleRootFunctional μ p q ρ χ ℓ) : Ctk (NormalisedPrincipalSeries M) ℓ := by
  obtain ⟨N, C, h⟩ := ellc ℂ μ n c p q ρ hμ hpq hρ M (|(χ.1 : ℝ)| + ‖χ.2‖)
  refine ⟨N, C, fun f hf B hB => ?_⟩
  rw [hℓ f hf.1]
  refine h M (fun i _ => ⟨rfl, ?_⟩) χ (by linarith [norm_nonneg χ.2]) (by linarith [abs_nonneg (χ.1 : ℝ)]) f hf B hB
  simp; positivity

theorem lim_id (lG lF E r : ℂ → ℂ) (hG : Continuous lG) (hF : Continuous lF) (hE : Continuous E) (r0 : r 0 = 0) (hr : deriv r 0 ≠ 0)
    (hid : ∀ s, s * lG s = E s * r s * lF s) : lG 0 = E 0 * deriv r 0 * lF 0 := by
  have h1 : Tendsto (slope r 0) (𝓝[≠] 0) (𝓝 (deriv r 0)) := hasDerivAt_iff_tendsto_slope.1 (differentiableAt_of_deriv_ne_zero hr).hasDerivAt
  have hn : ∀ {f : ℂ → ℂ}, Continuous f → Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := fun hf => hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T1 := ((hn hE).mul h1).mul (hn hF)
  refine tendsto_nhds_unique (hn hG) (T1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : s ≠ 0 := hs
  rw [slope_def_field, r0, sub_zero, sub_zero]
  have := hid s
  field_simp
  linear_combination -this

end GeneralLinearForms.Proofs₂.SortingReducibleStep
