import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.FunctionalNonzero

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetSwapFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition (nN_val nM continuous_unipotentMatrix₄)
open GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant (continuous_addChar_rclike norm_addChar_apply ctk)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : ExponentListShiftRules → St_flat → ArchimedeanWhittaker.St_lam → St_ell → SimpleRootFunctionalBorelLaw → SimpleRootFunctionalBounded → BorelFunctionalIntertwiningMap → JacquetFunctionalProportional → IntertwiningMapHolomorphic → St_big1 → ExistsBumpNonzeroIntegral → St_cst → SimpleRootConstantFormula := by
  intro _ flat slam ell bt ellc ind1 ind2 mph big1 _ cst 𝕜 _ _ _ μ n c p q ρ hSD hc hpq hρ L₀
  have hμ := hSD.1
  have hL : IsLam (n := n) μ c (lam μ c) := slam 𝕜 μ n c hSD hc
  have hne : p ≠ q := fun h => by rw [h] at hpq; omega
  obtain ⟨e, ε, hε, H⟩ := cst 𝕜 μ n c p q ρ hSD hc hpq hρ hL (auxiliaryItem₄ L₀ (0 : Fin n → ℂ))
  refine ⟨e, ε, hε, fun L ℓ a h1 hℓ ha => ?_⟩
  set χ : CharacterEntry := L.getD p 0 - L.getD q 0 with hχ
  have hex : ∀ s : ℂ, ∃ l, IsSimpleRootFunctional μ p q ρ ((parameterCoordinateLine L p s).getD p 0 - (parameterCoordinateLine L p s).getD q 0) l ∧ (s = 0 → l = ℓ) := by
    intro s
    by_cases hs : s = 0
    · refine ⟨ℓ, ?_, fun _ => rfl⟩
      rw [chi_s L p q hne, hs, add_zero]; exact hℓ
    · obtain ⟨l, hl⟩ := ell 𝕜 μ n c p q ρ ((parameterCoordinateLine L p s).getD p 0 - (parameterCoordinateLine L p s).getD q 0) hSD hpq hρ
      exact ⟨l, hl, fun h => absurd h hs⟩
  choose ls hls hls0 using hex
  have hct : ∀ s, Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (parameterCoordinateLine L p s)) (ls s) := fun s => ctk ellc μ c p q ρ hSD hpq hρ _ _ _ (hls s)
  have hbt : ∀ s, IsBorelEquivariantFunctional (swL n p q (parameterCoordinateLine L p s)) (NormalisedPrincipalSeries (parameterCoordinateLine L p s)) (ls s) := fun s => bt 𝕜 μ n c p q ρ hSD hpq hρ _ _ (hls s)
  have hin : ∀ s, ∃ a : ℂ, ∀ f ∈ NormalisedPrincipalSeries (parameterCoordinateLine L p s), lam μ c (swL n p q (parameterCoordinateLine L p s)) (functionalRightTranslate (ls s) f) = a * lam μ c (parameterCoordinateLine L p s) f := by
    intro s
    obtain ⟨a, h⟩ := ind2 𝕜 μ n c (parameterCoordinateLine L p s) (swL n p q (parameterCoordinateLine L p s)) (ls s) hSD hc (hct s) (hbt s)
    exact ⟨a, fun f hf => (h f hf).1⟩
  choose as has using hin
  obtain ⟨f₀, hf₀, hnz⟩ := nz big1 μ c hL L
  obtain ⟨F, hF, hF0, hFm, -⟩ := flat 𝕜 n L (Pi.single p 1) f₀ hf₀
  have hG : HS fun s => functionalRightTranslate (ls s) (F s) := mph 𝕜 μ n c p q ρ hSD hpq hρ L F ls hF hFm hls
  have hGm : ∀ s, functionalRightTranslate (ls s) (F s) ∈ NormalisedPrincipalSeries (auxiliaryItem₄ (swL n p q L) (s • (Pi.single q 1 : Fin n → ℂ))) := fun s => by
    rw [← swL_lnp_eq_shl_swL]; exact (ind1 𝕜 n _ _ (ls s) (hct s) (hbt s) (F s) (hFm s)).1
  have dΛ := hL.hol (swL n p q L) (Pi.single q 1) _ hG.1 hGm
  have dN := hL.hol L (Pi.single p 1) F hF.1 hFm
  have dE := E_diff χ.1 χ.2 ε e
  have rel : ∀ s, lam μ c (auxiliaryItem₄ (swL n p q L) (s • (Pi.single q 1 : Fin n → ℂ))) (functionalRightTranslate (ls s) (F s)) =
      as s * lam μ c (auxiliaryItem₄ L (s • (Pi.single p 1 : Fin n → ℂ))) (F s) := fun s => by
    rw [← swL_lnp_eq_shl_swL]; exact has s (F s) (hFm s)
  have strip : ∀ s : ℂ, 0 < (χ.2 + s).re → (χ.2 + s).re < 1 / dd 𝕜 → as s = ε * ArchimedeanWhittaker.ch (-χ.1, 1 - (χ.2 + s)) e * iR 𝕜 (χ.1, χ.2 + s) := by
    intro s s1 s2
    have := H (parameterCoordinateLine L p s) (ls s) (as s) (fun j => ?_) (by rw [chi_s L p q hne]; exact s1) (by rw [chi_s L p q hne]; exact s2) (hls s) (has s)
    · rw [chi_s L p q hne] at this; exact this
    · by_cases hj : j < n
      · have e1 := shiftExponents_getD_val L (s • (Pi.single p 1 : Fin n → ℂ)) ⟨j, hj⟩
        have e2 := shiftExponents_getD_val L₀ (0 : Fin n → ℂ) ⟨j, hj⟩
        simp only at e1 e2
        rw [parameterCoordinateLine, e1, e2]; exact h1 j
      · rw [parameterCoordinateLine, auxiliaryItem₄, auxiliaryItem₄, gF' _ _ (not_lt.1 hj), gF' _ _ (not_lt.1 hj)]
  have hd : (0 : ℝ) < 1 / dd 𝕜 := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    positivity
  set s₁ : ℂ := ((1 / dd 𝕜 / 2 : ℝ) : ℂ) - χ.2 with hs₁
  have hopen : ∀ᶠ s in 𝓝 s₁, 0 < (χ.2 + s).re ∧ (χ.2 + s).re < 1 / dd 𝕜 := by
    have hc' : Continuous fun s : ℂ => (χ.2 + s).re := Complex.continuous_re.comp (continuous_const.add continuous_id)
    have hv : (χ.2 + s₁).re = 1 / dd 𝕜 / 2 := by rw [hs₁]; simp
    exact (hc'.continuousAt.eventually (lt_mem_nhds (by show 0 < (χ.2 + s₁).re; rw [hv]; positivity))).and
      (hc'.continuousAt.eventually (gt_mem_nhds (by show (χ.2 + s₁).re < _; rw [hv]; linarith)))
  have idt := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := s₁) (fun z _ => dΛ.analyticAt z) (fun z _ => (dE.mul dN).analyticAt z) (by
    filter_upwards [hopen] with s hs
    rw [rel s, strip s hs.1 hs.2]; rfl)
  have h0 := congrFun idt 0
  simp only [Pi.mul_apply, zero_smul, add_zero, hF0, hls0 0 rfl, ← hL.nrm] at h0
  rw [ha f₀ hf₀] at h0
  exact mul_right_cancel₀ hnz h0

end GeneralLinearForms.Proofs₂.JacquetSwapFormula
