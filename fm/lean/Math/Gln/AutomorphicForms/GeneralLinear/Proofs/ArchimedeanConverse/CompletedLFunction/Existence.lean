import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CompletedLFunction.LocalFunctionalEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart (sd_vol rightTranslate_mem_induced wf_tr)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

theorem eqs {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {m : ℕ} {ν : Measure (GL (Fin m) ℝ)} {h0 : 0 < m} {φ hφ} {S : Finset (Pl k)} {M b κ'} {sh : G k (m + 1) → ℂ} {a₁ b₁ ZA ZB β 𝒢}
    (hZs : ZetaIntegralFiniteParts₃ A ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB) (hG : TestFamilyConditions β 𝒢) (hFE : FEg A ⟨m, h0, φ, hφ⟩ S M b κ' sh a₁ b₁ 𝒢) {v W'}
    (hv : IsFormWithFactoredWhittaker A ⟨m, h0, φ, hφ⟩ S M b κ' v W') : ∀ w ∈ 𝒢, ∃ E : ℂ → ℂ, IsEntireBoundedInStrips E ∧
      (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E s = ZA s * ∏ τ, ze volume ν m.le_succ (w τ) (W' τ) s) ∧
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E (1 - s) = ZB s * ∏ τ, zd volume ν (w τ) (W' τ) (1 - s) := by
  intro w hw
  obtain ⟨E, σ, bs, h⟩ := hFE w hw v W' hv
  obtain ⟨σ1, h1⟩ := hZs.r v W' w hv (fun τ => (hG.wc w hw τ).1)
  obtain ⟨σ2, h2⟩ := hZs.l v W' w hv (fun τ => (hG.wc w hw τ).1)
  exact ⟨E, bs, ⟨max σ σ1, fun s hs => (h s ((le_max_left _ _).trans_lt hs)).1.trans (h1 s ((le_max_right _ _).trans_lt hs)).2⟩,
    ⟨max σ σ2, fun s hs => (h s ((le_max_left _ _).trans_lt hs)).2.trans (h2 s ((le_max_right _ _).trans_lt hs)).2⟩⟩

theorem isEntireOfExponentialType_prod {ι : Type} [Fintype ι] (f : ι → ℂ → ℂ) (h : ∀ i, Gd (f i)) : Gd fun s => ∏ i, f i s :=
  ⟨Differentiable.fun_finset_prod fun i _ => (h i).1, exp_prod f fun i => (h i).2⟩

theorem exists_isEntireWithFunctionalEquation (hfo : FiniteOrderInStripsRules) (hP5 : St_P5) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hfoq : FiniteOrderInStripsOfMulExpType) (hcut : CutoffWhittakerIntegral)
    {m : ℕ} {ν : Measure (GL (Fin m) ℝ)} (hν : NuK ν) {ZA ZB : ℂ → ℂ} {β L : (k →+* ℂ) → List CharacterEntry} {𝒢 : Set ((k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)}
    (hG : TestFamilyConditions β 𝒢) (hL : ∀ τ, (L τ).length = m) (hct : ∃ σ : ℝ, ContinuousOn ZA {s | σ < s.re} ∧ ContinuousOn ZB {s | σ < s.re})
    (F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) (hF : ∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) (hW : ∀ τ, Wf volume (-1) (L τ) (F τ) 1 ≠ 0) (wt : ∀ τ, IsWhittakerTypeWithGauges (-1) (Wf volume (-1) (L τ) (F τ)))
    (hE : ∀ w ∈ 𝒢, ∃ E : ℂ → ℂ, IsEntireBoundedInStrips E ∧
      (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E s = ZA s * ∏ τ, ze volume ν m.le_succ (w τ) (Wf volume (-1) (L τ) (F τ)) s) ∧
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E (1 - s) = ZB s * ∏ τ, zd volume ν (w τ) (Wf volume (-1) (L τ) (F τ)) (1 - s)) :
    ∃ Λ, IsEntireWithFunctionalEquation (m := m) β L ZA ZB Λ := by
  obtain ⟨σc, cA, cB⟩ := hct
  choose E bs eA eB using hE
  have hn : ∀ s₁ : ℂ, ∃ i : {w // w ∈ 𝒢 ∧ ∀ τ, Gd (fun s => ze volume ν m.le_succ (w τ) (Wf volume (-1) (L τ) (F τ)) s)},
      ∏ τ, ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) s₁ ≠ 0 := by
    intro s₁
    have := fun τ => cutA ν hcut hν (Wf volume (-1) (L τ) (F τ)) s₁ (wt τ).1 (wt τ).2.1 (hW τ)
    choose ε ε0 Hε using this
    obtain ⟨e, e0, he⟩ := low ε ε0
    obtain ⟨w, hw, a, ha⟩ := hG.cut e e0
    have key : ∀ τ, Gd (fun s => ze volume ν m.le_succ (w τ) (Wf volume (-1) (L τ) (F τ)) s) ∧ ze volume ν m.le_succ (w τ) (Wf volume (-1) (L τ) (F τ)) s₁ ≠ 0 := fun τ => by
      obtain ⟨ct, c, c0, hc⟩ := ha τ
      exact Hε τ (w τ) (a τ) c (cutoff_mono₂ (he τ) ct) c0 hc
    exact ⟨⟨w, hw, fun τ => (key τ).1⟩, Finset.prod_ne_zero_iff.2 fun τ _ => (key τ).2⟩
  obtain ⟨Λ, fo, hm, σ0, hΛ⟩ := core hfo hfoq (fun i : {w // w ∈ 𝒢 ∧ ∀ τ, Gd (fun s => ze volume ν m.le_succ (w τ) (Wf volume (-1) (L τ) (F τ)) s)} => E i.1 i.2.1)
    (fun i s => ∏ τ, ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) s) ZA (fun i => bs _ _) (fun i => (isEntireOfExponentialType_prod _ i.2.2).1) (fun i => (isEntireOfExponentialType_prod _ i.2.2).2) hn
    (fun i => eA _ _) ⟨σc, cA⟩
  obtain ⟨i, hi⟩ := hn 0
  have hl := fun τ => loc hP5 heb ν hν (β τ) (L τ) (i.1 τ) (hG.len τ) (hL τ) (hG.wc i.1 i.2.1 τ).1.1 (hG.wc i.1 i.2.1 τ).2 (F τ) (hF τ) (i.2.2 τ).1
  choose σl hl using hl
  obtain ⟨σ1, hσ1⟩ := Finite.exists_le σl
  obtain ⟨σ2, h2⟩ := eB i.1 i.2.1
  have r1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const _).sub differentiable_id
  have main := hfo.2.2.2.2 (fun s => Λ (1 - s) * ∏ τ, (characterSignPow ℝ (m + 1) (L τ) * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)))
    (fun s => (∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) * ZB s)
    (fun s => ∏ τ, ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) (1 - s)) (max σc (max σ1 σ2))
    ((isEntireOfExponentialType_prod _ i.2.2).1.comp r1) (fun e => hi (by have := congrFun e 1; simpa using this))
    (((fo.1.comp r1).mul (Differentiable.fun_finset_prod fun τ _ => (differentiable_const _).mul ((heb ℝ _).2.1.comp r1))).continuous.continuousOn)
    (((Differentiable.fun_finset_prod fun τ _ => (heb ℝ _).1.comp r1).continuous.continuousOn).mul (cB.mono fun s (hs : max σc (max σ1 σ2) < s.re) => show σc < s.re from (le_max_left _ _).trans_lt hs))
    (fun s hs => by
      have a1 : σ2 < s.re := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
      have a2 : ∀ τ, σl τ < s.re := fun τ => ((hσ1 τ).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hs
      have e1 := hm i (1 - s)
      have e2 := h2 s a1
      show Λ (1 - s) * (∏ τ, (characterSignPow ℝ (m + 1) (L τ) * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s))) * (∏ τ, ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) (1 - s)) = (∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) * ZB s * ∏ τ, ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) (1 - s)
      calc _ = (Λ (1 - s) * ∏ τ, ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) (1 - s)) * ∏ τ, (characterSignPow ℝ (m + 1) (L τ) * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) := by ring
        _ = ZB s * ∏ τ, (zd volume ν (i.1 τ) (Wf volume (-1) (L τ) (F τ)) (1 - s) * (characterSignPow ℝ (m + 1) (L τ) * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s))) := by
          rw [e1, e2, mul_assoc, ← Finset.prod_mul_distrib]
        _ = ZB s * ∏ τ, (ze volume ν m.le_succ (i.1 τ) (Wf volume (-1) (L τ) (F τ)) (1 - s) * GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) := by
          congr 1; exact Finset.prod_congr rfl fun τ _ => hl τ s (a2 τ)
        _ = _ := by rw [Finset.prod_mul_distrib]; ring)
  exact ⟨Λ, fo, max σ0 (max σc (max σ1 σ2)), fun s hs => ⟨hΛ s ((le_max_left _ _).trans_lt hs), main s ((le_max_right _ _).trans_lt hs)⟩⟩

end GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
