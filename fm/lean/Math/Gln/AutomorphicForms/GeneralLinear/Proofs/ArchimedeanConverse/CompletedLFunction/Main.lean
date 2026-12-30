import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CompletedLFunction.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart (sd_vol rightTranslate_mem_induced wf_tr)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

theorem exists_finiteOrder_eq_on_halfPlane (hfo : FiniteOrderInStripsRules) (hzdu : DualLocalIntegralEqIntegralOfDuals) (hfoq : FiniteOrderInStripsOfMulExpType) (hcut : CutoffWhittakerIntegral)
    {m : ℕ} {ν : Measure (GL (Fin m) ℝ)} (hν : NuK ν) {ZB : ℂ → ℂ} {β : (k →+* ℂ) → List CharacterEntry} {𝒢 : Set ((k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)}
    (hG : TestFamilyConditions β 𝒢) (hct : ∃ σ : ℝ, ContinuousOn ZB {s | σ < s.re})
    (W : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) (hW : ∀ τ, W τ (wl m) ≠ 0) (wt : ∀ τ, IsWhittakerTypeWithGauges (-1) (W τ))
    (hE : ∀ w ∈ 𝒢, ∃ E : ℂ → ℂ, IsEntireBoundedInStrips E ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E (1 - s) = ZB s * ∏ τ, zd volume ν (w τ) (W τ) (1 - s)) :
    ∃ Λ', IsEntireFiniteOrderInStrips Λ' ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ' s = ZB s := by
  choose E bs eB using hE
  have hn : ∀ s₁ : ℂ, ∃ i : {w // w ∈ 𝒢 ∧ ∀ τ, Gd (fun s => ze volume ν m.le_succ (dl (w τ)) (dl (W τ)) s)},
      ∏ τ, ze volume ν m.le_succ (dl (i.1 τ)) (dl (W τ)) s₁ ≠ 0 := by
    intro s₁
    have := fun τ => cutB ν hcut hν (dl (W τ)) s₁ (continuous_dl_and_conj_dl_uni_mul (wt τ)).1 (continuous_dl_and_conj_dl_uni_mul (wt τ)).2 (by
      show W τ (wl m * transposeInverse₃ 1) ≠ 0
      have : transposeInverse₃ (1 : GL (Fin m) ℝ) = 1 := Units.ext (by simp [transposeInverse₃])
      rw [this, mul_one]; exact hW τ)
    choose ε ε0 Hε using this
    obtain ⟨e, e0, he⟩ := low ε ε0
    obtain ⟨w, hw, a, ha⟩ := hG.existsRestrictionEq e e0
    have key : ∀ τ, Gd (fun s => ze volume ν m.le_succ (dl (w τ)) (dl (W τ)) s) ∧ ze volume ν m.le_succ (dl (w τ)) (dl (W τ)) s₁ ≠ 0 := fun τ => by
      obtain ⟨ct, c, c0, hc⟩ := ha τ
      exact Hε τ (dl (w τ)) (a τ) c (cutoff_mono₂ (he τ) ct) c0 hc
    exact ⟨⟨w, hw, fun τ => (key τ).1⟩, Finset.prod_ne_zero_iff.2 fun τ _ => (key τ).2⟩
  obtain ⟨Λ, fo, _, h⟩ := core hfo hfoq (fun (i : {w // w ∈ 𝒢 ∧ ∀ τ, Gd (fun s => ze volume ν m.le_succ (dl (w τ)) (dl (W τ)) s)}) s => E i.1 i.2.1 (1 - s))
    (fun i s => ∏ τ, ze volume ν m.le_succ (dl (i.1 τ)) (dl (W τ)) s) ZB (fun i => bs_comp_one_sub (bs _ _)) (fun i => (isEntireOfExponentialType_prod _ i.2.2).1) (fun i => (isEntireOfExponentialType_prod _ i.2.2).2) hn
    (fun i => by
      obtain ⟨σ, h⟩ := eB i.1 i.2.1
      refine ⟨σ, fun s hs => (h s hs).trans ?_⟩
      congr 1
      exact Finset.prod_congr rfl fun τ _ => (hzdu ℝ volume inferInstance m ν hν (i.1 τ) (W τ) s).1) hct
  exact ⟨Λ, fo, h⟩

theorem main : ConverseTheoremPreliminaries.FiniteOrderInStripsRules → ArchimedeanWhittaker.St_wf → ArchimedeanParameters.St_nz → ArchimedeanRankinSelberg.St_P5 → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → DualLocalIntegralEqIntegralOfDuals → FiniteOrderInStripsOfMulExpType → CutoffWhittakerIntegral → FinitePartFunctionalEquation := by
  intro hfo hwf hnz hP5 heb hzdu hfoq hcut k _ _ _ _ A m ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB β L 𝒢 𝒰 hν hZs hG hFE hL hcs hsat hK
  have hz : ∀ τ, ∃ F ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := m) (L τ), Wf volume (-1) (L τ) F 1 ≠ 0 := fun τ =>
    hnz ℝ volume sd_vol m (-1) (L τ) (by norm_num) (hL τ)
  choose F hF hW using hz
  obtain ⟨v, hv⟩ := vb hwf A h0 φ hφ S M b κ' L 𝒰 hcs hsat hK F hF 1 (fun τ => by rw [map_one]; exact hW τ)
  obtain ⟨Λ, hΛ⟩ := exists_isEntireWithFunctionalEquation hfo hP5 heb hfoq hcut hν hG hL hZs.ct F hF hW hv.2.2.2.2 (eqs hZs hG hFE hv)
  have hW2 : ∀ τ, Wf volume (-1) (L τ) (fun x => F τ (x * wl m)) (wl m) ≠ 0 := fun τ => by
    rw [wf_tr, GeneralLinearForms.Proofs₂.LongWeylElement.longWeylElement_mul_self]; exact hW τ
  obtain ⟨v2, hv2⟩ := vb hwf A h0 φ hφ S M b κ' L 𝒰 hcs hsat hK (fun τ x => F τ (x * wl m)) (fun τ => rightTranslate_mem_induced (hF τ) _) (wl m)
    (fun τ => by rw [realComponent_longWeyl]; exact hW2 τ)
  obtain ⟨σc, _, cB⟩ := hZs.ct
  obtain ⟨Λ', h'⟩ := exists_finiteOrder_eq_on_halfPlane hfo hzdu hfoq hcut hν hG ⟨σc, cB⟩ (fun τ => Wf volume (-1) (L τ) (fun x => F τ (x * wl m))) hW2 hv2.2.2.2.2
    (fun w hw => by
      obtain ⟨E, bs, _, h⟩ := eqs hZs hG hFE hv2 w hw
      exact ⟨E, bs, h⟩)
  exact ⟨Λ, Λ', hΛ, h'⟩

end GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
