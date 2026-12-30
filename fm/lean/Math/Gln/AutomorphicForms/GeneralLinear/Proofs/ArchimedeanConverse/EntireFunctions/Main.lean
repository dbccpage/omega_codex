import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EntireFunctions.FunctionalEquations
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.WhittakerTranslates
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseEntireFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem dprod {ι : Type} [Fintype ι] (f : ι → ℂ → ℂ) (h : ∀ τ, Differentiable ℂ (f τ)) : Differentiable ℂ fun s => ∏ τ, f τ s := by
  fun_prop

theorem characterSignPow_ne_zero₃ (n : ℕ) (X : List CharacterEntry) : characterSignPow ℝ n X ≠ 0 := by
  unfold characterSignPow
  refine pow_ne_zero _ (List.prod_ne_zero ?_)
  intro h
  obtain ⟨x, _, hx⟩ := List.mem_map.1 h
  refine mul_ne_zero (zpow_ne_zero _ ?_) (exp_ne_zero _) hx
  simp [cc]

theorem le_sum {ι : Type} [Fintype ι] (σ : ι → ℝ) (τ : ι) : σ τ ≤ ∑ τ, |σ τ| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun τ => |σ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ))

theorem main : ConverseTheoremPreliminaries.FiniteOrderInStripsRules → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanRankinSelberg.RealBlockRankinSelbergContinuation → ArchimedeanRankinSelberg.St_gam → ArchimedeanRankinSelberg.ZetaIntegralsHolomorphicFarOut → InducedWhittakerFunctionGrowth → GammaQuotientOfSymmetricExponents → EntireContinuationOfFiniteOrder → ArchimedeanConverse.St_ent := by
  intro hfo heb hUB descentField2 hzhc hwfC hflp hentP k _ _ _ _ A m ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB β L R p Λ Λ' hν hZ hLa hΛ' hZB hR hp hUn ho ho' v F f₀ hV hF hf₀
  choose E σE hEfo hE using fun τ => hUB volume GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart.sd_vol m ν hν (R τ) (hR τ).1 (f₀ τ) (hf₀ τ) (L τ) (hR τ).2.2.1 (hUn τ) (p τ) (hp τ).1 (hp τ).2.1 (hp τ).2.2 (F τ) (hF τ)
  choose u hu using fun τ => descentField2 (R τ) (L τ) (p τ) (hp τ).1 (hp τ).2.1
  obtain ⟨hΛfo, σ1, hΛ1⟩ := hLa
  obtain ⟨σ2, hΛ2⟩ := hZB
  have hc : (∏ τ, characterSignPow ℝ (m + 1) (L τ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => characterSignPow_ne_zero₃ _ _
  have hui : (fun s => (∏ τ, u τ s)⁻¹) = fun s => ∏ τ, (u τ s)⁻¹ := by ext s; rw [Finset.prod_inv_distrib]
  obtain ⟨C1, C2⟩ := core hfo (Λ := Λ) (Λ' := Λ') (a := fun s => ∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) s) (b := fun s => ∏ τ, GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) s)
    (A := fun s => ∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) s) (B := fun s => ∏ τ, GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) s)
    (r := fun s => ∏ τ, rg (lR (tR (R τ) (p τ))) s) (r' := fun s => ∏ τ, rg (lR (dualParameter (tR (R τ) (p τ)))) s) (u := fun s => ∏ τ, u τ s)
    (c := ∏ τ, characterSignPow ℝ (m + 1) (L τ)) (max σ1 σ2) hc hΛfo.1 hΛ'.1 (dprod _ fun τ => (heb ℝ _).1) (dprod _ fun τ => (heb ℝ _).2.1)
    (dprod _ fun τ => (heb ℝ _).1) (dprod _ fun τ => (heb ℝ _).2.1) (dprod _ fun τ => (hfo.2.2.2.1 _).1) (dprod _ fun τ => (hfo.2.2.2.1 _).1)
    (by rw [hui]; exact dprod _ fun τ => (hu τ).2.1.1) (prod_EL_ne_zero _) (prod_EL_ne_zero _) (fun s => Finset.prod_ne_zero_iff.2 fun τ _ => (hu τ).2.2.1 s)
    (fun s hs => by
      have h1 := (hΛ1 s (lt_of_le_of_lt (le_max_left _ _) hs)).2
      rw [Finset.prod_mul_distrib, ← hΛ2 s (lt_of_le_of_lt (le_max_right _ _) hs)] at h1
      exact h1)
    (fun s => by
      simp only [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ _ => hflp (R τ) (β τ) (L τ) (hR τ).2.1 (hR τ).2.2.2 s)
    (fun s => by
      simp only [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ _ => (hu τ).2.2.2 s)
  obtain ⟨Q, hQ, hQΛ⟩ := hentP (∑ τ, lR (tR (R τ) (p τ))) (∑ τ, lR (dualParameter (tR (R τ) (p τ)))) Λ Λ' (fun s => (∏ τ, characterSignPow ℝ (m + 1) (L τ))⁻¹ * (∏ τ, u τ s)⁻¹) hΛfo hΛ'
    (by
      refine Differentiable.const_mul ?_ _
      rw [hui]; exact dprod _ fun τ => (hu τ).2.1.1)
    (fun s => mul_ne_zero (inv_ne_zero hc) (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun τ _ => (hu τ).2.2.1 s)))
    (fun s => by rw [rg_sum_eq_prod, rg_sum_eq_prod]; exact C2 s) ho ho'
  simp only [rg_sum_eq_prod] at hQΛ
  have hw : ∀ τ, IsWhittakerModerateUnderCentre 1 (Wf volume 1 (bL (R τ)) (f₀ τ)) := fun τ => hwfC (m + 1) 1 _ one_ne_zero _ (hf₀ τ)
  obtain ⟨σr, hr⟩ := hZ.r v _ _ hV hw
  obtain ⟨σl, hl⟩ := hZ.l v _ _ hV hw
  choose σz hz using fun τ => hzhc ℝ volume inferInstance (m + 1) m (Nat.lt_succ_self m) ν hν _ _ (hw τ).1 (hV.2.2.2.2 τ)
  have hzd : ∀ τ, DifferentiableOn ℂ (zd volume ν (Wf volume 1 (bL (R τ)) (f₀ τ)) (Wf volume (-1) (L τ) (F τ))) {s | s.re < -σz τ} := by
    intro τ
    have := ((hz τ).1 1 1).2
    simpa only [mul_one] using this
  refine ⟨fun s => Q (s + 1 / 2) * ∏ τ, E τ (s + 1 / 2), |σ1| + |σ2| + |σr| + |σl| + (∑ τ, |σE τ|) + (∑ τ, |σz τ|) + 1,
    hfo.2.1 (fun s => Q s * ∏ τ, E τ s) (1 / 2) (hfo.1 _ _ hQ (finiteOrder_prod hfo E hEfo)), ?_⟩
  have key : ∀ s : ℂ, |σ1| + |σ2| + |σr| + |σl| + (∑ τ, |σE τ|) + (∑ τ, |σz τ|) + 1 < s.re →
      Λ' (s + 1 / 2) * ∏ τ, zd volume ν (Wf volume 1 (bL (R τ)) (f₀ τ)) (Wf volume (-1) (L τ) (F τ)) (-s + 1 / 2) = Q (-s + 1 / 2) * ∏ τ, E τ (-s + 1 / 2) := by
    refine hfo.2.2.2.2 _ _ (fun s => ∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) (-s + 1 / 2)) _ ?_ ?_ ?_ ?_ ?_
    · exact (dprod _ fun τ => (heb ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ))).1).comp (by fun_prop : Differentiable ℂ fun s : ℂ => -s + 1 / 2)
    · intro e
      refine prod_EL_ne_zero (fun τ => ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) ?_
      ext x
      have := congrFun e (-x + 1 / 2)
      simpa using this
    · refine ContinuousOn.mul (Continuous.continuousOn (hΛ'.1.continuous.comp (by fun_prop))) (continuousOn_finsetProd _ fun τ _ => ?_)
      refine (hzd τ).continuousOn.comp (Continuous.continuousOn (by fun_prop)) ?_
      intro s hs
      have h1 := le_sum σz τ
      have h2 := abs_nonneg σ1; have h3 := abs_nonneg σ2; have h4 := abs_nonneg σr; have h5 := abs_nonneg σl
      have h6 : 0 ≤ ∑ τ, |σE τ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [Set.mem_ofPred_eq] at hs ⊢
      simp
      linarith
    · exact Continuous.continuousOn (Differentiable.continuous (𝕜 := ℂ)
        ((hQ.1.comp (by fun_prop : Differentiable ℂ fun s : ℂ => -s + 1 / 2)).mul ((dprod _ fun τ => (hEfo τ).1).comp (by fun_prop : Differentiable ℂ fun s : ℂ => -s + 1 / 2))))
    · intro s hs
      have P : (∏ τ, zd volume ν (Wf volume 1 (bL (R τ)) (f₀ τ)) (Wf volume (-1) (L τ) (F τ)) (-s + 1 / 2)) * (∏ τ, characterSignPow ℝ (m + 1) (L τ)) *
          (∏ τ, GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) (-s + 1 / 2)) * (∏ τ, rg (lR (tR (R τ) (p τ))) (-s + 1 / 2)) =
          (∏ τ, E τ (-s + 1 / 2)) * ∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) (-s + 1 / 2) := by
        simp only [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ => ?_
        have h1 := le_sum σE τ
        have h2 := abs_nonneg σ1; have h3 := abs_nonneg σ2; have h4 := abs_nonneg σr; have h5 := abs_nonneg σl
        have h6 : 0 ≤ ∑ τ, |σz τ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have := (hE τ (s - 1 / 2) (by simp; linarith)).2
        rwa [show -(s - 1 / 2) = -s + 1 / 2 by ring] at this
      have c1 := C1 (-s + 1 / 2)
      rw [show 1 - (-s + 1 / 2) = s + 1 / 2 by ring] at c1
      have q := hQΛ (-s + 1 / 2)
      show _ * _ * _ = _ * _ * _
      linear_combination (-(∏ τ, zd volume ν (Wf volume 1 (bL (R τ)) (f₀ τ)) (Wf volume (-1) (L τ) (F τ)) (-s + 1 / 2))) * c1 +
        ((∏ τ, zd volume ν (Wf volume 1 (bL (R τ)) (f₀ τ)) (Wf volume (-1) (L τ) (F τ)) (-s + 1 / 2)) * (∏ τ, characterSignPow ℝ (m + 1) (L τ)) *
          (∏ τ, GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (bL (R τ)) (L τ)) (-s + 1 / 2))) * q + Q (-s + 1 / 2) * P
  intro s hs
  have h2 := le_abs_self σ1; have h3 := le_abs_self σ2; have h4 := le_abs_self σr; have h5 := le_abs_self σl
  have h2' := abs_nonneg σ1; have h3' := abs_nonneg σ2; have h4' := abs_nonneg σr; have h5' := abs_nonneg σl
  have h6 : 0 ≤ ∑ τ, |σz τ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ ∑ τ, |σE τ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · have a1 := (hr (s + 1 / 2) (by simp; linarith)).2
    rw [add_sub_cancel_right] at a1
    rw [a1, ← (hΛ1 (s + 1 / 2) (by simp; linarith)).1, hQΛ, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun τ _ => ?_
    have h1 := le_sum σE τ
    rw [mul_comm]
    exact (hE τ (s + 1 / 2) (by simp; linarith)).1
  · have a1 := (hl (s + 1 / 2) (by simp; linarith)).2
    rw [add_sub_cancel_right, show 1 - (s + 1 / 2) = -s + 1 / 2 by ring, ← hΛ2 (s + 1 / 2) (by simp; linarith)] at a1
    rw [a1]
    exact key s hs

end GeneralLinearForms.Proofs₂.ConverseEntireFunctions
