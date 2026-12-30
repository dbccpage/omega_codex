import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.MomentNonvanishing

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : ArchimedeanModels.TwistedCapelliIdentityOnGroup → ArchimedeanWhittakerIntegrals.St_hg → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → TemperedSphericalParameters.St_int → TemperedSphericalParameters.St_loc := by
  intro hA hg hw hI 𝕜 _ n ν₀ c l h₀ hc h1 hK hz hW hL z hzl
  have := ArchimedeanHaarMeasure.borel₂ (𝕜 := 𝕜) (n := n)
  by_contra hneg
  borelize 𝕜
  have wa := (((hw 𝕜 n ν₀ _ _ c l h₀).2 hW).2 fun g => hc.comp (continuous_const.mul continuous_id)).2.2.2
  obtain ⟨ν, a1, a2, a3, a4⟩ := hg 𝕜 Measure.addHaar inferInstance n
  have hi : ∀ s : ℂ, 0 < s.re → IntegrableOn (TwistedCoefficientIntegrand c s) (CutoffPositiveDeterminantSet n 𝕜) ν := fun s hs => by
    have := (hI 𝕜 n ν c s.re (n + 1) ⟨a1, a2, a3⟩ hc hs (fun t x => by obtain ⟨w, e1, e2⟩ := hz t; rw [e2, norm_mul, e1, one_mul]) hL).mono_set (s := CutoffPositiveDeterminantSet n 𝕜) fun g hg =>
      ⟨fun a b => ((norm_le_pi_norm (vl g a) b).trans (norm_le_pi_norm (vl g) a)).trans (mem_closedBall_zero_iff.1 hg.1), fun hd => by have := hg.2; rwa [Hh, if_pos hd] at this⟩
    exact Integrable.mono' this (continuous_Ws hc s).aestronglyMeasurable (Eventually.of_forall fun g => (norm_Ws_eq_mul_norm_det_rpow c s g).le)
  have rp : ∀ s : ℂ, 0 < s.re → 0 < (s + 2 / dd 𝕜).re := fun s hs => by
    rw [show (2 / dd 𝕜 : ℂ) = (2 / dd 𝕜 : ℝ) by push_cast; rfl, add_re, ofReal_re]; positivity
  have st : ∀ s : ℂ, 0 < s.re → ((l.map (s + ·)).prod = 0 ∨ ∀ b, Bc n b → ∫ g in CutoffPositiveDeterminantSet n 𝕜, b (NN (vl g)) * TwistedCoefficientIntegrand c s g ∂ν = 0) →
      ∀ b, Bc n b → ∫ g in CutoffPositiveDeterminantSet n 𝕜, b (NN (vl g)) * TwistedCoefficientIntegrand c (s + 2 / dd 𝕜) g ∂ν = 0 := fun s hs h b hb => by
    obtain ⟨B, b1, rfl⟩ := prim n hb
    have := key hA _ inferInstance (fun F => (a4 F).2) hc wa s (hi s hs) (hi _ (rp s hs)) b1 hb
    refine (mul_eq_zero.1 (this.trans ?_)).resolve_left (pow_ne_zero _ (div_ne_zero two_ne_zero realDegree_ne_zero))
    rcases h with h | h
    · rw [h]; simp
    · rw [h B b1, mul_zero]
  have z0 : 0 < (-z).re := by simpa using hneg
  have al : ∀ j : ℕ, ∃ s : ℂ, 0 < s.re ∧ (∀ b, Bc n b → ∫ g in CutoffPositiveDeterminantSet n 𝕜, b (NN (vl g)) * TwistedCoefficientIntegrand c s g ∂ν = 0) ∧ ∀ g, TwistedCoefficientIntegrand c s g = (uu g : ℂ) ^ j * TwistedCoefficientIntegrand c (-z + 2 / dd 𝕜) g := fun j => by
    induction j with
    | zero => exact ⟨_, rp _ z0, st _ z0 (Or.inl (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, hzl, neg_add_cancel z⟩))), by simp⟩
    | succ j ih =>
      obtain ⟨s, i1, i2, i3⟩ := ih
      exact ⟨_, rp s i1, st s i1 (Or.inr i2), fun g => by rw [Ws_add_two_div_dd, i3]; ring⟩
  refine fin hc h1 hK _ (hi _ (rp _ z0)) fun j b hb => ?_
  obtain ⟨s, -, i2, i3⟩ := al j
  simpa only [i3] using i2 b hb

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
