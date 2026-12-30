import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_cont

theorem differentiable_residueCard_cpow_neg₂ (x : LocalCorrespondence.LF) : Differentiable ℂ fun z : ℂ => (x.q : ℂ) ^ (-z) := fun z => by
  have hq : (x.q : ℂ) ≠ 0 := by
    have := HeightOneSpectrum.one_lt_absNorm x.v
    exact Nat.cast_ne_zero.2 (show x.q ≠ 0 by unfold LocalCorrespondence.LF.q; omega)
  exact DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hq)

theorem eq_halfplane {f g : ℂ → ℂ} {C₀ C₁ : ℝ} (hf : ∀ s : ℂ, s.re < C₀ → DifferentiableAt ℂ f s)
    (hg : ∀ s : ℂ, s.re < C₀ → DifferentiableAt ℂ g s) (h : ∀ s : ℂ, s.re < C₁ → f s = g s) :
    ∀ s : ℂ, s.re < C₀ → f s = g s := by
  intro s hs
  have hU : IsOpen {z : ℂ | z.re < C₀} := isOpen_lt Complex.continuous_re continuous_const
  have hV : IsOpen {z : ℂ | z.re < C₁} := isOpen_lt Complex.continuous_re continuous_const
  have hF : AnalyticOnNhd ℂ f {z : ℂ | z.re < C₀} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hf z hz).differentiableWithinAt) hU
  have hG : AnalyticOnNhd ℂ g {z : ℂ | z.re < C₀} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hg z hz).differentiableWithinAt) hU
  let z₀ : ℂ := ((min C₀ C₁ - 1 : ℝ) : ℂ)
  have h0 : z₀.re = min C₀ C₁ - 1 := Complex.ofReal_re _
  have a0 : z₀.re < C₀ := by have := min_le_left C₀ C₁; linarith
  have a1 : z₀.re < C₁ := by have := min_le_right C₀ C₁; linarith
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_lt C₀).isPreconnected a0
    (eventually_of_mem (hV.mem_nhds a1) h) hs

end ArtinGaloisProofs.a5x_cont

theorem ArtinGalois.EllipticWhittakerLocal.x4cont_holds : ArtinGalois.EllipticWhittakerLocal.X4cont := by
  unfold ArtinGalois.EllipticWhittakerLocal.X4cont
  intro hpole a εf rr hL x D n r σ σ' hr hrn ht he Fv C₀ C₁ hC hF heq
  refine ArtinGaloisProofs.a5x_cont.eq_halfplane hF ?_ heq
  intro s hs
  unfold ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma
  split_ifs with h
  · have hLE := h.choose_spec.choose_spec.choose_spec.1
    have hN := h.choose_spec.choose_spec.choose_spec.2
    have hne := hpole a εf rr hL x D n r σ σ' hr hrn ht he _ _ _ hLE hN (1 - (1 / 2 + s)) (by
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re]; norm_num; linarith)
    have hq := ArtinGaloisProofs.a5x_cont.differentiable_residueCard_cpow_neg₂ x
    have hq0 : (x.q : ℂ) ≠ 0 := by
      have := HeightOneSpectrum.one_lt_absNorm x.v
      exact Nat.cast_ne_zero.2 (show x.q ≠ 0 by unfold LocalCorrespondence.LF.q; omega)
    obtain ⟨⟨p, -, hp⟩, ⟨pd, -, hpd⟩, ⟨c, j, -, hε⟩⟩ := hN
    have dP : Differentiable ℂ h.choose := by
      rw [funext hp]; exact p.differentiable.comp hq
    have dPd : Differentiable ℂ h.choose_spec.choose := by
      rw [funext hpd]; exact pd.differentiable.comp hq
    have de : Differentiable ℂ h.choose_spec.choose_spec.choose := by
      rw [funext hε]
      exact fun z => ((hq z).zpow (Or.inl ((Complex.cpow_ne_zero_iff).2 (Or.inl hq0)))).const_mul c
    exact (((de _).comp s (differentiableAt_id.const_add _)).mul
      ((dP _).comp s (differentiableAt_id.const_add _))).div
      ((dPd _).comp s ((differentiableAt_id.const_add _).const_sub _)) hne
  · exact differentiableAt_const _
