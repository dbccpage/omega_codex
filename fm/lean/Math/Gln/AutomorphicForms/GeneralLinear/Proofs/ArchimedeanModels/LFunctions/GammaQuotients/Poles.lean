import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ModerateGrowth
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinRatio

open Complex Filter Topology RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.GammaQuotientPoles
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

theorem pn {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∃ s, F s ≠ 0) (u : ℂ) : ∀ᶠ s in 𝓝[≠] u, F s ≠ 0 := by
  refine (hF.analyticAt u).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
  obtain ⟨s, hs⟩ := h
  have := (show AnalyticOnNhd ℂ F Set.univ from fun s _ => hF.analyticAt s).eq_of_eventuallyEq (g := fun _ => 0) (fun s _ => analyticAt_const) (z₀ := u) he
  exact hs (by rw [this])

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → GeneralLinearForms.ArchimedeanWhittakerIntegrals.LiouvilleTypeTheorem → St_quo → CoefficientsModerateGrowth → MellinRatioRecursion → MellinRatioVerticalStripGrowth → MellinVanishingOrderOfNoPole → St_pole := by
  intro Mb liou quo lgW gQ2 gG2 pdv 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hμ hl hS hH
  by_contra hno
  push_neg at hno
  have dL : Differentiable ℂ fun s : ℂ => UnitsMellinTransform μ kL (0, s) := (Mb 𝕜 μ hμ.1 kL hS.kl 0).1
  have dR : Differentiable ℂ fun s : ℂ => UnitsMellinTransform μ kR (0, s) := (Mb 𝕜 μ hμ.1 kR hS.kr 0).1
  obtain ⟨g, hg, hgE⟩ := quo _ _ dR dL hS.zl (pdv 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hμ hl hS hH hno)
  obtain ⟨v, hv, hne⟩ := hS.ne
  have hw : TwistedWhittakerCoefficient R ℓ z v ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [TwistedWhittakerCoefficient, mp, md] at this
    exact hne this
  have hLG := lgW 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hS.toSmoothVectorSpace hS.ct v hv
  have hd : 0 < (dd 𝕜 : ℝ) := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this
  set τ : ℝ := 2 / (dd 𝕜 : ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτc : (τ : ℂ) = 2 / (dd 𝕜 : ℂ) := by rw [hτ]; push_cast; rfl
  set β₀ : ℂ := 1 / (dd 𝕜 : ℂ) - ((dd 𝕜 : ℂ) - 1) / 2 with hβ
  set c : ℂ := (2 * Real.pi * I) ^ (2 * (1 + l)) with hc
  have hQ : ∀ s : ℂ, UnitsMellinTransform μ kL (0, s + τ) * (p.map fun a => s + a).prod * ((p'.map fun y => β₀ + y).map fun b => s + b).prod * UnitsMellinTransform μ kR (0, s) = c * UnitsMellinTransform μ kR (0, s + τ) * UnitsMellinTransform μ kL (0, s) := by
    intro s
    have h := gQ2 𝕜 μ (1 + l) _ (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) p p' kL kR hμ.1 hLG hw hS.kl hS.kr (hS.fe v hv) (hS.ia v hv) (hS.ib v hv) (0, s)
    have e1' : ((0, s) : CharacterEntry) + (0, 2 / (dd 𝕜 : ℂ)) = (0, s + τ) := by rw [hτc]; simp
    have e2 : rA 𝕜 ((0, s) : CharacterEntry) = s := by simp [rA]
    have e3 : rB 𝕜 (((0, s) : CharacterEntry) + e1 𝕜) = s + β₀ := by simp [rB, e1, hβ]; ring
    rw [e1', e2, e3] at h
    rw [Multiset.map_map]
    have e4 : (p'.map ((fun b => s + b) ∘ fun y => β₀ + y)) = p'.map (s + β₀ + ·) := by
      refine Multiset.map_congr rfl fun y _ => ?_
      simp [add_assoc]
    rw [e4]
    exact h
  have hLs : Differentiable ℂ fun s : ℂ => UnitsMellinTransform μ kL (0, s + τ) := dL.comp (differentiable_id.add_const (τ : ℂ))
  have hLs0 : ∃ s : ℂ, UnitsMellinTransform μ kL (0, s + τ) ≠ 0 := by
    obtain ⟨s, hs⟩ := hS.zl
    exact ⟨s - τ, by rwa [sub_add_cancel]⟩
  have hE : ∀ s, g s * (p.map fun a => s + a).prod * ((p'.map fun y => β₀ + y).map fun b => s + b).prod = c * g (s + τ) := by
    intro s₀
    have hcont : Continuous fun s : ℂ => g s * (p.map fun a => s + a).prod * ((p'.map fun y => β₀ + y).map fun b => s + b).prod - c * g (s + τ) := by
      refine ((hg.continuous.mul (continuous_multiset_prod _ fun a _ => continuous_id.add continuous_const)).mul
        (continuous_multiset_prod _ fun a _ => continuous_id.add continuous_const)).sub (continuous_const.mul (hg.continuous.comp (continuous_id.add continuous_const)))
    have hev : ∀ᶠ s in 𝓝[≠] s₀, g s * (p.map fun a => s + a).prod * ((p'.map fun y => β₀ + y).map fun b => s + b).prod - c * g (s + τ) = 0 := by
      filter_upwards [pn dL hS.zl s₀, pn hLs hLs0 s₀] with s h1 h2
      have h := hQ s
      rw [hgE s, hgE (s + τ)] at h
      have h3 : UnitsMellinTransform μ kL (0, s + τ) * UnitsMellinTransform μ kL (0, s) * (g s * (p.map fun a => s + a).prod * ((p'.map fun y => β₀ + y).map fun b => s + b).prod - c * g (s + τ)) = 0 := by
        linear_combination h
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero h2 h1)
    have ht := (hcont.tendsto s₀).mono_left (nhdsWithin_le_nhds (s := {s₀}ᶜ))
    have h0 := tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
    exact sub_eq_zero.1 h0
  obtain ⟨σg, hG⟩ := gG2 𝕜 μ (1 + l) _ (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) hμ hLG hw
  obtain ⟨M, hM⟩ := hG (σg + 1) (σg + 1 + τ + 2) (by linarith)
  obtain ⟨C, hC⟩ := hM kL kR hS.kl hS.kr (hS.fe v hv) 0
  have hgr : ∀ s : ℂ, σg + 2 ≤ s.re → s.re ≤ σg + 2 + τ → ‖g s‖ ≤ C * (1 + |s.im|) ^ M := by
    intro s₀ h1 h2
    have hop : IsOpen {s : ℂ | σg + 1 < s.re ∧ s.re < σg + 1 + τ + 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have hin : {s : ℂ | σg + 1 < s.re ∧ s.re < σg + 1 + τ + 2} ∈ 𝓝 s₀ := hop.mem_nhds ⟨by linarith, by linarith⟩
    have hev : ∀ᶠ s in 𝓝[≠] s₀, ‖g s‖ ≤ C * (1 + |s.im|) ^ M := by
      filter_upwards [pn dL hS.zl s₀, nhdsWithin_le_nhds hin] with s h3 h4
      have h5 := hC s h4.1.le h4.2.le
      rw [hgE s, norm_mul, mul_comm] at h5
      exact le_of_mul_le_mul_right h5 (norm_pos_iff.2 h3)
    have t1 : Tendsto (fun s => ‖g s‖) (𝓝[≠] s₀) (𝓝 ‖g s₀‖) := (hg.continuous.norm.tendsto s₀).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s : ℂ => C * (1 + |s.im|) ^ M) (𝓝[≠] s₀) (𝓝 (C * (1 + |s₀.im|) ^ M)) := by
      have : Continuous fun s : ℂ => C * (1 + |s.im|) ^ M := by fun_prop
      exact (this.tendsto s₀).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto t1 t2 hev
  have hcA : p.card = 1 + l := (hS.ia v hv).1
  have hcB : (p'.map fun y => β₀ + y).card = 1 + l := by
    have := (hS.ib v hv).1
    rw [Multiset.card_map] at this ⊢
    exact this
  have hz := liou g p (p'.map fun y => β₀ + y) c τ (σg + 2) C M hg hτ0 (by rw [hcA, hcB]) (by rw [hcA]; omega) hE hgr
  obtain ⟨s, hs⟩ := hS.zr
  exact hs (by rw [hgE s, hz s, mul_zero])

end GeneralLinearForms.Proofs₂.GammaQuotientPoles
