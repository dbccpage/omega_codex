import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.ReducedFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingOrderEquality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

theorem ord_eq {L L₂ : Multiset CharacterEntry} {q q₂ : ℂ[X]} {l l' l₂ l₂' : ℂ → ℂ} (hR : Red ℝ L q l l') (hR₂ : Red ℝ L₂ q₂ l₂ l₂')
    (h : ∀ s, pL ℝ L s * reducedGammaFactorProd ℝ L₂ s = pL ℝ L₂ s * reducedGammaFactorProd ℝ L s) (s : ℂ) : analyticOrderAt l s = analyticOrderAt l₂ s := by
  have dl := hR.2.1.1; have dl' := hR.2.2.1.1; have dl₂ := hR₂.2.1.1; have dl₂' := hR₂.2.2.1.1
  have hq : ∀ z, (q * q₂).eval z * (l z * l₂' z - l₂ z * l' z) = 0 := fun z => by
    have := h z
    rw [(hR.2.2.2.1 z).1, (hR.2.2.2.1 z).2, (hR₂.2.2.2.1 z).1, (hR₂.2.2.2.1 z).2] at this
    rw [Polynomial.eval_mul]; linear_combination this
  have hne : q * q₂ ≠ 0 := mul_ne_zero hR.1 hR₂.1
  have hD : Differentiable ℂ fun z => l z * l₂' z - l₂ z * l' z := (dl.mul dl₂').sub (dl₂.mul dl')
  have hz : ∀ z, l z * l₂' z - l₂ z * l' z = 0 := by
    intro z
    by_contra hc
    have hopen : ∀ᶠ w in 𝓝 z, l w * l₂' w - l₂ w * l' w ≠ 0 := hD.continuous.continuousAt.eventually_ne hc
    have hroot : ∀ᶠ w in 𝓝 z, (q * q₂).eval w = 0 := hopen.mono fun w hw => (mul_eq_zero.1 (hq w)).resolve_right hw
    have hfin : {w | (q * q₂).eval w = 0}.Finite := by
      have := (q * q₂).roots.toFinset.finite_toSet
      refine this.subset fun w hw => ?_
      simpa [Polynomial.mem_roots hne] using hw
    have hinf : {w | (q * q₂).eval w = 0} ∈ 𝓝 z := hroot
    exact (infinite_of_mem_nhds z hinf) hfin
  have hmul : (fun z => l z * l₂' z) = fun z => l₂ z * l' z := funext fun z => sub_eq_zero.1 (hz z)
  have a1 : analyticOrderAt (fun z => l z * l₂' z) s = analyticOrderAt l s + analyticOrderAt l₂' s := analyticOrderAt_mul (dl.analyticAt s) (dl₂'.analyticAt s)
  have a2 : analyticOrderAt (fun z => l₂ z * l' z) s = analyticOrderAt l₂ s + analyticOrderAt l' s := analyticOrderAt_mul (dl₂.analyticAt s) (dl'.analyticAt s)
  rw [hmul, a2] at a1
  have z0 : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → (analyticOrderAt F s = 0 ↔ F s ≠ 0) := fun hF => (hF.analyticAt s).analyticOrderAt_eq_zero
  by_cases hl : l s = 0
  · have hl' : l' s ≠ 0 := fun h0 => hR.2.2.2.2 s ⟨hl, h0⟩
    have hl₂ : l₂ s = 0 := by
      have := hz s; rw [hl, zero_mul, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hl'
    have hl₂' : l₂' s ≠ 0 := fun h0 => hR₂.2.2.2.2 s ⟨hl₂, h0⟩
    rw [(z0 dl').2 hl', (z0 dl₂').2 hl₂', add_zero, add_zero] at a1
    exact a1.symm
  · have hl₂ : l₂ s ≠ 0 := by
      intro h0
      have hl₂' : l₂' s ≠ 0 := fun h1 => hR₂.2.2.2.2 s ⟨h0, h1⟩
      have := hz s; rw [h0, zero_mul, sub_zero] at this
      exact (mul_ne_zero hl hl₂') this
    rw [(z0 dl).2 hl, (z0 dl₂).2 hl₂]

theorem main : NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → LocalZetaFunction.EigenformClassNonempty → ArchimedeanConverse.St_rat → ReducedFactorOrdersDependOnClass := by
  intro hq hsat hcl hrat k _ _ _ _ A f g τ L L₂ q l l' q₂ l₂ l₂' ef hS hL hL₂ hR hR₂ s
  have : Infinite (Pl k) := (hq k).2.1
  obtain ⟨v₀, a₀, h1, h2⟩ := hS.exists
  have hn : f.n = g.n := by rw [← h1.1, h2.1]
  obtain ⟨n, pf, φ, cf⟩ := f
  obtain ⟨n', pg, φ', cg⟩ := g
  simp only at hn
  subst hn
  obtain ⟨v, hv⟩ := hcl k ⟨n, pf, φ, cf⟩ ef
  have hv' : InCuspidalClass ⟨n, pg, φ', cg⟩ v := by
    obtain ⟨hc, hs, hlev⟩ := hv
    refine ⟨hc, ?_, hlev⟩
    filter_upwards [hS, hs] with u ⟨a, x1, x2⟩ ⟨b, y1, y2⟩
    have : a = b := hsat k ⟨n, pf, φ, cf⟩ u a b x1 y1
    exact ⟨a, x2, this ▸ y2⟩
  have hne : v ≠ 0 := hv.1.ne
  have g1 := (hL.2 v hv τ).1
  have g2 := (hL₂.2 v hv' τ).1
  exact ord_eq hR hR₂ (hrat ℝ volume GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR n _ (jA A τ) v (L τ) (L₂ τ) hne g1 g2) s

end GeneralLinearForms.Proofs₂.VanishingOrderEquality
