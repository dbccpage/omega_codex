import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.ReducedFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingOrderCrossComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ReducedFactorPoleOrders (par_ex)

theorem cross {L L₂ : Multiset CharacterEntry} {q q₂ : ℂ[X]} {l l' l₂ l₂' : ℂ → ℂ} (hR : Red ℝ L q l l') (hR₂ : Red ℝ L₂ q₂ l₂ l₂')
    (h : ∀ s, pL ℝ L s * reducedGammaFactorProd ℝ L₂ s = pL ℝ L₂ s * reducedGammaFactorProd ℝ L s) (z : ℂ) : l z * l₂' z = l₂ z * l' z := by
  have dl := hR.2.1.1; have dl' := hR.2.2.1.1; have dl₂ := hR₂.2.1.1; have dl₂' := hR₂.2.2.1.1
  have hq : ∀ z, (q * q₂).eval z * (l z * l₂' z - l₂ z * l' z) = 0 := fun z => by
    have := h z
    rw [(hR.2.2.2.1 z).1, (hR.2.2.2.1 z).2, (hR₂.2.2.2.1 z).1, (hR₂.2.2.2.1 z).2] at this
    rw [Polynomial.eval_mul]; linear_combination this
  have hne : q * q₂ ≠ 0 := mul_ne_zero hR.1 hR₂.1
  have hD : Differentiable ℂ fun z => l z * l₂' z - l₂ z * l' z := (dl.mul dl₂').sub (dl₂.mul dl')
  by_contra hc
  have hc' : l z * l₂' z - l₂ z * l' z ≠ 0 := sub_ne_zero.2 hc
  have hopen : ∀ᶠ w in 𝓝 z, l w * l₂' w - l₂ w * l' w ≠ 0 := hD.continuous.continuousAt.eventually_ne hc'
  have hroot : ∀ᶠ w in 𝓝 z, (q * q₂).eval w = 0 := hopen.mono fun w hw => (mul_eq_zero.1 (hq w)).resolve_right hw
  have hfin : {w | (q * q₂).eval w = 0}.Finite := by
    have := (q * q₂).roots.toFinset.finite_toSet
    refine this.subset fun w hw => ?_
    simpa [Polynomial.mem_roots hne] using hw
  exact (infinite_of_mem_nhds z hroot) hfin

theorem main : ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.ModelWhittakerSquareIntegrability → ArchimedeanParameters.St_nz → ArchimedeanWhittaker.St_wf → ArchimedeanRankinSelberg.PrincipalSeriesWeakEquation₂ → ArchimedeanWhittakerIntegrals.St_red → LocalZetaFunction.EigenformClassNonempty → UnitaryHaarProbabilityExists → ReducedGammaFactorZeros₂ → ArchimedeanConverse.St_rat → ReducedGammaFactorZeros := by
  intro hcs hmod hun hnz hwf hggI hred hcl hnu hsg hrat k _ _ _ _ A f τ L q l l' ef hL hR
  have sd := GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR
  obtain ⟨S, t, ht⟩ := par_ex f ef
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S t ht
  obtain ⟨L₀, hL₀, hMd⟩ := hmod k ℝ volume (k →+* ℂ) A 1 f M 𝒰 sd (Or.inl rfl) hCS hne
  obtain ⟨ν, hν⟩ := hnu ℝ f.n
  obtain ⟨φ, hφ, hφ1⟩ := hnz ℝ volume sd f.n (1 : ℝ) (L₀ τ) one_ne_zero (hL₀.1 τ)
  have hU := hun k ℝ (k →+* ℂ) A volume sd f ν M 𝒰 L₀ 1 hν hCS (Or.inl rfl) hMd τ φ hφ
  simp only [Int.cast_one] at hU
  obtain ⟨q₀, l₀, l₀', r1, r2, r3, r4, r5⟩ := hred ℝ (L₀ τ : Multiset CharacterEntry)
  have hR₀ : Red ℝ (L₀ τ : Multiset CharacterEntry) q₀ l₀ l₀' := ⟨r1, r2, r3, r4, r5⟩
  have hW0 : Wf volume (1 : ℝ) (L₀ τ) φ ≠ 0 := fun h => hφ1 (by rw [h]; rfl)
  have hS := hsg ℝ volume sd f.n ν hν (L₀ τ) (Wf volume 1 (L₀ τ) φ) q₀ l₀ l₀' (hL₀.1 τ) hW0 (((hwf ℝ volume f.n 1 sd one_ne_zero) (L₀ τ)).1 φ hφ)
    ((hggI ℝ volume sd f.n (L₀ τ) (hL₀.1 τ) φ hφ).2 1 one_ne_zero) hR₀
  obtain ⟨v, hv⟩ := hcl k f ef
  have hx := cross hR hR₀ (hrat ℝ volume sd f.n _ (jA A τ) v (L τ) (L₀ τ) hv.1.ne (hL.2 v hv τ).1 (hL₀.2 v hv τ).1)
  refine ⟨fun s hs h0 => ?_, fun s hs h0 => ?_⟩
  · have hl' : l' s ≠ 0 := fun h1 => hR.2.2.2.2 s ⟨h0, h1⟩
    have := hx s; rw [h0, zero_mul] at this
    exact (mul_ne_zero (hS.1 hU.1 s hs) hl') this.symm
  · have hl : l s ≠ 0 := fun h1 => hR.2.2.2.2 s ⟨h1, h0⟩
    have := hx s; rw [h0, mul_zero] at this
    exact (mul_ne_zero hl (hS.2 hU.2 s hs)) this

end GeneralLinearForms.Proofs₂.VanishingOrderCrossComparison
