import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.TestFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (cont_col)

theorem main : ArchimedeanWhittaker.ExistsInducedSectionOfTestFunction → ArchimedeanWhittaker.St_wf → ArchimedeanParameters.St_fam → IntegralIdentityForExtraEntry → St_par → WeightedIntegralOfEntireFamilyNonzero → PoleIndependentOfEntireQuotient → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → RankinSelbergPoleInductionStep := by
  intro hjs hwf hfam hstp hpar hsurv hpolU heb 𝕜 _ _ _ μ hμ m n h ν ν' hν hν' β X x₁ W s₁ p hβ hX hWT hGG f' hf' hPol
  have : μ.IsAddHaarMeasure := hμ.1
  have hne : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  obtain ⟨c, hc, hI⟩ := hstp 𝕜 μ hμ m n h ν ν' hν hν'
  obtain ⟨σ, E, fam⟩ := hfam 𝕜 μ hμ n m h ν hν β X W hβ hX hWT hGG f' hf'
  have hEL : Differentiable ℂ (GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X)) := (heb 𝕜 _).1
  have hELo : analyticOrderAt (GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X)) s₁ ≠ ⊤ := by
    obtain ⟨s₀, h0⟩ := exists_EL_ne_zero 𝕜 (ArchimedeanWhittaker.entrySums β X)
    exact ord_ne_top _ hEL s₀ h0 s₁
  have hEd : ∀ y z, Differentiable ℂ (E y z) := fun y z => (fam.bs y z).1
  obtain ⟨o1, o2⟩ := hpolU _ s₁ p σ (GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X)) (E 1 1) hPol hEL (hEd 1 1) (fun s hs => by
    have := fam.eqR 1 1 s hs
    simpa only [mul_one] using this) hELo
  have hc1 : Continuous fun q : (Fin m → 𝕜) × ℂ => E (RankinSelbergDefinitions.col m q.1) 1 q.2 :=
    fam.cont.comp (((cont_col (A := 𝕜) (n := n) (l := m)).comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨ε, hε, hs1⟩ := hsurv (Fin m → 𝕜) (Measure.pi fun _ => μ) Set.univ 0 (fun x s => E (RankinSelbergDefinitions.col m x) 1 s) s₁ isOpen_univ (Set.mem_univ _)
    hc1.continuousOn (fun x _ => hEd _ _) (by simp only [col_zero]; exact o1)
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6⟩ := bump_data (Fin m → 𝕜) (Measure.pi fun _ => μ) 0 ε hε
  obtain ⟨r1, r2⟩ := hs1 ρ hρ1.continuous.measurable hρ3 (supp_lt ρ 0 ε hε hρ4) hρ5 hρ6
  simp only [col_zero] at r2
  obtain ⟨U, S, cf, mu, hU, h1U, hS, hcf0, hcf, hmu, hcf1, hmu1, hf⟩ := hjs 𝕜 μ m (-1) hμ hne x₁ X hX (fun x => (ρ x : ℂ))
    (ofRealCLM.contDiff.comp hρ1) (hρ2.comp_left ofReal_zero)
  obtain ⟨f, hfI, hfW⟩ := hf f' hf'
  have hF : ∀ s, ∫ x in S, InductiveStepKernel h E cf mu x (Pi.single (Fin.last m) 1) s ∂(Measure.pi fun _ => μ) =
      ∫ x, (ρ x : ℂ) * E (RankinSelbergDefinitions.col m x) 1 s ∂(Measure.pi fun _ => μ) := by
    intro s
    have e : ∀ x, InductiveStepKernel h E cf mu x (Pi.single (Fin.last m) 1) s = (ρ x : ℂ) * E (RankinSelbergDefinitions.col m x) 1 s := fun x => by
      unfold InductiveStepKernel; rw [eta_e, hcf1, hmu1, map_one, mul_one]
    simp only [e]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h0 := hcf0 x hx 1 h1U
      rw [hcf1] at h0
      rw [h0, zero_mul]
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3, g1, g2⟩ := core hpar hsurv μ h E fam.cont hEd cf mu U S hU h1U hS hcf hmu (((n : ℂ) - (m + 1 : ℕ)) / 2 + 1) c hc s₁
    _ hF (ne_top_of_le_ne_top o1 r2)
  refine ⟨f, hfI, Φ, hΦ1, hΦ2, ?_, ?_⟩
  · by_contra h0
    exact (hΦ3 (subset_tsupport Φ h0)).1 rfl
  refine ⟨σ, GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X), _, hEL, g1, ?_, ne_top_of_le_ne_top o1 (g2.trans r2), (add_le_add_left (g2.trans r2) _).trans o2⟩
  intro s hs
  have hz := (hI (ArchimedeanWhittaker.entrySums β X) _ W _ _ σ E U S cf mu (fun y => (Φ y : ℂ)) fam hWT ((hwf 𝕜 μ m (-1) hμ hne X).1 f' hf').1
    ((hwf 𝕜 μ (m + 1) (-1) hμ hne (x₁ :: X)).1 f hfI) hU hS hcf0 hcf hmu hfW (continuous_ofReal.comp hΦ1.continuous) (hΦ2.comp_left ofReal_zero)
    (fun y hy => by rw [tsupport_ofReal₂] at hy; exact ⟨(hΦ3 hy).1, (hΦ3 hy).2⟩) s hs).2
  rw [hz, mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e1 : (∫ x in S, cf x (eta y) * ze μ ν (Nat.le_of_succ_le h) (fun g => W (g * (RankinSelbergDefinitions.col m x * up h (eta y)))) (fun g => Wf μ (-1) X f' (g * mu x (eta y))) s
      ∂(Measure.pi fun _ => μ)) * GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X) s = ∫ x in S, InductiveStepKernel h E cf mu x y s ∂(Measure.pi fun _ => μ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ * _ * _ = InductiveStepKernel h E cf mu x y s
    unfold InductiveStepKernel
    rw [mul_assoc, fam.eqR _ _ s hs]
  show (c : ℂ) * (_ * _ * _ * _) = _ * (_ * _)
  rw [← e1, sub_sub]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
