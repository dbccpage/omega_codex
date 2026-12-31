import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.FirstBlockGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → AllBlockMatrixIdentities → St_lin → ZetaIntegrandIntegrable → BandVolumeFinite → RapidDecayStability → ConstantTermPairingProperties → FirstBlockZetaIntegral := by
  intro hb hW hht _ hbl hlin hzi hband hrd hdn1
  intro k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL hG i l r z c w y ω j₁ hCp hj S' b e hV
  have hi : 0 < i := hCp.1
  have hω : ∀ t, ‖ω t‖ = 1 := hCp.2.2.2.1.abs
  have he : IsRapidlyDecreasingOnBands e := hV.rd
  have hz : ∀ t g, e (blockScalarDiagonal i t * g) = ω t * e g := hV.sp.2.1
  have hec : Continuous e := hV.mg.1
  have hlnd : Continuous (lnd : G k i → ℝ) := (hb.om k i).lnd.1
  have htc : Continuous (transposeInverse₃ : G k i → G k i) := (hb.unimodular₂ k i).2.1
  have hembc : Continuous (emb ι : GL (Fin i) K →* G k i) := (hG.hm i).1
  obtain ⟨c0, C0, hB⟩ := firstBlock_integrand_bound (l := l) hb hW hht hbl hrd r z c w ω hω e he hz hi
  obtain ⟨Ce, ce, hCe⟩ := (hG.hm i).2
  have hCe' : ∀ x : GL (Fin i) K, hh (emb ι x) ≤ Ce * sz x ^ ce := fun x => hCe x (sz x) (one_le_size_and_entryBound x).1 (one_le_size_and_entryBound x).2
  have hCe0 : 0 ≤ Ce := by
    have h1 := hCe' 1
    have h2 : (1 : ℝ) ≤ hh (emb ι (1 : GL (Fin i) K)) := ((hht k i).one _).1
    have h3 : 0 < sz (1 : GL (Fin i) K) ^ ce := pow_pos (GeneralLinearForms.Proofs₂.L_j35.sz_pos _) _
    by_contra hn
    have : Ce * sz (1 : GL (Fin i) K) ^ ce < 0 := mul_neg_of_neg_of_pos (not_le.1 hn) h3
    linarith
  obtain ⟨r', hr'⟩ := hdn1 k i l r z c w y ω hCp
  obtain ⟨σ₀, hσ₀⟩ := GeneralLinearForms.Proofs₂.L_j35.integrable_zetaIntegrand_prod hzi μ Kp Ts hL i (r * ce + c0 * ce)
  refine ⟨σ₀ + l / 2 + (i + 1) / 2 + |y|, fun s hs A hA Θ hΘ hPP => ?_⟩
  obtain ⟨-, -, -, hcl⟩ := hr' Θ e hΘ hPP hec hV.sp.1.1 he hz
  obtain ⟨hΘc, CΘ, hΘb⟩ := hΘ
  have hCΘ : 0 ≤ CΘ := by
    have h1 := hΘb 1
    have h2 : 0 < hh (1 : G k (i + l)) ^ r := pow_pos (lt_of_lt_of_le one_pos ((hht k (i + l)).one 1).1) r
    by_contra hn
    have : CΘ * hh (1 : G k (i + l)) ^ r < 0 := mul_neg_of_neg_of_pos (not_le.1 hn) h2
    linarith [norm_nonneg (Θ 1)]
  have hmeas : MeasurableSet {g : G k i | lnd g ∈ Set.Ico 0 w} := hlnd.measurable measurableSet_Ico
  have hfin : IsFiniteMeasure (mb k i w) := by
    refine ⟨?_⟩
    unfold mb
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (fun g (hg : lnd g ∈ Set.Ico 0 w) => (⟨hg.1, hg.2.le⟩ : lnd g ∈ Set.Icc 0 w)))
      ((hband k i hi).1 0 w)
  have hae : ∀ᵐ a ∂mb k i w, lnd a ∈ Set.Icc 0 w := by
    unfold mb
    exact (ae_restrict_mem hmeas).mono fun a ha => ⟨ha.1, ha.2.le⟩
  funext d
  unfold dn
  congr 1
  simp only [l1 μ j₁ A Θ e y s d, r1 μ ι A Θ e y s d]
  have hj1 : Continuous j₁ := by
    have e0 : (⇑j₁) = fun a => bl (emb ι a) 1 := funext hj
    rw [e0]
    exact cont_bl2.comp (hembc.prodMk continuous_const)
  have hbl1 : Continuous fun a : G k i => bl a d := cont_bl2.comp (continuous_id.prodMk continuous_const)
  have hexpc : Continuous fun p : G k i × GL (Fin i) K => cexp (-(y + l / 2) * lnd p.1) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hlnd.comp continuous_fst)))
  have hc1 : Continuous fun p : G k i × GL (Fin i) K => dnI y e (fun g => Θ (g * j₁ p.2)) d p.1 := by
    unfold dnI
    exact ((hΘc.comp ((hbl1.comp continuous_fst).mul (hj1.comp continuous_snd))).mul hexpc).mul
      (hec.comp (htc.comp continuous_fst))
  have hc2 : Continuous fun p : G k i × GL (Fin i) K => dnI y (fun g => e (g * emb ι p.2)) Θ d p.1 := by
    unfold dnI
    exact ((hΘc.comp (hbl1.comp continuous_fst)).mul hexpc).mul
      (hec.comp ((htc.comp continuous_fst).mul (hembc.comp continuous_snd)))
  have hl0 : (0 : ℝ) ≤ l / 2 := by positivity
  have hs1 : σ₀ ≤ (s - l / 2 - (i + 1) / 2 : ℂ).re := by
    simp
    linarith [abs_nonneg y]
  have hs2 : σ₀ ≤ (s + y - (i + 1) / 2 : ℂ).re := by
    simp
    linarith [neg_abs_le y]
  have hA' : (fun x : Mx i K => A fun a b => x b a) ∈ Ts i := (hL.dec i A hA).2.2.1
  have hI1 := hσ₀ _ hs1 A hA (mb k i w) (fun p => dnI y e (fun g => Θ (g * j₁ p.2)) d p.1) _ hc1
    (hae.mono fun a ha x => f1b hht w y r ι j₁ hj Θ CΘ hCΘ e d a ha Ce hCe0 ce hCe' c0 C0 (hB Θ CΘ hΘb hPP d a ha) x)
  have hI2 := hσ₀ _ hs2 _ hA' (mb k i w) (fun p => dnI y (fun g => e (g * emb ι p.2)) Θ d p.1) _ hc2
    (hae.mono fun a ha x => f2b hht w y r ι Θ CΘ hCΘ e d a ha Ce hCe0 ce hCe' c0 C0 (hB Θ CΘ hΘb hPP d a ha) x)
  have hI1' : Integrable (Function.uncurry fun (a : G k i) (x : Mx i K) =>
      ex0 (fun u => dnI y e (fun g => Θ (g * j₁ u)) d a) x * A x *
        cexp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of x).det‖)) ((mb k i w).prod (muM μ i i)) := hI1
  have hI2' : Integrable (Function.uncurry fun (a : G k i) (x : Mx i K) =>
      (ex0 (fun u => dnI y (fun g => e (g * emb ι u)) Θ d a) x * A fun a b => x b a) *
        cexp ((s + y - (i + 1) / 2) * Real.log ‖(of x).det‖)) ((mb k i w).prod (muM μ i i)) := hI2
  have := hL.haar
  have : SigmaFinite (muM μ i i) := by unfold muM; infer_instance
  rw [integral_integral_swap hI1', integral_integral_swap hI2']
  have E1 : ∀ x : Mx i K, (∫ a, ex0 (fun u => dnI y e (fun g => Θ (g * j₁ u)) d a) x * A x *
      cexp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of x).det‖) ∂mb k i w) =
      ex0 (fun u => A x * exp ((s - l / 2 - (i + 1) / 2) * Real.log ‖(of x).det‖) * (exp ((y + l / 2) * lnd (emb ι u)) *
        ∫ a, dnI y (fun a => e (a * transposeInverse₃ (emb ι u)⁻¹)) Θ d a ∂mb k i w)) x :=
    fun x => l4 w y _ ι j₁ hj A e Θ hcl d x
  have E2 : ∀ x : Mx i K, (∫ a, (ex0 (fun u => dnI y (fun g => e (g * emb ι u)) Θ d a) x * A fun a b => x b a) *
      cexp ((s + y - (i + 1) / 2) * Real.log ‖(of x).det‖) ∂mb k i w) =
      ex0 (fun u => (A fun a b => x b a) * exp ((s + y - (i + 1) / 2) * Real.log ‖(of x).det‖) *
        ∫ a, dnI y (fun g => e (g * emb ι u)) Θ d a ∂mb k i w) x :=
    fun x => r4 w y _ ι (fun x => A fun a b => x b a) e Θ d x
  simp only [E1, E2]
  have hp : MeasurePreserving (trE : Mx i K ≃ᵐ Mx i K) (muM μ i i) (muM μ i i) :=
    ⟨trE.measurable, ((hlin K μ Kp Ts hL).2 i i).2.1.map_eq⟩
  rw [← hp.integral_comp' (fun x => ex0 (fun u => (A fun a b => x b a) * exp ((s + y - (i + 1) / 2) * Real.log ‖(of x).det‖) *
        ∫ a, dnI y (fun g => e (g * emb ι u)) Θ d a ∂mb k i w) x)]
  congr 1
  funext x
  exact (t4 hbl w y s ι (fun u => (hG.pr.2 i u).2.2.1) A (fun x => A fun a b => x b a) (fun x => rfl) e Θ d x).symm

end GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
