import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StripBound
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Main
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.C.ArchimedeanStripBound
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction UnitaryWhittaker.ArchimedeanZetaAssembly
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem str_p {c : Par K m} {c' : Par K n} (h : ∀ i, (∀ w, |(c.1 w i).re| < 1 / 2) ∧ ∀ w, |(c.2 w i).re| < 1 / 2)
    (h' : ∀ i, (∀ v, |(c'.1 v i).re| < 1 / 2) ∧ ∀ v, |(c'.2 v i).re| < 1 / 2) {s : ℂ} (hs : 1 ≤ s.re) : Str 0 ⊤ s c c' := by
  refine fun i j => ⟨fun w => ⟨?_, EReal.coe_lt_top _⟩, fun w => ⟨?_, EReal.coe_lt_top _⟩⟩
  · have a := abs_lt.1 ((h i).1 w); have b := abs_lt.1 ((h' j).1 w)
    have : 0 < (s + c.1 w i + c'.1 w j).re := by simp only [Complex.add_re]; linarith
    exact_mod_cast this
  · have a := abs_lt.1 ((h i).2 w); have b := abs_lt.1 ((h' j).2 w)
    have : 0 < (s + c.2 w i + c'.2 w j).re := by simp only [Complex.add_re]; linarith
    exact_mod_cast this

theorem str_n {c : Par K m} {c' : Par K n} (h : ∀ i, (∀ w, |(c.1 w i).re| < 1 / 2) ∧ ∀ w, |(c.2 w i).re| < 1 / 2)
    (h' : ∀ i, (∀ v, |(c'.1 v i).re| < 1 / 2) ∧ ∀ v, |(c'.2 v i).re| < 1 / 2) {s : ℂ} (hs : s.re ≤ 0) : Str ⊥ 1 s c c' := by
  refine fun i j => ⟨fun w => ⟨EReal.bot_lt_coe _, ?_⟩, fun w => ⟨EReal.bot_lt_coe _, ?_⟩⟩
  · have a := abs_lt.1 ((h i).1 w); have b := abs_lt.1 ((h' j).1 w)
    have : (s + c.1 w i + c'.1 w j).re < 1 := by simp only [Complex.add_re]; linarith
    exact_mod_cast this
  · have a := abs_lt.1 ((h i).2 w); have b := abs_lt.1 ((h' j).2 w)
    have : (s + c.2 w i + c'.2 w j).re < 1 := by simp only [Complex.add_re]; linarith
    exact_mod_cast this

set_option synthInstance.maxHeartbeats 200000 in
theorem archimedeanBoundAllTwists_of_inputs : FEs → SectionKernelFamily₂ → CyclicBaseChange.C.CuspFormFamilyExists → Conv → Link → CyclicBaseChange.C.ArchLFactorsWithZeros → CyclicBaseChange.C.ArchimedeanBoundAllTwists := by
  intro hFE hK hC hCv hL hT K _ _ n e l k c ω hn uω bk par hc hω
  obtain ⟨lN, hlN⟩ := exists_haarMeasure_archimedeanUnipotent K (n + 1)
  obtain ⟨ν, hνh⟩ : ∃ ν : Measure (ArchimedeanGL₃ K (n + 1)), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨W, c0, hW, hc0⟩ := hK K n lN ν e l k hlN hνh bk par
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hc0
  obtain ⟨Vk, oVk, ⟨cs, hcs⟩, sVk, -, nzVk, smVk⟩ := exists_open_block_parameter_set K (n + 1) k _ (fun c => W (bp k c) g₀) hW.sg
    ((hW.hol g₀).comp (differentiable_blockParameter k differentiable_id)) ⟨c0, hg₀⟩
  obtain ⟨d, hd⟩ : ∃ d, d = cs - c := ⟨_, rfl⟩
  have hLd : Differentiable ℂ fun τ : ℂ => bp k (c + τ • d) := differentiable_blockParameter k (by fun_prop)
  have L1 : c + (1 : ℂ) • d = cs := by simp [hd]
  obtain ⟨r, Vv, hV, hdiv, g1, hg1⟩ := leadP K (n + 1) (fun τ => W (bp k (c + τ • d))) g₀ (ft_comp_differentiable_parameter hW hLd) (by
    show W (bp k (c + (1 : ℂ) • d)) g₀ ≠ 0
    rw [L1]; exact nzVk cs hcs)
  have cen : ∀ (z : IdeleGroup₃ K) g, Vv 0 ((scA (ι := Fin (n + 1)) z).1 * g) = ω.χ (z.1, 1) * Vv 0 g := fun z g => by
    have := leadingTerm_scalar_mul hW hLd hV hdiv z g
    simp only [zero_smul, add_zero] at this
    rw [this, hω z]
  refine ⟨_, whittakerRightTranslates_holds K n Vv ω hV uω cen ⟨g1, hg1⟩, fun ρ uρ => ?_⟩
  obtain ⟨lN', hlN'⟩ := exists_haarMeasure_archimedeanUnipotent K n
  obtain ⟨ν', hνh'⟩ : ∃ ν : Measure (ArchimedeanGL₃ K n), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨e', l', k', w, c', bk', hw, par', hpR, hpC, hc', hInd, hw0, hFac⟩ := hC K n ρ lN' ν' hn uρ hlN' hνh'
  obtain ⟨iL, iL', t1, t2, t3⟩ := hT K (n + 1) n e l k e' l' k' bk bk' par par'
  obtain ⟨i0, i0', u1, u2, u3⟩ := hT K (n + 1) n e l 0 e' l' 0 (fun w i h => by simp at h) (fun w i h => by simp at h)
    (fun w i j h => by simp at h) (fun w i j h => by simp at h)
  have h1 : InverseLFactorBounds₂ iL iL' := ⟨t1, t2, fun p => ⟨(t3 p).1, (t3 p).2.1⟩, fun p s hs => (t3 p).2.2.2.2.2.1 s hs⟩
  have h0 : InverseLFactorBounds₂ i0 i0' := ⟨u1, u2, fun p => ⟨(u3 p).1, (u3 p).2.1⟩, fun p s hs => (u3 p).2.2.2.2.2.1 s hs⟩
  have E1 : ∀ p : Par K (n + 1) × Par K n, MeromorphicEq (fun s => iL s p / iL' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) := fun p => (t3 p).2.2.2.2.1
  have E0 := fun p : Par K (n + 1) × Par K n => (u3 p).2.2.2.2.1
  have wc : Continuous (w (bp k' c')) := hw.cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨e', (bp k' c').1, l', c'.2, fun s => iL s (c, c'), fun s => iL' s (c, c'), hInd, E1 (c, c'), ⟨w (bp k' c'), wc, hw0, hFac, ?_⟩,
    ⟨(t3 (c, c')).1, (t3 (c, c')).2.1, fun s hs => (t3 (c, c')).2.2.1 s (str_p hc hc' hs),
      fun s hs => (t3 (c, c')).2.2.2.1 s (str_n hc hc' hs)⟩, fun s => ?_⟩
  · rintro νs hνs _ ⟨x, rfl⟩
    obtain ⟨c1, c2, c3'⟩ := hCv K n νs hνs
    have c3 : C3 K := fun m c g => c3' m c g
    obtain ⟨Vk', oVk', ⟨cs', hcs'⟩, sVk', -, -, smVk'⟩ := exists_open_block_parameter_set K n k' _ (fun _ => (1 : ℂ)) hw.sg (differentiable_const _) ⟨0, one_ne_zero⟩
    obtain ⟨V₀, o₀, ⟨μ₀, hμ₀⟩, J⟩ := exists_open_parameterSet hW
    obtain ⟨V₀', o₀', ⟨μ₀', hμ₀'⟩, J'⟩ := exists_open_parameterSet hw
    have blk : ∀ cb ∈ Vk, ∀ cb' ∈ Vk', ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => W (bp k cb) (eI K (n + 1) * g * x)) (w (bp k' cb')) s * iL s (cb, cb'))
        (fun s => DualZetaIntegral₃ νs (fun g => W (bp k cb) (eI K (n + 1) * g * x)) (w (bp k' cb')) (1 - s) * iL' s (cb, cb')) G := fun cb hb cb' hb' => by
      obtain ⟨z2, bz2⟩ := exists_inverseLFactor_ne_zero h1 (cb, cb')
      refine core hFE hL trP hνs c1 c2 c3 hn hlN hlN' hνh hνh' hW hw h0 E0 o₀ o₀' J J' x
        (L := fun τ => μ₀ + τ • (bp k cb - μ₀)) (L' := fun τ => μ₀' + τ • (bp k' cb' - μ₀')) (by fun_prop) (by fun_prop)
        (by simpa using hμ₀) (by simpa using hμ₀') (by simp) (by simp) (show HasSharpGauge₃ (cn k cb) (W (bp k cb)) from sVk hb) (show HasSharpGauge₃ (cn k' cb') (w (bp k' cb')) from sVk' hb')
        (abs_re_add_lt_quarter (c := cn k cb) (c' := cn k' cb') (smVk cb hb) (smVk' cb' hb'))
        (h1.ds _).1 (h1.ds _).2 bz2 (E1 _) (inverseLFactor_exp_growth h1 _)
    obtain ⟨d', hd'⟩ : ∃ d', d' = cs' - c' := ⟨_, rfl⟩
    have hLr : Differentiable ℂ fun τ : ℂ => bp k' (c' + τ • d') := differentiable_blockParameter k' (by fun_prop)
    have L1' : c' + (1 : ℂ) • d' = cs' := by simp [hd']
    have hP : Differentiable ℂ fun τ : ℂ => ((c + τ • d, c' + τ • d') : Par K (n + 1) × Par K n) := by fun_prop
    have c1c : Continuous fun τ : ℂ => c + τ • d := by fun_prop
    have c2c : Continuous fun τ : ℂ => c' + τ • d' := by fun_prop
    have oV : IsOpen ((((fun τ : ℂ => c + τ • d) ⁻¹' Vk ∩ (fun τ : ℂ => c' + τ • d') ⁻¹' Vk') ∩ Metric.ball 0 2) ∩ {0}ᶜ) :=
      (((oVk.preimage c1c).inter (oVk'.preimage c2c)).inter Metric.isOpen_ball).inter isOpen_compl_singleton
    have P0 : ((c + (0 : ℂ) • d, c' + (0 : ℂ) • d') : Par K (n + 1) × Par K n) = (c, c') := by simp
    have Q0 : c' + (0 : ℂ) • d' = c' := by simp
    have hGf : ∀ τ ∈ (((fun τ : ℂ => c + τ • d) ⁻¹' Vk ∩ (fun τ : ℂ => c' + τ • d') ⁻¹' Vk') ∩ Metric.ball 0 2) ∩ {0}ᶜ,
        ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) s * iL s (c + τ • d, c' + τ • d'))
          (fun s => DualZetaIntegral₃ νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) (1 - s) * iL' s (c + τ • d, c' + τ • d')) G := fun τ hτ => by
      obtain ⟨G, hG⟩ := blk _ hτ.1.1.1 _ hτ.1.1.2
      have hne : τ ^ r ≠ 0 := pow_ne_zero _ hτ.2
      have sc : ∀ g, W (bp k (c + τ • d)) (eI K (n + 1) * g * x) = τ ^ r * Vv τ (eI K (n + 1) * g * x) := fun g => hdiv τ _
      have q := EG_const_mul (τ ^ r)⁻¹ hG
      have e1 : (fun s => PsI νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) s * iL s (c + τ • d, c' + τ • d')) =
          fun s => (τ ^ r)⁻¹ * (PsI νs (fun g => W (bp k (c + τ • d)) (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) s * iL s (c + τ • d, c' + τ • d')) :=
        funext fun s => by rw [(ps_scale sc νs s).1, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have e2 : (fun s => DualZetaIntegral₃ νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) (1 - s) * iL' s (c + τ • d, c' + τ • d')) =
          fun s => (τ ^ r)⁻¹ * (DualZetaIntegral₃ νs (fun g => W (bp k (c + τ • d)) (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) (1 - s) * iL' s (c + τ • d, c' + τ • d')) :=
        funext fun s => by rw [(ps_scale sc νs (1 - s)).2, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      exact ⟨_, by rw [e1, e2]; exact q⟩
    obtain ⟨G, y, dG, eG, pG⟩ := polynomial_bound_step_of_exp_bound (T := 1 + 2 * ‖((c, c') : Par K (n + 1) × Par K n)‖) hL c2 c3 hV (ft_comp_differentiable_parameter hw hLr) x
      (aa := fun s τ => iL s (c + τ • d, c' + τ • d')) (bb := fun s τ => iL' s (c + τ • d, c' + τ • d')) oV
      ⟨1, ⟨⟨⟨by show c + (1 : ℂ) • d ∈ Vk; rw [L1]; exact hcs, by show c' + (1 : ℂ) • d' ∈ Vk'; rw [L1']; exact hcs'⟩, by simp⟩, by simp⟩⟩ (fun τ hτ => hτ.1.2) (fun τ => (h1.ds _).1) (fun τ => (h1.ds _).2)
      (fun s => (h1.dp s).1.comp hP) (fun s => (h1.dp s).2.comp hP) (inverseLFactor_exp_growth_uniform h1 hP.continuous 2) hGf
      (fun s hs => by
        show iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d') ≠ 0
        rw [P0]; exact ((t3 (c, c')).2.2.2.2.2.1 s hs).1)
      (fun a b => by
        obtain ⟨C, hC⟩ := (t3 (c, c')).2.2.2.2.2.2.1 a b
        refine ⟨C, fun s h1' h2 h3 => ?_⟩
        show ‖(iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d'))⁻¹‖ ≤ _
        rw [P0]; exact (hC s h1' h2 h3).1)
      (fun σ => by
        obtain ⟨C, N, hC⟩ := (t3 (c, c')).2.2.2.2.2.2.2.1 σ
        refine ⟨C, N, fun s h1' h2 => ?_⟩
        show ‖iL' s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d') / iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d')‖ ≤ _
        rw [P0]; exact (hC s h1' h2).2)
    rw [P0, Q0] at eG
    rw [P0] at pG
    have Tm := le_max_left (1 + 2 * ‖((c, c') : Par K (n + 1) × Par K n)‖) 0
    exact ⟨G, y, max (1 + 2 * ‖((c, c') : Par K (n + 1) × Par K n)‖) 0 + 2, dG, eG,
      fun s hs => (t3 (c, c')).2.2.2.2.2.1 s (by linarith), pG⟩
  · have e1 : ρ.parR = fun w => blockRealParameter (e' w) (k' w) (c'.1 w) := funext hpR
    have e2 : ρ.parC = fun w => prC (l' w) (c'.2 w) := funext hpC
    rw [e1, e2]
    exact (t3 (c, c')).2.2.2.2.2.2.2.2 s
end CyclicBaseChange.C.ArchimedeanStripBound
theorem CyclicBaseChange.C.archimedeanBoundAllTwists_of_hypotheses : ArchimedeanWhittakerTheory.R.FEs → ArchimedeanWhittakerTheory.R.SectionKernelFamily₂ → CyclicBaseChange.C.CuspFormFamilyExists → ArchimedeanWhittakerTheory.R.Conv → ArchimedeanWhittakerTheory.R.Link → CyclicBaseChange.C.ArchLFactorsWithZeros → CyclicBaseChange.C.ArchimedeanBoundAllTwists := CyclicBaseChange.C.ArchimedeanStripBound.archimedeanBoundAllTwists_of_inputs
theorem CyclicBaseChange.C.archimedeanBoundAllTwists_of_FamX_TrueX (hF : CyclicBaseChange.C.CuspFormFamilyExists) (hT : CyclicBaseChange.C.ArchLFactorsWithZeros) : CyclicBaseChange.C.ArchimedeanBoundAllTwists :=
  CyclicBaseChange.C.archimedeanBoundAllTwists_of_hypotheses ArchimedeanWhittakerTheory.functional_equations UnitaryWhittaker.A.famK hF UnitaryWhittaker.absolute_convergence_holds UnitaryWhittaker.continuation_link_holds hT
