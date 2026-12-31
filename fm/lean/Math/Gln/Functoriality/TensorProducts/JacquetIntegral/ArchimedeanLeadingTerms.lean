import Gln.Functoriality.TensorProducts.JacquetIntegral.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanBound
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CuspFormFamily
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.A
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction UnitaryWhittaker.ArchimedeanZetaAssembly CyclicBaseChange.C.ArchimedeanStripBound
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem archimedeanTheoremForLeadingTerms_proof : ArchimedeanTheoremForLeadingTerms := by
  intro K _ _ n e l k c lN ν 𝒲 hn hlN hνh bk par h𝒲
  have := hlN
  have := hνh
  intro ρ uρ
  obtain ⟨lN', hlN'⟩ := exists_haarMeasure_archimedeanUnipotent K n
  obtain ⟨ν', hνh'⟩ : ∃ ν : Measure (ArchimedeanGL₃ K n), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨e', l', k', w, c', bk', hw, par', hpR, hpC, hc', hInd, hw0, hFac⟩ := CyclicBaseChange.C.cuspFormFamilyExists_holds K n ρ lN' ν' hn uρ hlN' hνh'
  obtain ⟨iL, iL', t1, t2, t3⟩ := CyclicBaseChange.C.archLFactorsWithZeros_holds K (n + 1) n e l k e' l' k' bk bk' par par'
  obtain ⟨i0, i0', u1, u2, u3⟩ := CyclicBaseChange.C.archLFactorsWithZeros_holds K (n + 1) n e l 0 e' l' 0 (fun w i h => by simp at h) (fun w i h => by simp at h)
    (fun w i j h => by simp at h) (fun w i j h => by simp at h)
  have h1 : InverseLFactorBounds₂ iL iL' := ⟨t1, t2, fun p => ⟨(t3 p).1, (t3 p).2.1⟩, fun p s hs => (t3 p).2.2.2.2.2.1 s hs⟩
  have h0 : InverseLFactorBounds₂ i0 i0' := ⟨u1, u2, fun p => ⟨(u3 p).1, (u3 p).2.1⟩, fun p s hs => (u3 p).2.2.2.2.2.1 s hs⟩
  have E1 : ∀ p : Par K (n + 1) × Par K n, MeromorphicEq (fun s => iL s p / iL' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) :=
    fun p => (t3 p).2.2.2.2.1
  have E0 := fun p : Par K (n + 1) × Par K n => (u3 p).2.2.2.2.1
  have wc : Continuous (w (bp k' c')) := hw.cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨e', l', k', c', fun s => iL s (c, c'), fun s => iL' s (c, c'), bk', par', hpR, hpC, E1 (c, c'),
    ⟨w (bp k' c'), wc, hw0, hFac, ?_⟩, (t3 (c, c')).1, (t3 (c, c')).2.1, fun s hs => (t3 (c, c')).2.2.1 s hs,
    fun s hs => (t3 (c, c')).2.2.2.1 s hs, fun s => ?_⟩
  · intro νs hνs W hW
    obtain ⟨W₀, x, ⟨Vv, r, t, V, O, cs, hV, hV0, ht, hWF, hdiv, oO, hcs, smO, sgO⟩, rfl⟩ := h𝒲 W hW
    subst hV0
    obtain ⟨c1, c2, c3'⟩ := UnitaryWhittaker.absolute_convergence_holds K n νs hνs
    have c3 : C3 K := fun m c g => c3' m c g
    obtain ⟨Vk', oVk', ⟨cs', hcs'⟩, sVk', -, -, smVk'⟩ := exists_open_block_parameter_set K n k' _ (fun _ => (1 : ℂ)) hw.sg (differentiable_const _) ⟨0, one_ne_zero⟩
    obtain ⟨V₀, o₀, ⟨μ₀, hμ₀⟩, J⟩ := exists_open_parameterSet hWF
    obtain ⟨V₀', o₀', ⟨μ₀', hμ₀'⟩, J'⟩ := exists_open_parameterSet hw
    have blk : ∀ cb ∈ O, ∀ cb' ∈ Vk', ∃ G, IsEntireGluing (1 / 4)
        (fun s => PsI νs (fun g => V (bp k cb) (eI K (n + 1) * g * x)) (w (bp k' cb')) s * iL s (cb, cb'))
        (fun s => DualZetaIntegral₃ νs (fun g => V (bp k cb) (eI K (n + 1) * g * x)) (w (bp k' cb')) (1 - s) * iL' s (cb, cb')) G :=
      fun cb hb cb' hb' => by
      obtain ⟨z2, bz2⟩ := exists_inverseLFactor_ne_zero h1 (cb, cb')
      refine core ArchimedeanWhittakerTheory.functional_equations UnitaryWhittaker.continuation_link_holds trP hνs c1 c2 c3 hn hlN hlN' hνh hνh' hWF hw h0 E0 o₀ o₀' J J' x
        (L := fun τ => μ₀ + τ • (bp k cb - μ₀)) (L' := fun τ => μ₀' + τ • (bp k' cb' - μ₀')) (by fun_prop) (by fun_prop)
        (by simpa using hμ₀) (by simpa using hμ₀') (by simp) (by simp) (show HasSharpGauge₃ (cn k cb) (V (bp k cb)) from sgO cb hb)
        (show HasSharpGauge₃ (cn k' cb') (w (bp k' cb')) from sVk' hb')
        (abs_re_add_lt_quarter (c := cn k cb) (c' := cn k' cb') (smO cb hb) (smVk' cb' hb'))
        (h1.ds _).1 (h1.ds _).2 bz2 (E1 _) (inverseLFactor_exp_growth h1 _)
    obtain ⟨d, hd⟩ : ∃ d, d = cs - c := ⟨_, rfl⟩
    have L1 : c + (1 : ℂ) • d = cs := by simp [hd]
    obtain ⟨d', hd'⟩ : ∃ d', d' = cs' - c' := ⟨_, rfl⟩
    have hLr : Differentiable ℂ fun τ : ℂ => bp k' (c' + τ • d') := differentiable_blockParameter k' (by fun_prop)
    have L1' : c' + (1 : ℂ) • d' = cs' := by simp [hd']
    have hP : Differentiable ℂ fun τ : ℂ => ((c + τ • d, c' + τ • d') : Par K (n + 1) × Par K n) := by fun_prop
    have c1c : Continuous fun τ : ℂ => c + τ • d := by fun_prop
    have c2c : Continuous fun τ : ℂ => c' + τ • d' := by fun_prop
    have oV : IsOpen ((((fun τ : ℂ => c + τ • d) ⁻¹' O ∩ (fun τ : ℂ => c' + τ • d') ⁻¹' Vk') ∩ Metric.ball 0 2) ∩ {0}ᶜ) :=
      (((oO.preimage c1c).inter (oVk'.preimage c2c)).inter Metric.isOpen_ball).inter isOpen_compl_singleton
    have P0 : ((c + (0 : ℂ) • d, c' + (0 : ℂ) • d') : Par K (n + 1) × Par K n) = (c, c') := by simp
    have Q0 : c' + (0 : ℂ) • d' = c' := by simp
    have hGf : ∀ τ ∈ (((fun τ : ℂ => c + τ • d) ⁻¹' O ∩ (fun τ : ℂ => c' + τ • d') ⁻¹' Vk') ∩ Metric.ball 0 2) ∩ {0}ᶜ,
        ∃ G, IsEntireGluing (1 / 4) (fun s => PsI νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) s * iL s (c + τ • d, c' + τ • d'))
          (fun s => DualZetaIntegral₃ νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) (1 - s) * iL' s (c + τ • d, c' + τ • d')) G :=
      fun τ hτ => by
      obtain ⟨G, hG⟩ := blk _ hτ.1.1.1 _ hτ.1.1.2
      have hne : τ ^ r * t ≠ 0 := mul_ne_zero (pow_ne_zero _ hτ.2) ht
      have sc : ∀ g, V (bp k (c + τ • d)) (eI K (n + 1) * g * x) = (τ ^ r * t) * Vv τ (eI K (n + 1) * g * x) := fun g => by
        rw [hd]; exact hdiv τ _
      have q := EG_const_mul (τ ^ r * t)⁻¹ hG
      have e1 : (fun s => PsI νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) s * iL s (c + τ • d, c' + τ • d')) =
          fun s => (τ ^ r * t)⁻¹ * (PsI νs (fun g => V (bp k (c + τ • d)) (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) s *
            iL s (c + τ • d, c' + τ • d')) :=
        funext fun s => by rw [(ps_scale sc νs s).1, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have e2 : (fun s => DualZetaIntegral₃ νs (fun g => Vv τ (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) (1 - s) * iL' s (c + τ • d, c' + τ • d')) =
          fun s => (τ ^ r * t)⁻¹ * (DualZetaIntegral₃ νs (fun g => V (bp k (c + τ • d)) (eI K (n + 1) * g * x)) (w (bp k' (c' + τ • d'))) (1 - s) *
            iL' s (c + τ • d, c' + τ • d')) :=
        funext fun s => by rw [(ps_scale sc νs (1 - s)).2, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      exact ⟨_, by rw [e1, e2]; exact q⟩
    obtain ⟨G, y, dG, eG, pG⟩ := polynomial_bound_step_of_exp_bound (T := 1 + 2 * ‖((c, c') : Par K (n + 1) × Par K n)‖) UnitaryWhittaker.continuation_link_holds c2 c3 hV (ft_comp_differentiable_parameter hw hLr) x
      (aa := fun s τ => iL s (c + τ • d, c' + τ • d')) (bb := fun s τ => iL' s (c + τ • d, c' + τ • d')) oV
      ⟨1, ⟨⟨⟨by show c + (1 : ℂ) • d ∈ O; rw [L1]; exact hcs, by show c' + (1 : ℂ) • d' ∈ Vk'; rw [L1']; exact hcs'⟩, by simp⟩,
        by simp⟩⟩ (fun τ hτ => hτ.1.2) (fun τ => (h1.ds _).1) (fun τ => (h1.ds _).2)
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
  · have e1 : ρ.parR = fun w => CyclicBaseChange.C.blockRealParameter (e' w) (k' w) (c'.1 w) := funext hpR
    have e2 : ρ.parC = fun w => CyclicBaseChange.C.prC (l' w) (c'.2 w) := funext hpC
    rw [e1, e2]
    exact (t3 (c, c')).2.2.2.2.2.2.2.2 s
end FontaineMazurTheory.J.A
namespace FontaineMazurTheory.J
theorem archimedeanTheoremForLeadingTerms_holds : ArchimedeanTheoremForLeadingTerms := A.archimedeanTheoremForLeadingTerms_proof
end FontaineMazurTheory.J
