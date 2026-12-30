import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Gauges
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Statements
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanZetaAssembly
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R SymplecticTransfer ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates BaseChangeAndInduction
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem exists_open_parameterSet {lN : Measure (ArchUnipotent K m)} {ν : Measure (ArchimedeanGL₃ K m)} {e l k} {w : Par K m → ArchimedeanGL₃ K m → ℂ} (h : EntireWhittakerFamily₂ lN ν e l k w) :
    ∃ V : Set (Par K m), IsOpen V ∧ V.Nonempty ∧ LocalFunctionalEquationLocus lN ν e l w V := by
  obtain ⟨V, o, ne, s, c, -, sm⟩ := exists_open_block_parameter_set K m 0 _ (fun _ => (1 : ℂ)) h.jac (differentiable_const _) ⟨0, one_ne_zero⟩
  refine ⟨V, o, ne, fun μ hμ => ⟨c hμ, ?_, fun i => ?_⟩⟩
  · obtain ⟨a, f, t, sf, e1, e2⟩ := s hμ
    exact ⟨a, f, t, sf, e1, e2⟩
  · have := sm μ hμ i
    rwa [cn0] at this

theorem str_pos {c : Par K (n + 1)} {c' : Par K n} {α : ℝ} (h : ∀ i, (∀ w, |(c.1 w i).re| ≤ α) ∧ ∀ w, |(c.2 w i).re| ≤ α)
    (h' : ∀ i, (∀ v, (c'.1 v i).re = 0) ∧ ∀ v, (c'.2 v i).re = 0) {s : ℂ} (hs : α < s.re) : Str 0 ⊤ s c c' := by
  refine fun i j => ⟨fun w => ⟨?_, EReal.coe_lt_top _⟩, fun w => ⟨?_, EReal.coe_lt_top _⟩⟩
  · have a := abs_le.1 ((h i).1 w); have b := (h' j).1 w
    have : 0 < (s + c.1 w i + c'.1 w j).re := by simp only [Complex.add_re, b]; linarith
    exact_mod_cast this
  · have a := abs_le.1 ((h i).2 w); have b := (h' j).2 w
    have : 0 < (s + c.2 w i + c'.2 w j).re := by simp only [Complex.add_re, b]; linarith
    exact_mod_cast this

theorem str_neg {c : Par K (n + 1)} {c' : Par K n} {α : ℝ} (h : ∀ i, (∀ w, |(c.1 w i).re| ≤ α) ∧ ∀ w, |(c.2 w i).re| ≤ α)
    (h' : ∀ i, (∀ v, (c'.1 v i).re = 0) ∧ ∀ v, (c'.2 v i).re = 0) {s : ℂ} (hs : s.re < 1 - α) : Str ⊥ 1 s c c' := by
  refine fun i j => ⟨fun w => ⟨EReal.bot_lt_coe _, ?_⟩, fun w => ⟨EReal.bot_lt_coe _, ?_⟩⟩
  · have a := abs_le.1 ((h i).1 w); have b := (h' j).1 w
    have : (s + c.1 w i + c'.1 w j).re < 1 := by simp only [Complex.add_re, b]; linarith
    exact_mod_cast this
  · have a := abs_le.1 ((h i).2 w); have b := (h' j).2 w
    have : (s + c.2 w i + c'.2 w j).re < 1 := by simp only [Complex.add_re, b]; linarith
    exact_mod_cast this

theorem leadingTerm_scalar_mul {lN : Measure (ArchUnipotent K (n + 1))} {ν : Measure (ArchimedeanGL₃ K (n + 1))} {e l k} {W : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} (hW : EntireWhittakerFamily₂ lN ν e l k W)
    {L : ℂ → Par K (n + 1)} (hL : Differentiable ℂ L) {r : ℕ} {Vv : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ} (hV : FT Vv)
    (hd : ∀ τ g, W (L τ) g = τ ^ r * Vv τ g) (z : IdeleGroup₃ K) (g : ArchimedeanGL₃ K (n + 1)) :
    Vv 0 ((scA (ι := Fin (n + 1)) z).1 * g) = cZ e l (L 0) z * Vv 0 g := by
  have cA : Continuous fun τ => Vv τ ((scA (ι := Fin (n + 1)) z).1 * g) := (hV.hol _).continuous
  have cB : Continuous fun τ => cZ e l (L τ) z * Vv τ g := ((continuous_cZ e l z).comp hL.continuous).mul (hV.hol _).continuous
  have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) cA cB fun τ hτ => by
    have t0 : τ ^ r ≠ 0 := pow_ne_zero _ hτ
    have a := hW.cen (L τ) z g
    rw [hd, hd] at a
    refine mul_left_cancel₀ t0 ?_
    rw [a]; ring
  exact congrFun this 0

set_option synthInstance.maxHeartbeats 200000 in
theorem archimedeanZeta_of_families_aux : FEs → SectionKernelFamily₂ → TemperedCuspFormFamily → Conv → Link → UnitaryWhittaker.TrueL' → UnitaryWhittaker.A.ArchB2 := by
  intro hFE hK hC hCv hL hT K _ _ n e l k c α ω hn uω bk par hc hα hω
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
  refine ⟨_, whittakerRightTranslates_holds K n Vv ω hV uω cen ⟨g1, hg1⟩, fun ρ uρ tρ => ?_⟩
  obtain ⟨lN', hlN'⟩ := exists_haarMeasure_archimedeanUnipotent K n
  obtain ⟨ν', hνh'⟩ : ∃ ν : Measure (ArchimedeanGL₃ K n), ν.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨e', l', k', w, c', bk', hw, hc', par', hInd, hw0, hFac⟩ := hC K n ρ lN' ν' hn uρ tρ hlN' hνh'
  obtain ⟨iL, iL', t1, t2, t3⟩ := hT K (n + 1) n e l k e' l' k' bk bk' par par'
  obtain ⟨i0, i0', u1, u2, u3⟩ := hT K (n + 1) n e l 0 e' l' 0 (fun w i h => by simp at h) (fun w i h => by simp at h)
    (fun w i j h => by simp at h) (fun w i j h => by simp at h)
  have h1 : InverseLFactorBounds₂ iL iL' := ⟨t1, t2, fun p => ⟨(t3 p).1, (t3 p).2.1⟩, fun p s hs => (t3 p).2.2.2.2.2.1 s hs⟩
  have h0 : InverseLFactorBounds₂ i0 i0' := ⟨u1, u2, fun p => ⟨(u3 p).1, (u3 p).2.1⟩, fun p s hs => (u3 p).2.2.2.2.2.1 s hs⟩
  have E1 : ∀ p : Par K (n + 1) × Par K n, MeromorphicEq (fun s => iL s p / iL' s p) (TateGammaProduct e l (bp k p.1) e' l' (bp k' p.2)) := fun p => (t3 p).2.2.2.2.1
  have E0 := fun p : Par K (n + 1) × Par K n => (u3 p).2.2.2.2.1
  have hcn' : ∀ i, (∀ v, ((cn k' c').1 v i).re = 0) ∧ ∀ v, ((cn k' c').2 v i).re = 0 := hc'
  have wc : Continuous (w (bp k' c')) := hw.cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨e', (bp k' c').1, l', c'.2, fun s => iL s (c, c') / iL' s (c, c'), hInd, E1 (c, c'), ⟨w (bp k' c'), wc, hw0, hFac, ?_⟩, ?_⟩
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
    have an : ∀ s : ℂ, α < s.re → iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d') ≠ 0 := fun s hs => by
      rw [P0]; exact (t3 (c, c')).2.2.1 s (str_pos hc hcn' hs)
    have bn : ∀ s : ℂ, s.re < 1 - α → iL' s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d') ≠ 0 := fun s hs => by
      rw [P0]; exact (t3 (c, c')).2.2.2.1 s (str_neg hc hcn' hs)
    obtain ⟨M, Md, hM, hMd, hE⟩ := fin_step (α := α) (T := 1 + 2 * ‖((c, c') : Par K (n + 1) × Par K n)‖) hL c2 c3 hV (ft_comp_differentiable_parameter hw hLr) x
      (aa := fun s τ => iL s (c + τ • d, c' + τ • d')) (bb := fun s τ => iL' s (c + τ • d, c' + τ • d')) oV
      ⟨1, ⟨⟨⟨by show c + (1 : ℂ) • d ∈ Vk; rw [L1]; exact hcs, by show c' + (1 : ℂ) • d' ∈ Vk'; rw [L1']; exact hcs'⟩, by simp⟩, by simp⟩⟩ (fun τ hτ => hτ.1.2) (fun τ => (h1.ds _).1) (fun τ => (h1.ds _).2)
      (fun s => (h1.dp s).1.comp hP) (fun s => (h1.dp s).2.comp hP) (inverseLFactor_exp_growth_uniform h1 hP.continuous 2) hGf an bn
      (fun a b => by
        obtain ⟨C, hC⟩ := (t3 (c, c')).2.2.2.2.2.2.1 a b
        refine ⟨C, fun s h1' h2 h3 => ?_⟩
        show ‖(iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d'))⁻¹‖ ≤ _
        rw [P0]; exact (hC s h1' h2 h3).1)
      (fun a b => by
        obtain ⟨C, hC⟩ := (t3 (c, c')).2.2.2.2.2.2.1 a b
        refine ⟨C, fun s h1' h2 h3 => ?_⟩
        show ‖(iL' s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d'))⁻¹‖ ≤ _
        rw [P0]; exact (hC s h1' h2 h3).2)
      (fun σ => by
        obtain ⟨C, N, hC⟩ := (t3 (c, c')).2.2.2.2.2.2.2 σ
        refine ⟨C, N, fun s h1' h2 => ?_⟩
        show ‖iL' s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d') / iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d')‖ ≤ _
        rw [P0]; exact (hC s h1' h2).2)
      (fun σ => by
        obtain ⟨C, N, hC⟩ := (t3 (c, c')).2.2.2.2.2.2.2 σ
        refine ⟨C, N, fun s h1' h2 => ?_⟩
        show ‖iL s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d') / iL' s (c + (0 : ℂ) • d, c' + (0 : ℂ) • d')‖ ≤ _
        rw [P0]; exact (hC s h1' h2).1)
    beta_reduce at hM hMd hE
    rw [Q0] at hM hMd
    refine ⟨M, Md, hM, hMd, fun s s1 s2 => ?_⟩
    have := hE s s1 s2
    rwa [P0] at this
  · exact ((t3 (c, c')).1.continuous.continuousOn).div (t3 (c, c')).2.1.continuous.continuousOn
      fun s hs => (t3 (c, c')).2.2.2.1 s (str_neg hc hcn' hs.2)

end UnitaryWhittaker.ArchimedeanZetaAssembly
theorem UnitaryWhittaker.archimedeanZeta_of_families : ArchimedeanWhittakerTheory.R.FEs → ArchimedeanWhittakerTheory.R.SectionKernelFamily₂ → ArchimedeanWhittakerTheory.R.TemperedCuspFormFamily → ArchimedeanWhittakerTheory.R.Conv → ArchimedeanWhittakerTheory.R.Link → UnitaryWhittaker.TrueL' → UnitaryWhittaker.A.ArchB2 := UnitaryWhittaker.ArchimedeanZetaAssembly.archimedeanZeta_of_families_aux
