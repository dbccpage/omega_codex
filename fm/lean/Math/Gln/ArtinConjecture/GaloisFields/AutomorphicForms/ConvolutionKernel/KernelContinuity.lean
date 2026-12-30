import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.AbstractKernel
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ArtinGaloisProofs.AutomorphicKernelBound
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}
  (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) {β : G → ℂ}
  (hc : Continuous β) (hs : HasCompactSupport β) (hD : IsFundamentalDomain Γ D μ)
include hfin hc hs hD

def kap (g : G) : Lp ℂ 2 (μ.restrict D) := (memLp_S hfin hc hs hD g).star.toLp (star (LatticeKernelSum Γ β g))

theorem kap_ae (g : G) : ∀ᵐ x ∂(μ.restrict D), star (kap hfin hc hs hD g x) = LatticeKernelSum Γ β g x := by
  filter_upwards [(memLp_S hfin hc hs hD g).star.coeFn_toLp] with x hx
  rw [kap, hx]; simp

theorem kap_ident {w : G → ℂ} (hw : AEStronglyMeasurable w μ) (hinv : ∀ (a : Γ) x, w ((a : G) * x) = w x)
    (hL2 : MemLp w 2 (μ.restrict D)) (g : G) :
    ∫ h, β h * w (g * h) ∂μ = ∫ x in D, w x * star (kap hfin hc hs hD g x) ∂μ := by
  rw [ident hfin hc hs hD hw hinv hL2 g]
  refine integral_congr_ae ?_
  filter_upwards [kap_ae hfin hc hs hD g] with x hx
  rw [hx, mul_comm]

theorem kap_norm : ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ g, ‖kap hfin hc hs hD g‖ ≤ Real.sqrt (cnt Γ (ConjugatedQuotientSet g (tsupport β)) * Kb) := by
  obtain ⟨C, -, hC⟩ := m_bd hfin hc hs
  have hI := lintegral_enorm_lt_top hfin hc hs (μ := μ)
  refine ⟨(ENNReal.ofReal C * ∫⁻ x, ‖β x‖ₑ ∂μ).toReal, ENNReal.toReal_nonneg, fun g => ?_⟩
  have h1 := eLp_le hfin hc hs (l2_S hfin hc hs hD C hC g)
    (memLp_S hfin hc hs hD g).aestronglyMeasurable
  have hne : ((cnt Γ (ConjugatedQuotientSet g (tsupport β)) : ℝ≥0∞) * ENNReal.ofReal C * ∫⁻ x, ‖β x‖ₑ ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hI.ne
  rw [kap, Lp.norm_toLp, eLpNorm_star]
  refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hne) h1).trans_eq ?_
  rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_natCast]

theorem kap_cont : Continuous (kap hfin hc hs hD) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have fact : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : G)
  have hK₁ : IsCompact ((fun p : G × G => p.1 * p.2) '' (U ×ˢ tsupport β)) := (hU.prod hs).image (by fun_prop)
  set n := cnt Γ (ConjugatedQuotientSet g₀ ((fun p : G × G => p.1 * p.2) '' (U ×ˢ tsupport β)))
  set I := ∫⁻ x, ‖β x‖ₑ ∂μ with hIdef
  have hI : I < ⊤ := lintegral_enorm_lt_top hfin hc hs
  set δ : G → ℝ≥0∞ := fun g => ⨆ h, ‖β (g⁻¹ * h) - β (g₀⁻¹ * h)‖ₑ with hδdef
  have hδ : Tendsto δ (𝓝 g₀) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact Eventually.of_forall fun _ => le_top
    have t : Tendsto (fun g : G => g⁻¹ * g₀) (𝓝 g₀) (𝓝 1) := by
      have : Continuous fun g : G => g⁻¹ * g₀ := by fun_prop
      simpa using this.tendsto g₀
    filter_upwards [t.eventually (eventually_norm_left_translate_sub_lt hc hs (ENNReal.toReal_pos hε.ne' hε'))] with g hg
    refine iSup_le fun h => ?_
    have := hg (g₀⁻¹ * h)
    rw [show g⁻¹ * g₀ * (g₀⁻¹ * h) = g⁻¹ * h by group] at this
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_toReal hε']
    exact ENNReal.ofReal_le_ofReal this.le
  have hu : Tendsto (fun g => ((n : ℝ≥0∞) * δ g * (2 * I)) ^ (1 / 2 : ℝ)) (𝓝 g₀) (𝓝 0) := by
    have h1 : Tendsto (fun g => (n : ℝ≥0∞) * δ g * (2 * I)) (𝓝 g₀) (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hδ (Or.inr (ENNReal.natCast_ne_top n)))
        (Or.inr (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hI.ne))
      simpa using this
    have := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h1
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  have hU' : ∀ᶠ g in 𝓝 g₀, g₀⁻¹ * g ∈ U := by
    have : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      simpa using (continuous_const_mul g₀⁻¹).tendsto g₀
    exact this hU1
  filter_upwards [hU'] with g hg
  have e1 : ⇑(kap hfin hc hs hD g) - ⇑(kap hfin hc hs hD g₀) =ᵐ[μ.restrict D]
      star fun x => ∑' a : Γ, (β (g⁻¹ * ((a : G) * x)) - β (g₀⁻¹ * ((a : G) * x))) := by
    filter_upwards [kap_ae hfin hc hs hD g, kap_ae hfin hc hs hD g₀] with x h1 h2
    have h1' := congrArg star h1
    have h2' := congrArg star h2
    simp only [star_star] at h1' h2'
    simp only [Pi.sub_apply, Pi.star_apply, h1', h2', LatticeKernelSum]
    rw [(summable_lattice_kernel hfin hc hs g x).tsum_sub (summable_lattice_kernel hfin hc hs g₀ x), star_sub]
  have hm := (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).congr e1).star
  rw [star_star] at hm
  rw [eLpNorm_congr_ae e1, eLpNorm_star]
  refine eLp_le hfin hc hs ?_ hm
  have hF : Measurable fun h => β (g⁻¹ * h) - β (g₀⁻¹ * h) :=
    ((hc.comp (continuous_const_mul _)).sub (hc.comp (continuous_const_mul _))).measurable
  have hn : ∀ x, ∃ s : Set Γ, s.Finite ∧ s.ncard ≤ n ∧
      ∀ a : Γ, (fun h => β (g⁻¹ * h) - β (g₀⁻¹ * h)) ((a : G) * x) ≠ 0 → a ∈ s := fun x =>
    ⟨_, fib_fin hfin g₀ x hK₁, fib_card hfin g₀ x hK₁, fun a ha => by
      by_cases h1 : β (g⁻¹ * ((a : G) * x)) = 0
      · have h2 : β (g₀⁻¹ * ((a : G) * x)) ≠ 0 := by intro h2; exact ha (by simp [h1, h2])
        exact ⟨(1, g₀⁻¹ * ((a : G) * x)), ⟨mem_of_mem_nhds hU1, subset_tsupport _ h2⟩, by simp⟩
      · exact ⟨(g₀⁻¹ * g, g⁻¹ * ((a : G) * x)), ⟨hg, subset_tsupport _ h1⟩, by simp only; group⟩⟩
  have L := (L2_bd hD hF (m := δ g)
    (fun h => le_iSup (fun h => ‖β (g⁻¹ * h) - β (g₀⁻¹ * h)‖ₑ) h) hn).1
  refine L.trans ?_
  gcongr
  calc ∫⁻ x, ‖β (g⁻¹ * x) - β (g₀⁻¹ * x)‖ₑ ∂μ ≤ ∫⁻ x, (‖β (g⁻¹ * x)‖ₑ + ‖β (g₀⁻¹ * x)‖ₑ) ∂μ :=
        lintegral_mono fun x => enorm_sub_le
    _ = I + I := by
        rw [lintegral_add_left (show Measurable fun x => ‖β (g⁻¹ * x)‖ₑ from
          (hc.comp (continuous_const_mul _)).measurable.enorm), lintegral_enorm_inv_mul_left hfin hc hs,
          lintegral_enorm_inv_mul_left hfin hc hs]
    _ = 2 * I := (two_mul I).symm

theorem ker_abs : ∃ κ : G → Lp ℂ 2 (μ.restrict D), Continuous κ ∧
    (∀ w : G → ℂ, AEStronglyMeasurable w μ → (∀ (a : Γ) x, w ((a : G) * x) = w x) → MemLp w 2 (μ.restrict D) →
      ∀ g, ∫ h, β h * w (g * h) ∂μ = ∫ x in D, w x * star (κ g x) ∂μ) ∧
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ g, ‖κ g‖ ≤ Real.sqrt (cnt Γ (ConjugatedQuotientSet g (tsupport β)) * Kb) :=
  ⟨kap hfin hc hs hD, kap_cont hfin hc hs hD, fun w hw hinv hL2 g => kap_ident hfin hc hs hD hw hinv hL2 g,
    kap_norm hfin hc hs hD⟩

end ArtinGaloisProofs.AutomorphicKernelBound
