import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.LatticePointCounting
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

theorem L2_bd (hD : IsFundamentalDomain Γ D μ) {F : G → ℂ} (hF : Measurable F) {m : ℝ≥0∞}
    (hm : ∀ h, ‖F h‖ₑ ≤ m) {n : ℕ}
    (hn : ∀ x, ∃ s : Set Γ, s.Finite ∧ s.ncard ≤ n ∧ ∀ a : Γ, F ((a : G) * x) ≠ 0 → a ∈ s) :
    ∫⁻ x in D, ‖∑' a : Γ, F ((a : G) * x)‖ₑ ^ 2 ∂μ ≤ (n * m) * ∫⁻ x, ‖F x‖ₑ ∂μ ∧
      ∫⁻ x in D, (∑' a : Γ, ‖F ((a : G) * x)‖ₑ) ^ 2 ∂μ ≤ (n * m) * ∫⁻ x, ‖F x‖ₑ ∂μ := by
  have hmeas : ∀ a : Γ, Measurable fun x => ‖F ((a : G) * x)‖ₑ := fun a =>
    (hF.comp (continuous_const_mul (a : G)).measurable).enorm
  have key : ∫⁻ x in D, (n * m) * ∑' a : Γ, ‖F ((a : G) * x)‖ₑ ∂μ = (n * m) * ∫⁻ x, ‖F x‖ₑ ∂μ := by
    rw [lintegral_const_mul _ (Measurable.ennreal_tsum hmeas),
      lintegral_fundamentalDomain_tsum_unfold hD (fun x => ‖F x‖ₑ) fun a => (hmeas a).aemeasurable]
  constructor
  · refine (lintegral_mono fun x => ?_).trans key.le
    obtain ⟨s, hs, hsn, hsupp⟩ := hn x
    exact (pt_sq hs hsupp hm hsn).1
  · refine (lintegral_mono fun x => ?_).trans key.le
    obtain ⟨s, hs, hsn, hsupp⟩ := hn x
    exact (pt_sq hs hsupp hm hsn).2

variable (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) {β : G → ℂ}
  (hc : Continuous β) (hs : HasCompactSupport β)
include hfin hc hs

theorem hn_one (g : G) : ∀ x, ∃ s : Set Γ, s.Finite ∧ s.ncard ≤ cnt Γ (ConjugatedQuotientSet g (tsupport β)) ∧
    ∀ a : Γ, (fun h => β (g⁻¹ * h)) ((a : G) * x) ≠ 0 → a ∈ s := fun x =>
  ⟨_, fib_fin hfin g x hs, fib_card hfin g x hs, fun a ha => subset_tsupport _ ha⟩

theorem lintegral_enorm_lt_top : ∫⁻ x, ‖β x‖ₑ ∂μ < ⊤ :=
  hasFiniteIntegral_iff_enorm.1 (hc.integrable_of_hasCompactSupport hs).hasFiniteIntegral

theorem lintegral_enorm_inv_mul_left (g : G) : ∫⁻ x, ‖β (g⁻¹ * x)‖ₑ ∂μ = ∫⁻ x, ‖β x‖ₑ ∂μ :=
  lintegral_mul_left_eq_self (fun x => ‖β x‖ₑ) g⁻¹

theorem m_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖β h‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun h => by
    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal ((hC h).trans (le_max_left _ _))⟩

theorem summable_lattice_kernel (g x : G) : Summable fun a : Γ => β (g⁻¹ * ((a : G) * x)) :=
  summable_of_ne_finset_zero (s := (fib_fin hfin g x hs).toFinset) fun a ha =>
    image_eq_zero_of_notMem_tsupport fun hm => ha ((fib_fin hfin g x hs).mem_toFinset.2 hm)

theorem l2_S (hD : IsFundamentalDomain Γ D μ) (C : ℝ) (hC : ∀ h, ‖β h‖ₑ ≤ ENNReal.ofReal C) (g : G) :
    ∫⁻ x in D, ‖LatticeKernelSum Γ β g x‖ₑ ^ 2 ∂μ ≤ (cnt Γ (ConjugatedQuotientSet g (tsupport β)) * ENNReal.ofReal C) * ∫⁻ x, ‖β x‖ₑ ∂μ := by
  have := (L2_bd hD (F := fun h => β (g⁻¹ * h)) (hc.comp (continuous_const_mul _)).measurable
    (fun h => hC _) (hn_one hfin hc hs g)).1
  rwa [lintegral_enorm_inv_mul_left hfin hc hs] at this

theorem eLp_le {ν : Measure G} {f : G → ℂ} {B : ℝ≥0∞} (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≤ B)
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ≤ B ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow h (by norm_num)

theorem memLp_S (hD : IsFundamentalDomain Γ D μ) (g : G) : MemLp (LatticeKernelSum Γ β g) 2 (μ.restrict D) := by
  obtain ⟨C, -, hC⟩ := m_bd hfin hc hs
  refine memLp_iff.2 ((eLp_le hfin hc hs (l2_S hfin hc hs hD C hC g)
    (continuous_Sf hfin hc hs g).aestronglyMeasurable).trans_lt ?_)
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (lintegral_enorm_lt_top hfin hc hs).ne)

theorem ident (hD : IsFundamentalDomain Γ D μ) {w : G → ℂ} (hw : AEStronglyMeasurable w μ)
    (hinv : ∀ (a : Γ) x, w ((a : G) * x) = w x) (hL2 : MemLp w 2 (μ.restrict D)) (g : G) :
    ∫ h, β h * w (g * h) ∂μ = ∫ x in D, LatticeKernelSum Γ β g x * w x ∂μ := by
  obtain ⟨i1, i2⟩ := smul_inst (Γ := Γ) (μ := μ)
  obtain ⟨C, -, hC⟩ := m_bd hfin hc hs
  have hmeasβ : ∀ a : Γ, Measurable fun x => ‖β (g⁻¹ * ((a : G) * x))‖ₑ := fun a =>
    (hc.comp (by fun_prop)).measurable.enorm
  have hw2 : ∫⁻ x in D, ‖w x‖ₑ ^ 2 ∂μ < ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hL2.eLpNorm_lt_top
    simpa [ENNReal.rpow_two] using this
  have hterm : ∀ a : Γ, AEMeasurable (fun x => ‖β (g⁻¹ * ((a : G) * x))‖ₑ * ‖w x‖ₑ) (μ.restrict D) := fun a =>
    (hmeasβ a).aemeasurable.mul (hw.enorm.mono_measure Measure.restrict_le_self)
  have Lb := (L2_bd hD (F := fun h => β (g⁻¹ * h)) (hc.comp (continuous_const_mul _)).measurable
    (fun h => hC _) (hn_one hfin hc hs g)).2
  have J : ∑' a : Γ, ∫⁻ x in D, ‖β (g⁻¹ * ((a : G) * x)) * w x‖ₑ ∂μ < ⊤ := by
    simp_rw [enorm_mul]
    rw [← lintegral_tsum hterm]
    simp_rw [ENNReal.tsum_mul_right]
    calc ∫⁻ x in D, (∑' a : Γ, ‖β (g⁻¹ * ((a : G) * x))‖ₑ) * ‖w x‖ₑ ∂μ
        ≤ ∫⁻ x in D, ((∑' a : Γ, ‖β (g⁻¹ * ((a : G) * x))‖ₑ) ^ 2 + ‖w x‖ₑ ^ 2) ∂μ :=
          lintegral_mono fun x => mul_le_sq_add_sq_ennreal _ _
      _ = ∫⁻ x in D, (∑' a : Γ, ‖β (g⁻¹ * ((a : G) * x))‖ₑ) ^ 2 ∂μ + ∫⁻ x in D, ‖w x‖ₑ ^ 2 ∂μ :=
          lintegral_add_left ((Measurable.ennreal_tsum hmeasβ).pow_const 2) _
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨Lb.trans_lt ?_, hw2⟩
          rw [lintegral_enorm_inv_mul_left hfin hc hs]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
            (lintegral_enorm_lt_top hfin hc hs)
  have hFint : Integrable (fun x => β (g⁻¹ * x) * w x) μ := by
    refine ⟨(hc.comp (continuous_const_mul g⁻¹)).aestronglyMeasurable.mul hw, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hD.lintegral_eq_tsum'' (fun x => ‖β (g⁻¹ * x) * w x‖ₑ)]
    convert J using 4 with a x
    simp only [Subgroup.smul_def, smul_eq_mul, hinv]
  calc ∫ h, β h * w (g * h) ∂μ = ∫ x, (fun x => β (g⁻¹ * x) * w x) (g * x) ∂μ := by
        congr 1; ext h; simp
    _ = ∫ x, β (g⁻¹ * x) * w x ∂μ := integral_mul_left_eq_self (μ := μ) (fun x => β (g⁻¹ * x) * w x) g
    _ = ∑' a : Γ, ∫ x in D, (fun x => β (g⁻¹ * x) * w x) (a • x) ∂μ := hD.integral_eq_tsum'' _ hFint
    _ = ∑' a : Γ, ∫ x in D, β (g⁻¹ * ((a : G) * x)) * w x ∂μ := by
        congr 1; ext a; congr 1; ext x; simp only [Subgroup.smul_def, smul_eq_mul, hinv]
    _ = ∫ x in D, ∑' a : Γ, β (g⁻¹ * ((a : G) * x)) * w x ∂μ :=
        (integral_tsum (fun a => ((hc.comp (by fun_prop)).aestronglyMeasurable.mul
          (hw.mono_measure Measure.restrict_le_self))) J.ne).symm
    _ = ∫ x in D, LatticeKernelSum Γ β g x * w x ∂μ := by
        congr 1; ext x; simp only [LatticeKernelSum]; exact tsum_mul_right

end ArtinGaloisProofs.AutomorphicKernelBound
