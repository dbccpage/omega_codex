import Gln.Functoriality.TensorProducts.JacquetIntegral.Defs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Main
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.K
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem spread {c : ℝ} {D : Par K m → ℂ} (hD : DifferentiableOn ℂ D (BlockParameterCone₂ (0 : RP K → Fin m → ℕ)))
    (h0 : ∀ μ, Cone (max c 1) μ → D μ = 0) : ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), D μ = 0 := by
  have hsub : ∀ μ' ∈ Metric.ball (ArchimedeanHeightBounds.μs (K := K) (m := m) (|max c 1| + 2)) 1, Cone (max c 1) μ' :=
    fun μ' h' => ArchimedeanHeightBounds.ball_cone _ h'
  exact ArchimedeanWhittakerTheory.idThm (isOpen_BCone₂ 0) (convex_BCone 0) hD Metric.isOpen_ball ⟨_, Metric.mem_ball_self one_pos⟩
    (fun μ' h' => cone_B0 (lt_of_lt_of_le one_pos (le_max_right _ _)) (hsub μ' h')) (fun μ' h' => h0 μ' (hsub μ' h'))

theorem kill {J₀ D : Par K m → ℂ} (hJ : DifferentiableOn ℂ J₀ (BlockParameterCone₂ (0 : RP K → Fin m → ℕ))) {μ₁ : Par K m}
    (h1 : μ₁ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) (hJ1 : J₀ μ₁ ≠ 0) (hD : Differentiable ℂ D)
    (h0 : ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), D μ * J₀ μ = 0) (μ : Par K m) : D μ = 0 := by
  have oO : IsOpen (BlockParameterCone₂ (0 : RP K → Fin m → ℕ) ∩ J₀ ⁻¹' {0}ᶜ) :=
    hJ.continuousOn.isOpen_inter_preimage (isOpen_BCone₂ 0) isOpen_compl_singleton
  refine ArchimedeanWhittakerTheory.idThm isOpen_univ convex_univ hD.differentiableOn oO ⟨μ₁, h1, hJ1⟩ (subset_univ _) (fun μ' h' => ?_) μ (mem_univ μ)
  exact (mul_eq_zero.1 (h0 μ' h'.1)).resolve_right h'.2

theorem parameterFamily_comp_blockParameter {k : RP K → Fin m → ℕ} {F : Par K m → ArchimedeanGL₃ K m → ℂ} (hF : Fa F) :
    (∀ g, Differentiable ℂ fun c => F (bp k c) g) ∧ Continuous (Function.uncurry fun c => F (bp k c)) :=
  ⟨fun g => (hF.hol g).comp (differentiable_bp k),
    hF.cont.comp ((((differentiable_bp k).continuous).comp continuous_fst).prodMk continuous_snd)⟩

theorem flatSection_self_eq (f : ArchimedeanGL₃ K m → ℂ) (μ : Par K m) : Fl f μ μ = f := funext fun g => by simp [Fl, HolomorphicParameterIntegrals.archimedeanIwasawaPower_zero]

end FontaineMazurTheory.J.K
namespace FontaineMazurTheory.J
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily FontaineMazurTheory.J.K
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

theorem normalisedKernelFamiliesExist_holds : NormalisedKernelFamiliesExist := by
  intro K _ _ m e l k c lN ν hlN hν hk par hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := hlN
  have := hν
  obtain ⟨c₀, f₀, hμ₀, hf₀, hB₀, hJf⟩ := UnitaryWhittaker.nzb K (n + 1) lN e l k hlN hk par
  obtain ⟨g₁, hg₁⟩ := Function.ne_iff.1 hJf
  have hg₁' : Jac lN f₀ g₁ ≠ 0 := hg₁
  obtain ⟨a₀, ha₀, hJa⟩ := ai (ν := ν) UnitaryWhittaker.jac0_holds hμ₀ hf₀ hg₁'
  obtain ⟨Fk, F1, hker⟩ := ArchimedeanWhittakerTheory.Ker.kerT K n false ν hν
  obtain ⟨d₁, hd₁⟩ := ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone K (n + 1) lN hlN
  obtain ⟨d₂, hd₂⟩ := ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.jacquetIntegral_injective K n lN hlN
  set μ₀ := bp k c₀ with hμ₀d
  have DKF : ∀ {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {F : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {kk : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ},
      (LL K (n + 1)).Test a → Fa F → (∀ μ, Sect e l μ (F μ)) → Measurable (Function.uncurry kk) →
      (∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖kk g x‖ * ht x ^ r) ν ∧
        ∫ x, ‖kk g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N) →
      (∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
        RightConvolution₃ ν (kk g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g) →
      ∀ μ, Cone (max d₁ d₂) μ → (∀ g h, Jac lN (RightConvolution₃ ν (kk g) (F μ)) (archimedeanEmbedding (Nat.le_succ n) h) =
        Fk h * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) (F μ)) g) ∧ ∀ g, Sect e l μ (RightConvolution₃ ν (kk g) (F μ)) :=
    fun {a F kk} ha hF hS hkm hkd hkW μ hμ => by
      obtain ⟨C, r, h⟩ := hF.b1 μ
      refine ⟨(deep_k (ν := ν) (lN := lN) (f := F μ) hkm hkd ha hkW
        (fun f' s => hd₁ e l μ f' (ArchimedeanHeightBounds.cone_mono hμ (le_max_left _ _)) s)
        (fun f' s => hd₂ e l μ f' (ArchimedeanHeightBounds.cone_mono hμ (le_max_right _ _)) s) (hS μ) h).1, fun g => ?_⟩
      obtain ⟨C', N, hC'⟩ := hkd r
      exact ArchimedeanHeightBounds.rk_sect (hS μ) h (hkm.comp measurable_prodMk_left).aestronglyMeasurable (hC' g).1
  have PROP : ∀ μ, Cone (max d₁ d₂) μ → ∀ (S S' : ArchimedeanGL₃ K (n + 1) → ℂ) (x x' : ℂ), Sect e l μ S → Sect e l μ S' →
      (∀ h, Jac lN S (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * x) → (∀ h, Jac lN S' (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * x') →
      ∀ y, x' * S y = x * S' y := fun μ hμ S S' x x' hS hS' h h' y => by
    have hc1 : Cone d₁ μ := ArchimedeanHeightBounds.cone_mono hμ (le_max_left _ _)
    obtain ⟨_, _, C1, r1, iS⟩ := hd₁ e l μ S hc1 hS
    obtain ⟨_, _, C2, r2, iS'⟩ := hd₁ e l μ S' hc1 hS'
    have := hd₂ e l μ _ (ArchimedeanHeightBounds.cone_mono hμ (le_max_right _ _)) (ArchimedeanHeightBounds.sect_lin hS hS' x' x) fun h₀ => by
      rw [ArchimedeanHeightBounds.jac_lin (iS _).1 (iS' _).1, h, h']; ring
    simpa [sub_eq_zero] using congrFun this y
  obtain ⟨kk₀, hkm₀, hkd₀, hkW₀⟩ := hker a₀ ha₀
  have KD0 : ∀ g, IsRapidDecayKernel ν (kk₀ g) := fun g => ⟨(hkm₀.comp measurable_prodMk_left).aestronglyMeasurable, fun r => by
    obtain ⟨_, _, h⟩ := hkd₀ r; exact (h g).1⟩
  have FF := fa_section_mul_Ph hf₀
  have SF : ∀ μ, Sect e l μ (Fl f₀ μ₀ μ) := fun μ => sect_mul_Ph hf₀ μ
  have FK : ∀ g, Fa fun μ => RightConvolution₃ ν (kk₀ g) (Fl f₀ μ₀ μ) := fun g => isHolomorphicPolyGrowthFamily_Rk FF (KD0 g)
  have SK : ∀ g μ, Sect e l μ (RightConvolution₃ ν (kk₀ g) (Fl f₀ μ₀ μ)) := fun g μ => by
    obtain ⟨C, r, h⟩ := FF.b1 μ
    exact ArchimedeanHeightBounds.rk_sect (SF μ) h (KD0 g).1 ((KD0 g).2 r)
  have hAf := fa_Aa_of_section_of_test (ν := ν) (μ₀ := μ₀) hf₀ ha₀
  have id1 : ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ),
      Jac lN (RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ)) 1 = Jac lN (SmoothedFlatTwist ν a₀ f₀ μ₀ μ) g₁ := fun μ hμ => by
    refine sub_eq_zero.1 (spread (c := max d₁ d₂) ((differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block (FK g₁) (SK g₁) 1).sub
      (differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block hAf (sect_smoothedFlatTwist hf₀ ha₀) g₁)) (fun μ' h' => ?_) μ hμ)
    have := (DKF ha₀ FF SF hkm₀ hkd₀ hkW₀ μ' (ArchimedeanHeightBounds.cone_mono h' (le_max_left _ _))).1 g₁ 1
    rw [ArchimedeanHeightBounds.archimedeanEmbedding_one₂, F1, one_mul] at this
    exact sub_eq_zero.2 this
  have hne : Jac lN (RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ₀)) 1 ≠ 0 := by
    rw [id1 _ hμ₀]
    show Jac lN (RightConvolution₃ ν (fun x => a₀ (rI x)) (Fl f₀ μ₀ μ₀)) g₁ ≠ 0
    rw [flatSection_self_eq]; exact hJa
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ₀) y₀ ≠ 0 := by
    by_contra h
    push Not at h
    refine hne ?_
    rw [show RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ₀) = 0 from funext h]
    simp [Jac]
  obtain ⟨Je, je1, je2, -⟩ := UnitaryWhittaker.jacquetIntegral_block K (n + 1) lN e l k (fun c => SmoothedFlatTwist ν a₀ f₀ μ₀ (bp k c)) inferInstance hk par
    (fun c => ⟨sect_smoothedFlatTwist hf₀ ha₀ _, blk_smoothedFlatTwist hk hf₀ hB₀ ha₀ c⟩) (parameterFamily_comp_blockParameter hAf).1 (parameterFamily_comp_blockParameter hAf).2
  refine ⟨fun μ => RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ) y₀, fun μ => Jac lN (SmoothedFlatTwist ν a₀ f₀ μ₀ μ) g₁, fun c => Je c g₁, c₀,
    ⟨(FK g₁).hol y₀, differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block hAf (sect_smoothedFlatTwist hf₀ ha₀) g₁, je1 g₁,
      fun c' h' => by rw [je2 c' (mem_BCone_of_bp_mem_BCone_zero hk h') h'], hμ₀, hy₀, by
        show Jac lN (RightConvolution₃ ν (fun x => a₀ (rI x)) (Fl f₀ μ₀ μ₀)) g₁ ≠ 0
        rw [flatSection_self_eq]; exact hJa⟩, ⟨f₀, ⟨hf₀, hB₀⟩, hJf⟩, fun a F ha hF hS => ?_⟩
  obtain ⟨kk, hkm, hkd, hkW⟩ := hker a ha
  have KDa : ∀ g, IsRapidDecayKernel ν (kk g) := fun g => ⟨(hkm.comp measurable_prodMk_left).aestronglyMeasurable, fun r => by
    obtain ⟨_, _, h⟩ := hkd r; exact (h g).1⟩
  refine ⟨fun μ g => RightConvolution₃ ν (kk g) (F μ) y₀, ⟨fun g => (isHolomorphicPolyGrowthFamily_Rk hF (KDa g)).hol y₀, fun μ => ?_, fun R => ?_⟩, fun μ hμ g => ?_⟩
  · exact ArchimedeanHeightBounds.w_meas (ν := ν) hkm (c := fun x => F μ (y₀ * x)) ((hF.c1 μ).comp (continuous_const.mul continuous_id))
  · obtain ⟨C, r, h⟩ := hF.bd R
    obtain ⟨C', N, h'⟩ := hkd r
    refine ⟨C * ht y₀ ^ r * C', N, fun μ hμ g => ?_⟩
    have c0 := ArchimedeanHeightBounds.C_nonneg (h μ hμ)
    refine (ArchimedeanHeightBounds.rk_bd (h μ hμ) (h' g).1 y₀).trans ?_
    rw [mul_assoc (C * ht y₀ ^ r)]
    exact mul_le_mul_of_nonneg_left (h' g).2 (mul_nonneg c0 (pow_nonneg (ht_pos _).le _))
  ·
    have hJF := differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block (isHolomorphicPolyGrowthFamily_Rk hF (isRapidDecayKernel_of_test (ν := ν) ha)) (fun μ => sect_t (hS μ) ha) g
    have D : DifferentiableOn ℂ (fun μ => RightConvolution₃ ν (kk g) (F μ) y₀ * Jac lN (SmoothedFlatTwist ν a₀ f₀ μ₀ μ) g₁ -
        RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ) y₀ * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) (F μ)) g) (BlockParameterCone₂ 0) :=
      (((isHolomorphicPolyGrowthFamily_Rk hF (KDa g)).hol y₀).differentiableOn.mul (differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block hAf (sect_smoothedFlatTwist hf₀ ha₀) g₁)).sub
        (((FK g₁).hol y₀).differentiableOn.mul hJF)
    refine sub_eq_zero.1 (spread (c := max d₁ d₂) D (fun μ' h' => ?_) μ hμ)
    have hc := ArchimedeanHeightBounds.cone_mono h' (le_max_left _ _)
    obtain ⟨r1, s1⟩ := DKF ha hF hS hkm hkd hkW μ' hc
    obtain ⟨r0, s0⟩ := DKF ha₀ FF SF hkm₀ hkd₀ hkW₀ μ' hc
    have := PROP μ' hc _ _ _ _ (s1 g) (s0 g₁) (fun h => r1 g h) (fun h => r0 g₁ h) y₀
    have this' : Jac lN (RightConvolution₃ ν (fun x => a₀ (rI x)) (Fl f₀ μ₀ μ')) g₁ * RightConvolution₃ ν (kk g) (F μ') y₀ =
        Jac lN (RightConvolution₃ ν (fun x => a (rI x)) (F μ')) g * RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ') y₀ := this
    show RightConvolution₃ ν (kk g) (F μ') y₀ * Jac lN (RightConvolution₃ ν (fun x => a₀ (rI x)) (Fl f₀ μ₀ μ')) g₁ -
      RightConvolution₃ ν (kk₀ g₁) (Fl f₀ μ₀ μ') y₀ * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) (F μ')) g = 0
    rw [mul_comm, this']; ring

theorem wfG : WfG := by
  intro K _ _ m e l k c lN ν hlN hν hk par Θ J₀ Je c₁ A W0 b hN hA hAs hAb hW hrel hb
  have := hlN
  have := hν
  obtain ⟨d₂, hd₂⟩ := ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone K m lN hlN
  have relb : ∀ b', (LL K m).Test b' → ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), ∀ g,
      RightConvolution₃ ν (fun x => b' (rI x)) (W0 μ) g * J₀ μ = Θ μ * Jac lN (RightConvolution₃ ν (fun x => b' (rI x)) (A μ)) g := fun b' hb' μ hμ g => by
    rw [jac_comm UnitaryWhittaker.jac0_holds hμ (hAs μ) (isRapidDecayKernel_of_test hb')]
    exact rk_rel (fun y => hrel μ hμ y) g
  have NEw : ∀ μ, IsArchimedeanUnipotentEquivariant false (W0 μ) := fun μ v hv g => by
    have X0 : ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), Jac lN (A μ) (v * g) - cb false v * Jac lN (A μ) g = 0 :=
      spread (c := d₂) ((differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block hA hAs (v * g)).sub
        ((differentiableOn_jacquet_integral_BCone (lN := lN) UnitaryWhittaker.jacquetIntegral_block hA hAs g).const_mul _)) fun μ' h' => by
          rw [(hd₂ e l μ' _ (ArchimedeanHeightBounds.cone_mono h' (le_max_left _ _)) (hAs μ')).2.1 v hv g]; ring
    refine sub_eq_zero.1 (kill hN.j0 hN.c1 hN.j1 ((hW.hd _).sub ((hW.hd _).const_mul _)) (fun μ' h' => ?_) μ)
    have e1 := hrel μ' h' (v * g)
    have e2 := hrel μ' h' g
    have e3 := X0 μ' h'
    show (W0 μ' (v * g) - cb false v * W0 μ' g) * J₀ μ' = 0
    rw [sub_mul, e1, mul_assoc, e2]
    linear_combination Θ μ' * e3
  have CEN : ∀ μ z g, W0 μ ((scA (ι := Fin m) z).1 * g) = cZ e l μ z * W0 μ g := fun μ z g => by
    refine sub_eq_zero.1 (kill hN.j0 hN.c1 hN.j1 ((hW.hd _).sub ((differentiable_cZ z e l).mul (hW.hd _))) (fun μ' h' => ?_) μ)
    show (W0 μ' ((scA (ι := Fin m) z).1 * g) - cZ e l μ' z * W0 μ' g) * J₀ μ' = 0
    rw [sub_mul, hrel μ' h', mul_assoc, hrel μ' h', jac_cen z (hAs μ')]; ring
  have WCw : ∀ μ, IsDecayAdmissible (W0 μ) := fun μ => ⟨hW.hm μ, by
    obtain ⟨C, N, hC⟩ := hW.hb ‖μ‖
    exact ⟨C, N, hC μ le_rfl⟩, NEw μ⟩
  have JW : ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), J₀ μ ≠ 0 → W0 μ = Jac lN fun x => Θ μ / J₀ μ * A μ x := fun μ hμ h0 =>
    funext fun g => by
      rw [ArchimedeanHeightBounds.jac_smul]
      have := hrel μ hμ g
      field_simp
      linear_combination this
  have SGm : ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), J₀ μ ≠ 0 → HasSharpGauge₃ μ (RightConvolution₃ ν (fun x => b (rI x)) (W0 μ)) := fun μ hμ h0 N x => by
    have sT := ArchimedeanHeightBounds.sect_smul (hAs μ) (Θ μ / J₀ μ)
    exact norm_Rk_mul_rts_pow_le (WCw μ) (phI_nonneg μ) x (fun b' hb' => by rw [JW μ hμ h0]; exact norm_Rk_jac_le_phI UnitaryWhittaker.jac0_holds hμ sT hb' x) hb N
  refine ⟨⟨differentiable_Rk_family hW.hd hW.hm hW.hb hb, continuous_uncurry_Rk_family hW.hd hW.hm hW.hb hb, fun μ v hv g => ?_, fun μ z g => ?_, fun R => ?_, ?_, ?_⟩,
    ?_, relb b hb⟩
  · simp only [RightConvolution₃, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show b _ * W0 μ _ = cb false v * (b _ * W0 μ _)
    rw [mul_assoc, NEw μ v hv]; ring
  · simp only [RightConvolution₃, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show b _ * W0 μ _ = cZ e l μ z * (b _ * W0 μ _)
    rw [mul_assoc, CEN]; ring
  · obtain ⟨C, N, hC⟩ := hW.hb R
    refine ⟨N, fun N' => ?_⟩
    have h := sg_rts_pow (ν := ν) (I := {μ : Par K m // ‖μ‖ ≤ R}) (Wf := fun i => W0 i.1) (Φ := fun _ g => ht g ^ N)
      (X := univ) (fun i => WCw i.1) (fun _ g => pow_nonneg (ht_pos g).le _) (fun b' hb' => by
        refine ⟨C * ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν, N, fun i x _ g => ?_⟩
        have c0 := ArchimedeanHeightBounds.C_nonneg (hC i.1 i.2)
        have I0 : 0 ≤ ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν :=
          integral_nonneg fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (ht_pos x).le _)
        have h1 := ArchimedeanHeightBounds.rk_bd (hC i.1 i.2) ((isRapidDecayKernel_of_test (ν := ν) hb').2 N) (g * x)
        rw [mul_one]
        refine h1.trans ?_
        have h2 : ht (g * x) ^ N ≤ (ht g * ht x) ^ N := pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _
        calc C * ht (g * x) ^ N * ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν
            ≤ C * (ht g * ht x) ^ N * ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 c0) I0
          _ = _ := by rw [mul_pow]; ring) N'
    obtain ⟨C', B, h'⟩ := h b hb
    refine ⟨C', B, fun μ hμ g x => ?_⟩
    have := h' ⟨μ, hμ⟩ x (mem_univ _) g
    exact this.trans_eq (by ring)
  · refine gen_nz (isOpen_BCone₂ 0) (convex_BCone 0) hN.j0 hN.c1 hN.j1 fun μ hμ hφ => ?_
    have sT := ArchimedeanHeightBounds.sect_smul (hAs μ) (Θ μ / J₀ μ)
    refine ⟨b, fun x => Θ μ / J₀ μ * A μ x, hb, sT, funext fun g => ?_, SGm μ hμ hφ⟩
    show RightConvolution₃ ν (fun x => b (rI x)) (W0 μ) g = _
    rw [JW μ hμ hφ, jac_comm UnitaryWhittaker.jac0_holds hμ sT (isRapidDecayKernel_of_test hb)]
  · refine gen_nz (isOpen_BCone₂ 0) (convex_BCone 0) hN.j0 hN.c1 hN.j1 fun μ hμ hφ => ?_
    show HasSharpGauge₃ (cn 0 μ) (RightConvolution₃ ν (fun x => b (rI x)) (W0 (bp 0 μ)))
    rw [centreParameter_zero_blocks, blockParameter_zero_blocks]
    exact SGm μ hμ hφ
  ·
    intro c' hc' hJe N x₀
    have U0 : IsOpen (bp k ⁻¹' BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) := (isOpen_BCone₂ 0).preimage (differentiable_bp k).continuous
    refine norm_Rk_mul_rts_pow_le (WCw _) (phI_nonneg _) x₀ (fun b' hb' => ?_) hb N
    have Fb : Fa fun μ g => RightConvolution₃ ν (fun y => b' (rI y)) (A μ) (g * x₀) := fa_right_translate (isHolomorphicPolyGrowthFamily_Rk hA (isRapidDecayKernel_of_test hb')) x₀
    obtain ⟨Jb, b1, b2, b3⟩ := UnitaryWhittaker.jacquetIntegral_block K m lN e l k
      (fun c g => RightConvolution₃ ν (fun y => b' (rI y)) (A (bp k c)) (g * x₀)) inferInstance hk par
      (fun c => ⟨sect_rt' (sect_t (hAs _) hb') x₀, blk_right_translate (blk_rk (hAs _).1 (hAb c) hb') x₀⟩) (parameterFamily_comp_blockParameter Fb).1 (parameterFamily_comp_blockParameter Fb).2
    obtain ⟨C, hC⟩ := b3 c' hc'
    have key : ∀ g, RightConvolution₃ ν (fun y => b' (rI y)) (W0 (bp k c')) (g * x₀) * Je c' = Θ (bp k c') * Jb c' g := fun g => by
      have D : DifferentiableOn ℂ (fun c => RightConvolution₃ ν (fun y => b' (rI y)) (W0 (bp k c)) (g * x₀) * Je c - Θ (bp k c) * Jb c g)
          (BlockParameterCone₂ k) :=
        ((((differentiable_Rk_family hW.hd hW.hm hW.hb hb' _).comp (differentiable_bp k)).differentiableOn).mul hN.je).sub
          (((hN.th.comp (differentiable_bp k)).differentiableOn).mul (b1 g))
      have := ArchimedeanWhittakerTheory.idThm (isOpen_BCone₂ k) (convex_BCone k) D U0 ⟨c₁, hN.c1⟩ (fun c'' h'' => mem_BCone_of_bp_mem_BCone_zero hk h'') (fun c'' h'' => ?_) c' hc'
      · exact sub_eq_zero.1 this
      · have hc'' : c'' ∈ BlockParameterCone₂ k := mem_BCone_of_bp_mem_BCone_zero hk h''
        show _ * Je c'' - _ * Jb c'' g = 0
        rw [hN.ej c'' h'', b2 c'' hc'' h'', jac_rt']
        exact sub_eq_zero.2 (relb b' hb' _ h'' (g * x₀))
    refine ⟨‖Θ (bp k c') / Je c'‖ * C, fun g => ?_⟩
    have e1 : RightConvolution₃ ν (fun y => b' (rI y)) (W0 (bp k c')) (g * x₀) = Θ (bp k c') / Je c' * Jb c' g := by
      field_simp
      exact key g
    rw [e1, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)

end FontaineMazurTheory.J
