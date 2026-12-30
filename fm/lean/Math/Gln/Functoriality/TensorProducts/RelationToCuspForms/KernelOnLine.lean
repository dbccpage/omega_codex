import Gln.Functoriality.TensorProducts.RelationToCuspForms.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Main
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.Ld
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc glL)
theorem nb {τ₀ τ : ℂ} (h : τ ∈ Metric.ball τ₀ 1) : ‖τ‖ ≤ ‖τ₀‖ + 1 := by
  have := mem_ball_iff_norm.1 h
  linarith [norm_le_norm_add_norm_sub' τ τ₀]
theorem conv_fam {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] {mH : MeasurableSpace H} [BorelSpace H] (ν : Measure H) [IsFiniteMeasureOnCompacts ν] {κ : H → ℂ}
    (hκ : Cc κ) {F : ℂ → H → ℂ} (hc : Continuous (Function.uncurry F)) (hd : ∀ g, Differentiable ℂ (F · g)) :
    Continuous (Function.uncurry fun τ g => ∫ x, κ x * F τ (g * x) ∂ν) ∧ ∀ g, Differentiable ℂ fun τ => ∫ x, κ x * F τ (g * x) ∂ν := by
  refine ⟨?_, fun g => ?_⟩
  · have c : Continuous (Function.uncurry fun (p : ℂ × H) (x : H) => κ x * F p.1 (p.2 * x)) :=
      (hκ.1.comp continuous_snd).mul (hc.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).mul continuous_snd)))
    exact continuousOn_univ.1 (continuousOn_integral_of_compact_support (k := tsupport κ) hκ.2 c.continuousOn
      fun p x _ hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  · have c : Continuous fun p : ℂ × H => F p.1 (g * p.2) := hc.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
    have := ArchimedeanWhittakerTheory.holInt (ν := ν) isOpen_univ (fun τ x => κ x * F τ (g * x)) (.of_forall fun x => ((hd _).const_mul _).differentiableOn)
      (fun τ _ => (hκ.1.mul (c.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable) fun τ₀ _ => by
        obtain ⟨C, hC⟩ := ((isCompact_closedBall τ₀ 1).prod hκ.2).exists_bound_of_continuousOn c.continuousOn
        refine ⟨_, Metric.closedBall_mem_nhds τ₀ one_pos, fun x => ‖κ x‖ * C,
          (hκ.1.integrable_of_hasCompactSupport hκ.2).norm.mul_const _, .of_forall fun x τ hτ => ?_⟩
        rw [norm_mul]
        by_cases hx : x ∈ tsupport κ
        · exact mul_le_mul_of_nonneg_left (hC (τ, x) ⟨hτ, hx⟩) (norm_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hx]
    exact fun τ => this.differentiableAt (isOpen_univ.mem_nhds (mem_univ τ))
section loc
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.G4 SymplecticTransfer ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem muH : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
theorem rc_fam {κ : Fn 𝕜 n} (hκ : Cc κ) {F : ℂ → Fn 𝕜 n} (hc : Continuous (Function.uncurry F)) (hd : ∀ g, Differentiable ℂ (F · g)) :
    Continuous (Function.uncurry fun τ => RightConvolution₅ κ (F τ)) ∧ ∀ g, Differentiable ℂ fun τ => RightConvolution₅ κ (F τ) g := by
  have := muH (𝕜 := 𝕜) (n := n)
  exact conv_fam (μG 𝕜 n) hκ hc hd
theorem jac_rc {C : CF 𝕜} {i : Fin n → C.I} {μ : Fin n → ℂ} {f κ : Fn 𝕜 n} (hκ : Cc κ) (b : Bool)
    (hf : IsLowerBorelSection (fun a => C.ch (i a.rev) (μ a.rev)) f) (ha : StrictAnti fun a => (μ a).re) : LowerBorelJacquetIntegral b (RightConvolution₅ κ f) = RightConvolution₅ κ (LowerBorelJacquetIntegral b f) := by
  have := muH (𝕜 := 𝕜) (n := n)
  funext g
  have hχ : ∀ (a : Fin n) x, x ≠ 0 → ‖C.ch (i a.rev) (μ a.rev) x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * (μ a.rev).re) := fun a x hx => norm_characterFamily_eq_rpow C _ _ hx
  obtain ⟨Cf, hCf⟩ := K_bd hf.1
  have hν : StrictAnti ((fun a : Fin n => (μ a.rev).re) ∘ Fin.rev) := fun a c h => by simpa using ha h
  have hi : Integrable fun Y : AboveDiagonalIndex₃ n → 𝕜 => ph ((fun a : Fin n => (μ a.rev).re) ∘ Fin.rev) (Jn n 𝕜 * uG Y) := by
    have := ArchimedeanWhittakerTheory.GodementSections.gk0 𝕜 n _ hν
    simpa only [G1.unipotentChart_eq_unitriangular] using this
  obtain ⟨B, hBt, hB⟩ := lintegral_unipotent_le_sphericalSection (low_norm_of_lsec hf hχ) hCf ENNReal.ofReal_ne_top hi
  have pc : Continuous fun x : G 𝕜 n => ph (fun a : Fin n => (μ a.rev).re) (g * x) :=
    (LocalHarmonicAnalysis.Lr.F.continuous_ph_fun LocalHarmonicAnalysis.Lr.ext _).comp (continuous_const.mul continuous_id)
  have fi : ∫⁻ x, ENNReal.ofReal ‖κ x‖ * ENNReal.ofReal (ph (fun a : Fin n => (μ a.rev).re) (g * x)) ∂μG 𝕜 n ≠ ⊤ := by
    have I : Integrable (fun x => ‖κ x‖ * ph (fun a : Fin n => (μ a.rev).re) (g * x)) (μG 𝕜 n) :=
      (hκ.1.norm.mul pc).integrable_of_hasCompactSupport hκ.2.norm.mul_right
    simp only [← ENNReal.ofReal_mul (norm_nonneg _)]
    exact I.lintegral_lt_top.ne
  have R := fubini_jacquet_integral (m := μG 𝕜 n) hκ.1.measurable (q := fun x => g * x) (continuous_const.mul continuous_id).measurable hf.1 hB hBt fi
    (psi_cont (!b)).measurable fun Y => MatrixFourierIwasawa.norm_ps _ _
  simp only [RightConvolution₅, jacquetIntegral_eq_integral]
  rw [R]
  exact integral_congr_ae (.of_forall fun Y => by simp only [mul_assoc, mul_comm (ps _ _)])
theorem up_eq (κ f : Fn 𝕜 n) (y : G 𝕜 n) : upS κ f y = RightConvolution₅ κ f (Jn n 𝕜 * y) := by simp only [upS, RightConvolution₅, mul_assoc]
theorem up_eqv {χ : Fin n → 𝕜 → ℂ} {f : Fn 𝕜 n} (κ : Fn 𝕜 n) (hf : IsLowerBorelSection (fun a => χ a.rev) f) : Eqv χ (upS κ f) := fun b g hb => by
  simp only [upS, RightConvolution₅, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_assoc b, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.imageSectionToRestrict_of hf b _ hb]
  ring
theorem up_fam {κ : Fn 𝕜 n} (hκ : Cc κ) {F : ℂ → Fn 𝕜 n} (hc : Continuous (Function.uncurry F)) (hd : ∀ g, Differentiable ℂ (F · g)) :
    Continuous (Function.uncurry fun τ => upS κ (F τ)) ∧ ∀ g, Differentiable ℂ fun τ => upS κ (F τ) g :=
  rc_fam hκ (F := fun τ y => F τ (Jn n 𝕜 * y)) (hc.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))) fun g => hd _
theorem ev_gap {d : Fin n → ℝ} (hd : StrictAnti d) (μ : Fin n → ℂ) (c : ℝ) : ∀ᶠ t : ℝ in atTop, ∀ i j, i < j → ∀ τ : ℂ, τ.re = t →
    c ≤ (μ i + τ * d i).re - (μ j + τ * d j).re := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h : i < j
  · have D : 0 < d i - d j := sub_pos.2 (hd h)
    filter_upwards [(tendsto_atTop_add_const_left _ ((μ i).re - (μ j).re) (tendsto_id.atTop_mul_const D)).eventually_ge_atTop c]
      with t ht _ τ e
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, e]
    simp only [id] at ht
    linarith
  · exact .of_forall fun t h' => absurd h' h
end loc
section glob
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals
open LocalHarmonicAnalysis.Lr (dI dk MaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem section_norm_le_uniform (R : ℝ) : ∃ N : ℕ, ∀ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) (f : ArchimedeanGL₃ K m → ℂ) (B : ℝ), ‖μ‖ ≤ R →
    Sect e l μ f → (∀ k, ‖f (kI k)‖ ≤ B) → ∀ (T : ℝ) (g : ArchimedeanGL₃ K m), 1 ≤ T → Ok T g → ‖f g‖ ≤ B * T ^ N := by
  set N := ⌈2 * R + 2 * ∑ a, ‖rhoB m a‖⌉₊ with hN
  refine ⟨TotalPlaceExponent K m (2 * N), fun e l μ f B hR hf hB T g T1 h => ?_⟩
  have hN' : 2 * ‖μ‖ + 2 * ∑ a, ‖rhoB m a‖ ≤ N := le_trans (by linarith) (Nat.le_ceil _)
  have s0 : 0 ≤ ∑ a, ‖rhoB m a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  choose b₁ k₁ hk₁ hb₁ e₁ using fun w => iwasawa_decomposition₂ (g.1 w)
  choose b₂ k₂ hk₂ hb₂ e₂ using fun w => iwasawa_decomposition₂ (g.2 w)
  let b : ArchimedeanGL₃ K m := (b₁, b₂)
  let k : ArchimedeanMaximalCompact K m := (fun w => ⟨k₁ w, hk₁ w⟩, fun w => ⟨k₂ w, hk₂ w⟩)
  have eg : g = b * kI k := Prod.ext (funext e₁) (funext e₂)
  have hb : InArchimedeanBorel b := ⟨hb₁, hb₂⟩
  have d₁ : ∀ w a, ‖(b₁ w).val a a‖ = dI (g.1 w) a := fun w a => by rw [e₁ w]; exact (iwasawaDiagonal_triangular_mul_compact (hb₁ w) (hk₁ w) a).symm
  have d₂ : ∀ w a, ‖(b₂ w).val a a‖ = dI (g.2 w) a := fun w a => by rw [e₂ w]; exact (iwasawaDiagonal_triangular_mul_compact (hb₂ w) (hk₂ w) a).symm
  have fe : f g = cBI e l μ b * f (kI k) := by
    conv_lhs => rw [eg]
    exact hf.2 _ _ hb
  have P (w) : ‖cB (fun i => chR (e w i) (μ.1 w i)) (b₁ w)‖ ≤ (T ^ N * T ^ N) ^ m := by
    refine norm_cB_le_pow T1 (hb₁ w) (fun a => by rw [d₁]; exact (h.1 w a).1) (fun a => by rw [d₁]; exact (h.1 w a).2)
      (fun a => ?_) (fun a => (rho_le ℝ (by simp) a).trans (by linarith [norm_nonneg μ]))
    rw [LocalHarmonicAnalysis.Lr.Z.norm_chR _ _ (tri_ne (hb₁ w) a)]
    refine rpow_le_pow_of_abs_le (norm_pos_iff.2 (tri_ne (hb₁ w) a)) (by rw [d₁]; exact (h.1 w a).1) (by rw [d₁]; exact (h.1 w a).2) T1 ?_
    have := (Complex.abs_re_le_norm _).trans (nrm_c1 μ w a)
    linarith [norm_nonneg μ]
  have Q (w) : ‖cB (fun i => chC (l w i) (μ.2 w i)) (b₂ w)‖ ≤ (T ^ N * T ^ N) ^ m := by
    refine norm_cB_le_pow T1 (hb₂ w) (fun a => by rw [d₂]; exact (h.2 w a).1) (fun a => by rw [d₂]; exact (h.2 w a).2)
      (fun a => ?_) (fun a => (rho_le ℂ (by simp [Complex.finrank_real_complex]) a).trans (by linarith [norm_nonneg μ]))
    rw [LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ (tri_ne (hb₂ w) a)]
    refine rpow_le_pow_of_abs_le (norm_pos_iff.2 (tri_ne (hb₂ w) a)) (by rw [d₂]; exact (h.2 w a).1) (by rw [d₂]; exact (h.2 w a).2) T1 ?_
    have := (Complex.abs_re_le_norm _).trans (nrm_c2 μ w a)
    rw [abs_mul, abs_two]
    linarith
  have c : ‖cBI e l μ b‖ ≤ T ^ TotalPlaceExponent K m (2 * N) := by
    rw [cBI, norm_mul]
    refine (mul_le_mul (prod_bd Finset.univ _ fun w _ => P w) (prod_bd Finset.univ _ fun w _ => Q w) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [TotalPlaceExponent, Finset.card_univ, Finset.card_univ]
    ring
  rw [fe, norm_mul, mul_comm]
  exact mul_le_mul (hB k) c (norm_nonneg _) B0
theorem fam_bd {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {L : ℂ → Par K m} (hL : Continuous L) {F : ℂ → ArchimedeanGL₃ K m → ℂ}
    (hc : Continuous (Function.uncurry F)) (hs : ∀ τ, Sect e l (L τ) (F τ)) (R : ℝ) :
    ∃ (C : ℝ) (r : ℕ), ∀ τ, ‖τ‖ ≤ R → ∀ g, ‖F τ g‖ ≤ C * ht g ^ r := by
  obtain ⟨R', hR'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨N, hN⟩ := section_norm_le_uniform (K := K) (m := m) R'
  have c : Continuous fun p : ℂ × ArchimedeanMaximalCompact K m => F p.1 (kI p.2) := hc.comp (continuous_fst.prodMk (ArchimedeanHeightBounds.continuous_maximalCompactInclusion₂.comp continuous_snd))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_univ (X := ArchimedeanMaximalCompact K m))).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨C, C1, hC⟩ := exists_ok_mul_ht (K := K) (m := m)
  refine ⟨B * C ^ N, N, fun τ hτ g => ?_⟩
  have hτ' : τ ∈ Metric.closedBall (0 : ℂ) R := by simpa using hτ
  have := hN e l _ _ B (hR' τ hτ') (hs τ) (fun k => hB (τ, k) ⟨hτ', mem_univ _⟩) _ g (one_le_mul_of_one_le_of_one_le C1 (one_le_ht g)) (hC g)
  rwa [mul_pow, ← mul_assoc] at this
open ArchimedeanWhittakerTheory.ArchimedeanHeightBounds in
theorem w_hol' {ν : Measure (ArchimedeanGL₃ K m)} [SFinite ν] {k : ArchimedeanGL₃ K m → ArchimedeanGL₃ K m → ℂ} {F : ℂ → ArchimedeanGL₃ K m → ℂ} {F₀ : ArchimedeanMaximalCompact K m → ℂ} {B0 Kb : ℝ}
    (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (hd : ∀ g, Differentiable ℂ fun μ => F μ g) (hc : ∀ μ, Continuous (F μ))
    (hb : ∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ C * ht g ^ r) (hF₀c : Continuous F₀)
    (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := m) k) ≤ Kb) (g : ArchimedeanGL₃ K m) :
    Differentiable ℂ fun μ => ∫ x, k g x * cF F₀ (F μ) x ∂ν := by
  have ch : ∀ x, Differentiable ℂ fun μ => cF F₀ (F μ) x := fun x => by
    have := holInt (ν := μK K m) isOpen_univ (fun μ k => F₀ k * F μ (kI k * x))
      (.of_forall fun k => ((hd _).const_mul _).differentiableOn)
      (fun μ _ => (hF₀c.mul ((hc μ).comp (continuous_maximalCompactInclusion₂.mul continuous_const))).aestronglyMeasurable)
      fun μ₀ _ => by
        obtain ⟨C, r, h⟩ := hb (‖μ₀‖ + 1)
        exact ⟨_, Metric.ball_mem_nhds μ₀ one_pos, fun _ => B0 * C * (Kb * ht x) ^ r, integrable_const _,
          .of_forall fun k μ hμ => cF_pointwise hF₀ hKb (h μ (nb hμ)) le_rfl k⟩
    exact fun μ => (this.differentiableAt (isOpen_univ.mem_nhds (mem_univ μ)))
  have hkg : Measurable (k g) := hkm.comp measurable_prodMk_left
  have := holInt (ν := ν) isOpen_univ (fun μ x => k g x * cF F₀ (F μ) x)
    (.of_forall fun x => ((ch x).const_mul _).differentiableOn)
    (fun μ _ => by
      obtain ⟨C, r, h⟩ := hb ‖μ‖
      exact hkg.aestronglyMeasurable.mul (continuous_extendedFunction hF₀c hF₀ hKb (hc μ) (h μ le_rfl)).aestronglyMeasurable)
    fun μ₀ _ => by
      obtain ⟨C, r, h⟩ := hb (‖μ₀‖ + 1)
      obtain ⟨C', N, h'⟩ := hkd r
      refine ⟨_, Metric.ball_mem_nhds μ₀ one_pos, fun x => (B0 * Kb ^ r * (μK K m).real univ * C) * (‖k g x‖ * ht x ^ r),
        ((h' g).1.const_mul _), .of_forall fun x μ hμ => ?_⟩
      rw [norm_mul]
      have := cF_bound hF₀ hKb (h μ (nb hμ)) x
      calc ‖k g x‖ * ‖cF F₀ (F μ) x‖ ≤ ‖k g x‖ * (B0 * Kb ^ r * (μK K m).real univ * C * ht x ^ r) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
  exact fun μ => (this.differentiableAt (isOpen_univ.mem_nhds (mem_univ μ)))
theorem continuous_differentiable_pur_family {F : RP K → ℂ → Fn ℝ m} {F' : CP K → ℂ → Fn ℂ m}
    (h : ∀ v, Continuous (Function.uncurry (F v)) ∧ ∀ g, Differentiable ℂ fun τ => F v τ g)
    (h' : ∀ v, Continuous (Function.uncurry (F' v)) ∧ ∀ g, Differentiable ℂ fun τ => F' v τ g) :
    Continuous (Function.uncurry fun τ => archimedeanPureTensor (fun v => F v τ) fun v => F' v τ) ∧
      ∀ g, Differentiable ℂ fun τ => archimedeanPureTensor (fun v => F v τ) (fun v => F' v τ) g :=
  ⟨(continuous_finsetProd _ fun v _ => (h v).1.comp (continuous_fst.prodMk ((continuous_apply v).comp (continuous_fst.comp continuous_snd)))).mul
    (continuous_finsetProd _ fun v _ => (h' v).1.comp (continuous_fst.prodMk ((continuous_apply v).comp (continuous_snd.comp continuous_snd)))),
    fun g => (diff_prod _ _ fun v _ => (h v).2 _).mul (diff_prod _ _ fun v _ => (h' v).2 _)⟩
end glob
end FontaineMazurTheory.Z.Ld
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections Ld
set_option synthInstance.maxHeartbeats 200000 in
theorem kernelIdentityOnLine_holds : KernelIdentityOnLine := by
  intro K _ _ n CR eR CC eC e l μ dR dC fR VR fC VC κR κC ν a kr Fk F₀ hR hC hν HR HC ta hkm hkd hkW cF g g'
  obtain ⟨lN, hlN⟩ : ∃ l : Measure (ArchUnipotent K (n + 1)), l.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨B0, hB0⟩ := ArchimedeanHeightBounds.F0_bd cF
  obtain ⟨Kb, hKb⟩ := ArchimedeanHeightBounds.exists_ht_kI_bound (K := K) (m := n + 1)
  obtain ⟨L, hL⟩ : ∃ L : ℂ → Par K (n + 1), L = fun τ => (fun v i => μ.1 v i + τ * dR v i, fun v i => μ.2 v i + τ * dC v i) := ⟨_, rfl⟩
  have cL : Continuous L := by rw [hL]; fun_prop
  obtain ⟨S, hS⟩ : ∃ S : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ, S = fun τ => archimedeanPureTensor (fun v => upS (κR v) (fR v τ)) fun v => upS (κC v) (fC v τ) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℂ → ArchimedeanGL₃ K (n + 1) → ℂ, U = fun τ => archimedeanPureTensor (fun v => RightConvolution₅ (κR v) (VR v τ)) fun v => RightConvolution₅ (κC v) (VC v τ) := ⟨_, rfl⟩
  have uR := fun v => up_fam (HR v).2.2 (HR v).2.1.fc (HR v).2.1.fh
  have uC := fun v => up_fam (HC v).2.2 (HC v).2.1.fc (HC v).2.1.fh
  have fS : Continuous (Function.uncurry S) ∧ ∀ g, Differentiable ℂ fun τ => S τ g := hS ▸ continuous_differentiable_pur_family uR uC
  have fU : Continuous (Function.uncurry U) ∧ ∀ g, Differentiable ℂ fun τ => U τ g :=
    hU ▸ continuous_differentiable_pur_family (fun v => rc_fam (HR v).2.2 (HR v).2.1.fam.cont (HR v).2.1.vh) fun v => rc_fam (HC v).2.2 (HC v).2.1.fam.cont (HC v).2.1.vh
  have sS : ∀ τ, Sect e l (L τ) (S τ) := fun τ => by
    rw [hS, hL]
    refine ArchimedeanWhittakerTheory.Coef.sect_fP (fun v => ⟨(uR v).1.comp (continuous_const.prodMk continuous_id), up_eqv _ ?_⟩)
      fun v => ⟨(uC v).1.comp (continuous_const.prodMk continuous_id), up_eqv _ ?_⟩
    · have := (HR v).2.1.sec τ
      simp only [← hR]
      exact this
    · have := (HC v).2.1.sec τ
      simp only [← hC]
      exact this
  have cS : ∀ τ, Continuous (S τ) := fun τ => (sS τ).1
  have bS := fam_bd cL fS.1 sS
  have dA := w_hol' (ν := ν) hkm hkd fS.2 cS bS cF hB0 hKb
  have dB := (conv_fam ν (κ := fun x => a (rI x)) ⟨ta.cont, ta.2⟩ fU.1 fU.2).2
  obtain ⟨c₁, hc₁⟩ := ArchimedeanWhittakerTheory.Jac.jacquetIntegral_converges_in_cone K (n + 1) lN hlN
  obtain ⟨c₂, hc₂⟩ := ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.jacquetIntegral_injective K n lN hlN
  obtain ⟨c, hc⟩ := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.jac_prod lN
  choose tR htR using fun v => (HR v).2.1.jac
  choose tC htC using fun v => (HC v).2.1.jac
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((eventually_all.2 fun v => (ev_gap (HR v).1 (μ.1 v) (max (max c₁ c₂) 1)).and
    (eventually_gt_atTop (tR v))).and (eventually_all.2 fun v => (ev_gap (HC v).1 (μ.2 v) (max (max c₁ c₂) 1)).and
    (eventually_gt_atTop (tC v)))))
  have far : ∀ τ : ℂ, T < τ.re → ∃ t : ℂ, ∀ g, ∫ x, kr g x * ArchimedeanHeightBounds.cF F₀ (S τ) x ∂ν = t * RightConvolution₃ ν (fun x => a (rI x)) (U τ) g := fun τ hτ => by
    obtain ⟨h1, h2⟩ := hT τ.re hτ.le
    have co : Cone (max (max c₁ c₂) 1) (L τ) := fun i j hij => by
      rw [hL]
      exact ⟨fun v => (h1 v).1 i j hij τ rfl, fun v => (h2 v).1 i j hij τ rfl⟩
    have p1 : (0 : ℝ) < max (max c₁ c₂) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have J1 := fun f' s => hc₁ e l (L τ) f' (ArchimedeanHeightBounds.cone_mono co ((le_max_left _ _).trans (le_max_left _ _))) s
    obtain ⟨C, r, hb⟩ := bS ‖τ‖
    obtain ⟨t, ht⟩ := UnitaryWhittaker.BlockParameterCone.deep_t (lN := lN) hkm hkd ta hkW cF hB0 hKb J1
      (fun f' s => hc₂ e l (L τ) f' (ArchimedeanHeightBounds.cone_mono co ((le_max_right _ _).trans (le_max_left _ _))) s) (sS τ) (hb τ le_rfl)
    obtain ⟨-, -, CJ, rJ, hJ⟩ := J1 _ (sS τ)
    have e1 : S τ = fun g => ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ProductOverInfinitePlaces (fun v => RightConvolution₅ (κR v) (fR v τ)) (fun v => RightConvolution₅ (κC v) (fC v τ)) (ArchimedeanAntidiagonal K (n + 1) * g) := funext fun g => by
      simp only [hS, archimedeanPureTensor, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ProductOverInfinitePlaces, up_eq, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, JacquetIntegralInjectivity.JI_fst_eq_Jn_real, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex]
    have e2 : Jac lN (S τ) = fun g => c * U τ g := funext fun g => by
      rw [e1, hc, hU]
      have a1 : ∀ v, LowerBorelJacquetIntegral false (RightConvolution₅ (κR v) (fR v τ)) = RightConvolution₅ (κR v) (VR v τ) := fun v => by
        rw [htR v τ (h1 v).2]
        exact jac_rc (i := fun a => eR (e v a)) (μ := fun a => μ.1 v a + τ * dR v a) (HR v).2.2 false ((HR v).2.1.sec τ)
          fun i j hij => by have := (h1 v).1 i j hij τ rfl; simp only; linarith
      have a2 : ∀ v, LowerBorelJacquetIntegral false (RightConvolution₅ (κC v) (fC v τ)) = RightConvolution₅ (κC v) (VC v τ) := fun v => by
        rw [htC v τ (h2 v).2]
        exact jac_rc (i := fun a => eC (l v a)) (μ := fun a => μ.2 v a + τ * dC v a) (HC v).2.2 false ((HC v).2.1.sec τ)
          fun i j hij => by have := (h2 v).1 i j hij τ rfl; simp only; linarith
      simp only [a1, a2]
      rfl
    refine ⟨t * c, fun g => ?_⟩
    rw [ht, ArchimedeanHeightBounds.jac_rk (cS τ) hJ (ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ta 0).1 (ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ta rJ).2, e2, UnitaryWhittaker.SectionKernelFamily.rk_smul, mul_assoc]
  have z := ArchimedeanWhittakerTheory.idThm (E := ℂ) isOpen_univ convex_univ (((dA g).mul (dB g')).sub ((dA g').mul (dB g))).differentiableOn
    (V := {τ : ℂ | T < τ.re}) (isOpen_lt continuous_const Complex.continuous_re) ⟨(T + 1 : ℝ), by simp⟩ (subset_univ _)
    (fun τ hτ => by
      obtain ⟨t, ht⟩ := far τ hτ
      show (∫ x, kr g x * ArchimedeanHeightBounds.cF F₀ (S τ) x ∂ν) * RightConvolution₃ ν (fun x => a (rI x)) (U τ) g' -
        (∫ x, kr g' x * ArchimedeanHeightBounds.cF F₀ (S τ) x ∂ν) * RightConvolution₃ ν (fun x => a (rI x)) (U τ) g = 0
      rw [ht, ht]; ring) 0 (mem_univ _)
  rw [hS, hU] at z
  exact sub_eq_zero.1 z
end FontaineMazurTheory.Z
