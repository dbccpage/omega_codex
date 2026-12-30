import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Inversion
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.A
section
variable {𝕜 : Type} [RCLike 𝕜]
theorem abs_norm (z : 𝕜) : |Algebra.norm ℝ z| = ‖z‖ ^ Module.finrank ℝ 𝕜 := by
  have h1 : ∀ u : 𝕜, ‖u‖ = 1 → |Algebra.norm ℝ u| = 1 := fun u hu => by
    rw [Algebra.norm_apply, ← LinearMap.normDet_eq_abs_det]
    exact LinearIsometry.normDet_eq_one ⟨LinearMap.mul ℝ 𝕜 u, fun x => by simp [hu]⟩
  by_cases h : z = 0
  · subst h; simp [Module.finrank_pos.ne']
  have hn : (‖z‖ : 𝕜) ≠ 0 := by simpa using h
  have e : z = algebraMap ℝ 𝕜 ‖z‖ * (z / (‖z‖ : 𝕜)) := by
    rw [RCLike.algebraMap_eq_ofReal]; field_simp
  conv_lhs => rw [e]
  rw [map_mul, abs_mul, h1 (z / _) (by simp [h]), Algebra.norm_algebraMap]; simp
variable {V : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
theorem pre_lin (A : V →ₗ[𝕜] V) (h : A.det ≠ 0) (s : Set V) :
    μ (A ⁻¹' s) = ((‖A.det‖₊ ^ Module.finrank ℝ 𝕜)⁻¹ : ℝ≥0) * μ s := by
  have : FiniteDimensional ℝ V := Module.Finite.trans 𝕜 V
  have e : |(A.restrictScalars ℝ).det| = ‖A.det‖ ^ Module.finrank ℝ 𝕜 := by
    rw [LinearMap.det_restrictScalars, abs_norm]
  have := addHaar_preimage_linearMap μ (f := A.restrictScalars ℝ) (by
    rw [← abs_ne_zero, e]; simp [h]) s
  rw [abs_inv, e] at this
  refine this.trans ?_
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]; simp
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
def hme (e : X → V) (w : X → ℝ≥0) : Measure X := (μ.comap e).withDensity fun x => w x
theorem map_hme_eq_self {e : X → V} (he : IsOpenEmbedding e) {w : X → ℝ≥0} (hw : Continuous w) {T : X → X}
    (hT : Measurable T) (hs : Function.Surjective T) (A : V →ₗ[𝕜] V) (h : A.det ≠ 0) (h1 : ∀ x, e (T x) = A (e x))
    (h2 : ∀ x, w (T x) * ‖A.det‖₊ ^ Module.finrank ℝ 𝕜 = w x) : (hme μ e w).map T = hme μ e w := by
  have me := he.measurableEmbedding
  set D := ‖A.det‖₊ ^ Module.finrank ℝ 𝕜
  have D0 : D ≠ 0 := by simp [D, h]
  have inj : Function.Injective A := (LinearMap.equivOfDetNeZero A h).injective
  have e1 : (μ.comap e).map T = D⁻¹ • μ.comap e := by
    ext s hs'
    rw [map_apply hT hs', Measure.smul_apply, me.comap_apply, me.comap_apply, ENNReal.smul_def, smul_eq_mul,
      ← pre_lin μ A h]
    congr 1
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, h1 x⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, hy, inj (by rw [← h1, e])⟩
  have mw : Measurable fun x => (w x : ℝ≥0∞) := hw.measurable.coe_nnreal_ennreal
  ext s hs'
  rw [map_apply hT hs', hme, withDensity_apply _ (hT hs'), withDensity_apply _ hs']
  have := setLIntegral_map (μ := μ.comap e) hs' mw hT
  rw [e1, restrict_smul, lintegral_smul_measure] at this
  have e2 : ∫⁻ x in T ⁻¹' s, w x ∂μ.comap e = (∫⁻ x in T ⁻¹' s, w (T x) ∂μ.comap e) * D := by
    rw [← lintegral_mul_const _ (f := fun x => (w (T x) : ℝ≥0∞)) (mw.comp hT)]
    exact lintegral_congr fun x => by rw [← h2 x]; simp
  rw [e2, ← this, ENNReal.smul_def, smul_eq_mul, mul_right_comm, ← ENNReal.coe_mul, inv_mul_cancel₀ D0]; simp
theorem m_ne {X : Type} [Group X] (m : X →* ℝ≥0) (x) : m x ≠ 0 := ((Group.isUnit x).map m).ne_zero
theorem hme_isMulLeftInvariant [Group X] [IsTopologicalGroup X] {e : X → V} (he : IsOpenEmbedding e) (m : X →* ℝ≥0)
    (hm : Continuous m) (A : X → V →ₗ[𝕜] V) (h1 : ∀ g x, e (g * x) = A g (e x))
    (h2 : ∀ g, ‖(A g).det‖₊ ^ Module.finrank ℝ 𝕜 = m g) : (hme μ e fun x => (m x)⁻¹).IsMulLeftInvariant :=
  ⟨fun g => map_hme_eq_self μ he (hm.inv₀ (m_ne m)) (measurable_const_mul g) (mul_left_surjective g) (A g)
    (fun h => m_ne m g (by rw [← h2, h]; simp [Module.finrank_pos.ne'])) (h1 g) fun x => by
      have := m_ne m g
      simp only [h2, Pi.inv_apply, map_mul]; field_simp⟩
theorem hme_isMulRightInvariant [Group X] [IsTopologicalGroup X] {e : X → V} (he : IsOpenEmbedding e) (m : X →* ℝ≥0)
    (hm : Continuous m) (A : X → V →ₗ[𝕜] V) (h1 : ∀ g x, e (x * g) = A g (e x))
    (h2 : ∀ g, ‖(A g).det‖₊ ^ Module.finrank ℝ 𝕜 = m g) : (hme μ e fun x => (m x)⁻¹).IsMulRightInvariant :=
  ⟨fun g => map_hme_eq_self μ he (hm.inv₀ (m_ne m)) (measurable_mul_const g) (mul_right_surjective g) (A g)
    (fun h => m_ne m g (by rw [← h2, h]; simp [Module.finrank_pos.ne'])) (h1 g) fun x => by
      have := m_ne m g
      simp only [h2, Pi.inv_apply, map_mul]; field_simp⟩
theorem null_det_aux {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    {t : ℝ | (A + (t : 𝕜) • (1 : Matrix ι ι 𝕜)).det = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot (-A).charpoly_monic.ne_zero).preimage
    (RCLike.ofReal_injective (K := 𝕜)).injOn).subset fun t ht => ?_
  simp only [mem_preimage, mem_ofPred_eq, Polynomial.IsRoot, Matrix.eval_charpoly] at ht ⊢
  rw [← ht]; congr 1; ext a b; simp [Matrix.diagonal, Matrix.one_apply, add_comm, RCLike.real_smul_eq_coe_mul]
theorem det_tri {ι α : Type} [Fintype ι] [DecidableEq ι] [LinearOrder α] (f : ι → α) (hf : Function.Injective f)
    (M : Matrix ι ι 𝕜) (h : ∀ p q, f q < f p → M p q = 0) : M.det = ∏ p, M p p := by
  let := LinearOrder.lift' f hf
  exact Matrix.det_of_isUpperTriangular fun p q e => h p q e
theorem hme_isHaarMeasure [Group X] [IsTopologicalGroup X] [LocallyCompactSpace X] {e : X → V} (he : IsOpenEmbedding e) {w : X → ℝ≥0}
    (hw : Continuous w) (h0 : ∀ x, w x ≠ 0) (h : (hme μ e w).IsMulLeftInvariant) : (hme μ e w).IsHaarMeasure := by
  have := IsFiniteMeasureOnCompacts.comap' μ he.continuous he.measurableEmbedding
  have := IsOpenPosMeasure.comap μ he
  have : IsLocallyFiniteMeasure (hme μ e w) := IsLocallyFiniteMeasure.withDensity_coe hw
  have : IsOpenPosMeasure (hme μ e w) := (withDensity_absolutelyContinuous'
    hw.measurable.coe_nnreal_ennreal.aemeasurable (ae_of_all _ fun x => by simpa using h0 x)).isOpenPosMeasure
  exact {}
theorem lintegral_hme {e : X → V} (he : IsOpenEmbedding e) {w : X → ℝ≥0} (hw : Continuous w) (h0 : μ (range e)ᶜ = 0)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) {ψ : V → ℝ≥0∞} (h : ∀ x, w x * φ x = ψ (e x)) :
    ∫⁻ x, φ x ∂hme μ e w = ∫⁻ v, ψ v ∂μ := by
  rw [hme, lintegral_withDensity_eq_lintegral_mul _ hw.measurable.coe_nnreal_ennreal hφ]
  simp only [Pi.mul_apply, h]
  rw [← he.measurableEmbedding.lintegral_map, he.measurableEmbedding.map_comap,
    restrict_eq_self_of_ae_mem (s := range e) h0]
theorem hme_preimage_eq_zero {e : X → V} (he : IsOpenEmbedding e) (w : X → ℝ≥0) {Z : Set V} (h0 : μ Z = 0) :
    hme μ e w (e ⁻¹' Z) = 0 := withDensity_absolutelyContinuous _ _ (by
  rw [he.measurableEmbedding.comap_apply]; exact measure_mono_null (image_preimage_subset _ _) h0)
theorem null_line [FiniteDimensional ℝ V] {Z : Set V} (hZ : MeasurableSet Z) (v : V) (h : ∀ x, {t : ℝ | x + t • v ∈ Z}.Finite) : μ Z = 0 := by
  have m : Measurable (Function.uncurry fun (x : V) (t : ℝ) => Z.indicator (1 : V → ℝ≥0∞) (x + t • v)) :=
    (measurable_one.indicator hZ).comp (Continuous.measurable (by fun_prop))
  have := lintegral_lintegral_swap (μ := μ) (ν := volume) m.aemeasurable
  have a : ∀ x, ∫⁻ t : ℝ, Z.indicator (1 : V → ℝ≥0∞) (x + t • v) = 0 := fun x =>
    (lintegral_indicator_one (h x).measurableSet).trans ((h x).measure_zero _)
  have b : ∀ t : ℝ, ∫⁻ x, Z.indicator (1 : V → ℝ≥0∞) (x + t • v) ∂μ = μ Z := fun t => by
    rw [lintegral_add_right_eq_self (μ := μ) (Z.indicator 1), lintegral_indicator_one hZ]
  simpa [a, b] using this
theorem null_det {ι : Type} [Fintype ι] [DecidableEq ι] {M : V → Matrix ι ι 𝕜} (hM : Continuous M) (v : V)
    (h : ∀ x (t : ℝ), M (x + t • v) = M x + (t : 𝕜) • 1) : μ {x | (M x).det = 0} = 0 :=
  have : FiniteDimensional ℝ V := Module.Finite.trans 𝕜 V
  null_line μ (isClosed_eq hM.matrix_det continuous_const).measurableSet v fun x => by
    simpa only [mem_ofPred_eq, h] using null_det_aux (M x)
end
theorem integral_eq_of_lintegral_homogeneous {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → ℂ}
    {g : Y → ℂ} (hf : Integrable f μ) (hg : Measurable g) {c : ℝ≥0} (hc : c ≠ 0)
    (h : ∀ θ : ℂ → ℝ≥0, Continuous θ → (∀ (r : ℝ≥0) z, θ (r * z) = r * θ z) →
      ∫⁻ x, θ (f x) ∂μ = c * ∫⁻ y, θ (g y) ∂ν) : Integrable g ν ∧ ∫ x, f x ∂μ = c * ∫ y, g y ∂ν := by
  have i : Integrable g ν := ⟨hg.aestronglyMeasurable, by
    have := h (‖·‖₊) (by fun_prop) (by simp)
    have h2 := this.symm.trans_lt hf.2
    exact lt_top_iff_ne_top.2 fun e => by
      have e : ∫⁻ y, ‖g y‖₊ ∂ν = ⊤ := e
      simp [e, hc] at h2⟩
  have k : ∀ L : ℂ →L[ℝ] ℝ, L (∫ x, f x ∂μ) = c * L (∫ y, g y ∂ν) := fun L => by
    have p : ∀ L : ℂ →L[ℝ] ℝ, ∫⁻ x, ENNReal.ofReal (L (f x)) ∂μ = c * ∫⁻ y, ENNReal.ofReal (L (g y)) ∂ν := fun L =>
      h (fun z => (L z).toNNReal) (by fun_prop) fun r z => by
        have := L.map_smul (r : ℝ) z
        rw [Complex.real_smul] at this
        rw [this, smul_eq_mul, Real.toNNReal_mul (NNReal.coe_nonneg r)]; simp
    have p2 := p (-L)
    simp only [_root_.neg_apply] at p2
    rw [← L.integral_comp_comm hf, ← L.integral_comp_comm i,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp hf),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp i), p, p2]
    simp [mul_sub]
  exact ⟨i, Complex.ext (by simpa using k Complex.reCLM) (by simpa using k Complex.imCLM)⟩
theorem cutoff {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {B K : Subgroup H} (hB : IsClosed (B : Set H))
    (hK : IsCompact (K : Set H)) (iw : ∀ g, ∃ b ∈ B, ∃ k ∈ K, g = b * k) (α : Measure B) [α.IsHaarMeasure]
    {δ : B → ℝ≥0} (hδ : Continuous δ) (h0 : ∀ b, δ b ≠ 0) (hr : (α.withDensity fun b => δ b).IsMulRightInvariant) :
    ∃ ψ : H → ℝ≥0∞, Measurable ψ ∧ ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ F : H → ℝ≥0∞, Measurable F → (∀ (b : B) g, F (b * g) = δ b * F g) →
      ∀ (X : Type) [MeasurableSpace X] (σ : Measure X) [SFinite σ] (s : X → H), Measurable s →
        ∫⁻ b, ∫⁻ x, F (b * s x) * ψ (b * s x) ∂σ ∂α = c * ∫⁻ x, F (s x) ∂σ := by
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hB
  obtain ⟨U, hU, h1⟩ := exists_compact_mem_nhds (1 : H)
  have hC := hU.mul hK
  set ρ := α.withDensity fun b => δ b
  have mδ : Measurable fun b => (δ b : ℝ≥0∞) := hδ.measurable.coe_nnreal_ennreal
  have : IsLocallyFiniteMeasure ρ := IsLocallyFiniteMeasure.withDensity_coe hδ
  have : IsOpenPosMeasure ρ := (withDensity_absolutelyContinuous'
    mδ.aemeasurable (ae_of_all _ fun x => by simpa using h0 x)).isOpenPosMeasure
  let ψ : H → ℝ≥0∞ := (U * K).indicator 1
  have mψ : Measurable ψ := measurable_one.indicator hC.measurableSet
  have hC' : IsCompact (Subtype.val ⁻¹' (U * K) : Set B) := hB.isClosedEmbedding_subtypeVal.isCompact_preimage hC
  have bar : ∀ g, ∫⁻ b : B, δ b * ψ (b * g) ∂α = ρ (Subtype.val ⁻¹' (U * K)) := fun g => by
    obtain ⟨b, hb, k, hk, rfl⟩ := iw g
    have m : Measurable fun x : B => ψ (x * (b * k)) := mψ.comp (Continuous.measurable (by fun_prop))
    refine (lintegral_withDensity_eq_lintegral_mul α mδ m).symm.trans ?_
    rw [← lintegral_indicator_one hC'.measurableSet, ← lintegral_mul_right_eq_self (μ := ρ) (indicator _ 1) ⟨b, hb⟩]
    refine lintegral_congr fun x => ?_
    have : x.1 * (b * k) ∈ U * K ↔ x.1 * b ∈ U * K := by
      constructor <;> rintro ⟨u, hu, y, hy, e⟩
      · exact ⟨u, hu, y * k⁻¹, K.mul_mem hy (K.inv_mem hk), by
          simp only [← mul_assoc] at e ⊢; rw [e]; simp⟩
      · exact ⟨u, hu, y * k, K.mul_mem hy hk, by simp only [← mul_assoc] at e ⊢; rw [e]⟩
    by_cases hx : x.1 * b ∈ U * K
    · exact (indicator_of_mem (this.2 hx) _).trans (indicator_of_mem (a := x * ⟨b, hb⟩)
        (s := Subtype.val ⁻¹' (U * K : Set H)) hx (1 : B → ℝ≥0∞)).symm
    · exact (indicator_of_notMem (mt this.1 hx) _).trans (indicator_of_notMem (a := x * ⟨b, hb⟩)
        (s := Subtype.val ⁻¹' (U * K : Set H)) hx _).symm
  refine ⟨ψ, mψ, (ρ (Subtype.val ⁻¹' (U * K))).toNNReal, ENNReal.toNNReal_ne_zero.2 ⟨(measure_pos_of_mem_nhds ρ
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := 1) (mem_of_superset h1 fun u hu =>
      mul_one u ▸ mul_mem_mul hu K.one_mem))).ne', hC'.measure_lt_top.ne⟩, fun F mF hF X _ σ _ s ms => ?_⟩
  have m : Measurable fun p : B × X => p.1.1 * s p.2 :=
    (measurable_subtype_coe.comp measurable_fst).mul (ms.comp measurable_snd)
  rw [ENNReal.coe_toNNReal hC'.measure_lt_top.ne, lintegral_lintegral_swap ((mF.comp m).mul (mψ.comp m)).aemeasurable,
    ← lintegral_const_mul _ (f := fun x => F (s x)) (mF.comp ms)]
  refine lintegral_congr fun x => ?_
  rw [← bar (s x), ← lintegral_mul_const _ (f := fun b : B => δ b * ψ (b * s x)) (mδ.mul (mψ.comp (Continuous.measurable (by fun_prop))))]
  exact lintegral_congr fun b => by rw [hF]; ring
end LocalHarmonicAnalysis.Lr.A
end
end
section
open MeasureTheory FourierTransform SchwartzMap Complex
open scoped InnerProductSpace FourierTransform ContDiff Real
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.LinearMapModulus
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def md (A : V ≃L[ℝ] V) : ℝ := |(LinearMap.det (A : V →ₗ[ℝ] V))⁻¹|
theorem det_ne (A : V ≃L[ℝ] V) : LinearMap.det (A : V →ₗ[ℝ] V) ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
theorem md_pos (A : V ≃L[ℝ] V) : 0 < md A := abs_pos.2 (inv_ne_zero (det_ne A))
theorem map_volume_eq_modulus_smul (A : V ≃L[ℝ] V) : Measure.map A volume = ENNReal.ofReal (md A) • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_ne A)
theorem integral_comp_eq_modulus_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : V ≃L[ℝ] V) (h : V → E) :
    ∫ x, h (A x) = md A • ∫ x, h x := by
  have := integral_map_equiv (μ := volume) A.toHomeomorph.toMeasurableEquiv h
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at this
  rw [← this, map_volume_eq_modulus_smul, integral_smul_measure, ENNReal.toReal_ofReal (md_pos A).le]
theorem memLp_comp_continuousLinearEquiv {F : V → H} (hF : MemLp F 2 volume) (A : V ≃L[ℝ] V) : MemLp (fun x => F (A x)) 2 volume := by
  refine MemLp.comp_of_map (f := A) ?_ A.continuous.measurable.aemeasurable
  rw [map_volume_eq_modulus_smul]; exact hF.smul_measure ENNReal.ofReal_ne_top
theorem dual (F : Lp H 2 (volume : Measure V)) (φ : 𝓢(V, ℂ)) : ∫ x, φ x • (𝓕 F : Lp H 2 (volume : Measure V)) x = ∫ x, 𝓕 (φ : V → ℂ) x • F x := by
  have := congrArg (fun u => u φ) (Lp.fourier_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at this
  exact this.symm
theorem integrable_schwartz_smul_Lp (F : Lp H 2 (volume : Measure V)) (φ : 𝓢(V, ℂ)) : Integrable fun x => φ x • F x :=
  memLp_one_iff_integrable.1 (MemLp.smul (φ.memLp 2 volume) (Lp.memLp F) (r := 1))
theorem fourier_affine_ae_eq (F G : Lp H 2 (volume : Measure V)) (A B : V ≃L[ℝ] V) (hAB : ∀ x ξ, ⟪A x, B ξ⟫_ℝ = ⟪x, ξ⟫_ℝ) (T : H →L[ℂ] H) (v : V)
    (hG : G =ᵐ[volume] fun x => T (F (A (x + v)))) :
    (𝓕 G : Lp H 2 (volume : Measure V)) =ᵐ[volume] fun ξ => ((md A : ℂ) * 𝐞 ⟪ξ, v⟫_ℝ) • T ((𝓕 F : Lp H 2 (volume : Measure V)) (B ξ)) := by
  have hc : Continuous fun ξ : V => ((md A : ℂ) * 𝐞 ⟪ξ, v⟫_ℝ) := by fun_prop
  have hm : MemLp (fun ξ => ((md A : ℂ) * 𝐞 ⟪ξ, v⟫_ℝ) • T ((𝓕 F : Lp H 2 (volume : Measure V)) (B ξ))) 2 volume := by
    have h1 := T.comp_memLp' (memLp_comp_continuousLinearEquiv (Lp.memLp (𝓕 F : Lp H 2 (volume : Measure V))) B)
    refine MemLp.of_le_mul (c := md A) h1 (hc.aestronglyMeasurable.smul h1.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
    simp [norm_smul, abs_of_pos (md_pos A), Circle.norm_coe]
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (hm.locallyIntegrable one_le_two) fun g hg hs => ?_
  have s1 : HasCompactSupport (fun x => (g x : ℂ)) := hs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have d1 : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
  have d2 : ContDiff ℝ ∞ (fun x : V => (𝐞 ⟪x, v⟫_ℝ : ℂ)) := by
    simp only [Real.fourierChar_apply]
    exact (ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul contDiff_const |>.cexp
  have s2 : HasCompactSupport (fun x => (g x : ℂ) * (𝐞 ⟪x, v⟫_ℝ : ℂ)) := s1.mul_right
  let φ := s1.toSchwartzMap d1
  let ψ := compCLMOfContinuousLinearEquiv ℂ B.symm (s2.toSchwartzMap (d1.mul d2))
  have hψ : ∀ ξ, ψ (B ξ) = (g ξ : ℂ) * (𝐞 ⟪ξ, v⟫_ℝ : ℂ) := fun ξ => by simp [ψ]
  have key : ∀ x, md B • 𝓕 (ψ : V → ℂ) (A (x + v)) = 𝓕 (φ : V → ℂ) x := fun x => by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_comp_eq_modulus_smul B]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hψ]
    rw [real_inner_comm, hAB, inner_add_left, real_inner_comm ξ v, real_inner_comm ξ x, neg_add, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv 𝐞 ⟪ξ, v⟫_ℝ]
    simp only [Circle.smul_def, Circle.coe_mul, Circle.coe_inv, smul_eq_mul]
    have := Circle.coe_ne_zero (𝐞 ⟪ξ, v⟫_ℝ)
    show _ = _ * (g ξ : ℂ)
    field_simp
  calc ∫ x, g x • (𝓕 G : Lp H 2 (volume : Measure V)) x = ∫ x, φ x • (𝓕 G : Lp H 2 (volume : Measure V)) x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_); exact (Complex.coe_smul _ _).symm
    _ = ∫ x, md B • T (𝓕 (ψ : V → ℂ) (A (x + v)) • F (A (x + v))) := by
        rw [dual]; refine integral_congr_ae (hG.mono fun x hx => ?_)
        simp only [hx, ← key, map_smul, smul_assoc]
    _ = md B • md A • T (∫ y, 𝓕 (ψ : V → ℂ) y • F y) := by
        rw [integral_smul, integral_add_right_eq_self (fun x => T (𝓕 (ψ : V → ℂ) (A x) • F (A x))) v,
          integral_comp_eq_modulus_smul A fun y => T (𝓕 (ψ : V → ℂ) y • F y), ← T.integral_comp_comm (φ := fun y => 𝓕 (ψ : V → ℂ) y • F y) (integrable_schwartz_smul_Lp F (𝓕 ψ))]
    _ = md A • ∫ ξ, T (ψ (B ξ) • (𝓕 F : Lp H 2 (volume : Measure V)) (B ξ)) := by
        rw [← dual, integral_comp_eq_modulus_smul B fun y => T (ψ y • (𝓕 F : Lp H 2 (volume : Measure V)) y), T.integral_comp_comm (integrable_schwartz_smul_Lp _ ψ), smul_comm]
    _ = _ := by
        rw [← integral_smul]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hψ, map_smul, ← Complex.coe_smul, smul_smul]; congr 1; ring
theorem l1_uniq {h : V → ℂ} (hi : Integrable h) (h0 : ∀ v, ∫ ξ, (𝐞 ⟪ξ, v⟫_ℝ : ℂ) * h ξ = 0) : h =ᵐ[volume] 0 := by
  have hz : ∀ v, 𝓕 h v = 0 := fun v => by
    rw [Real.fourier_eq, ← h0 (-v)]; simp [Circle.smul_def]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable fun g hg hs => ?_
  have s1 : HasCompactSupport (fun x => (g x : ℂ)) := hs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have d1 : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
  let φ := s1.toSchwartzMap d1
  have := VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner ((𝓕⁻ φ).integrable (μ := volume)) hi
  have e : ∫ x, 𝓕 (𝓕⁻ φ) x * h x = ∫ x, (𝓕⁻ φ) x * 𝓕 h x := by
    simp only [ContinuousLinearMap.mul_apply', flip_innerₗ] at this; exact this
  rw [fourier_fourierInv_eq] at e
  simp only [hz, mul_zero, integral_zero] at e
  rw [← e]; rfl
theorem ae_orth (F₀ F : Lp H 2 (volume : Measure V)) (A B : V ≃L[ℝ] V) (hAB : ∀ x ξ, ⟪A x, B ξ⟫_ℝ = ⟪x, ξ⟫_ℝ) (T : H →L[ℂ] H)
    (h : ∀ v, ∫ x, ⟪F₀ x, T (F (A (x + v)))⟫_ℂ = 0) :
    ∀ᵐ ξ, ⟪(𝓕 F₀ : Lp H 2 (volume : Measure V)) ξ, T ((𝓕 F : Lp H 2 (volume : Measure V)) (B ξ))⟫_ℂ = 0 := by
  have h1 := T.comp_memLp' (memLp_comp_continuousLinearEquiv (Lp.memLp (𝓕 F : Lp H 2 (volume : Measure V))) B)
  refine l1_uniq ?_ fun v => ?_
  · refine (L2.integrable_inner (𝕜 := ℂ) (𝓕 F₀ : Lp H 2 (volume : Measure V)) (h1.toLp _)).congr (h1.coeFn_toLp.mono fun x hx => ?_)
    simp only [hx]; rfl
  have h2 : MemLp (fun x => T (F (A (x + v)))) 2 volume :=
    (T.comp_memLp' (memLp_comp_continuousLinearEquiv (Lp.memLp F) A)).comp_measurePreserving (measurePreserving_add_right volume v)
  have h3 := Lp.inner_fourier_eq F₀ (h2.toLp _)
  rw [L2.inner_def, L2.inner_def, integral_congr_ae (g := fun ξ => (md A : ℂ) * ((𝐞 ⟪ξ, v⟫_ℝ : ℂ) *
      ⟪(𝓕 F₀ : Lp H 2 (volume : Measure V)) ξ, T ((𝓕 F : Lp H 2 (volume : Measure V)) (B ξ))⟫_ℂ))
    ((fourier_affine_ae_eq F _ A B hAB T v h2.coeFn_toLp).mono fun x hx => by simp only [hx, inner_smul_right, mul_assoc]),
    integral_const_mul, integral_congr_ae (f := fun x => ⟪F₀ x, h2.toLp _ x⟫_ℂ) (g := fun x => ⟪F₀ x, T (F (A (x + v)))⟫_ℂ)
    (h2.coeFn_toLp.mono fun x hx => by simp only [hx]), h v] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast (md_pos A).ne')
end LocalHarmonicAnalysis.LinearMapModulus
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.A
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def BB (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subgroup (G 𝕜 n) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' a b := BlockTriangular.mul a b
  inv_mem' {g} h := by
    have := g.invertible
    show BlockTriangular _ _
    rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h
theorem isClosed_BB : IsClosed (BB 𝕜 n : Set (G 𝕜 n)) := by
  show IsClosed {g : G 𝕜 n | ∀ ⦃a b : Fin n⦄, id b < id a → g.val a b = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const
instance : LocallyCompactSpace (BB 𝕜 n) := locallyCompactSpace_closed_subgroup isClosed_BB
def eG (g : G 𝕜 n) : Fin n → Fin n → 𝕜 := g.val
theorem isOpenEmbedding_eG : IsOpenEmbedding (eG (𝕜 := 𝕜) (n := n)) := by
  open scoped Matrix.Norms.Operator in exact Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) 𝕜)
theorem range_eG : (range (eG (𝕜 := 𝕜) (n := n)))ᶜ = {x | Matrix.det x = 0} := by
  ext x
  refine not_iff_comm.1 ⟨fun h => ⟨GeneralLinearGroup.mkOfDetNeZero x h, rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩; exact g.det_ne_zero
def RowRightMulLinearMap (g : Matrix (Fin n) (Fin n) 𝕜) : (Fin n → Fin n → 𝕜) →ₗ[𝕜] (Fin n → Fin n → 𝕜) :=
  LinearMap.pi fun a => (Matrix.toLin' gᵀ).comp (LinearMap.proj a)
def tr : (Fin n → Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → Fin n → 𝕜) where
  toFun x a b := x b a
  invFun x a b := x b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem det_RG (g : Matrix (Fin n) (Fin n) 𝕜) : (RowRightMulLinearMap g).det = g.det ^ n := by
  rw [RowRightMulLinearMap, LinearMap.det_pi]; simp
def mG : G 𝕜 n →* ℝ≥0 where
  toFun g := ‖g.val.det‖₊ ^ (dk 𝕜 * n)
  map_one' := by simp
  map_mul' a b := by simp [mul_pow]
theorem continuous_groupDensity : Continuous (mG (𝕜 := 𝕜) (n := n)) :=
  show Continuous fun g : G 𝕜 n => ‖g.val.det‖₊ ^ (dk 𝕜 * n) by fun_prop
def νG (μ : Measure (Fin n → Fin n → 𝕜)) : Measure (G 𝕜 n) := hme μ eG fun g => (mG g)⁻¹
instance νG_right (μ : Measure (Fin n → Fin n → 𝕜)) [μ.IsAddHaarMeasure] : (νG μ).IsMulRightInvariant :=
  hme_isMulRightInvariant μ isOpenEmbedding_eG mG continuous_groupDensity (fun g => RowRightMulLinearMap g.val) (fun g x => by
    ext a b
    show ∑ c, x.val a c * g.val c b = ∑ c, g.val c b * x.val a c
    simp [mul_comm]) fun g => by
      rw [det_RG, nnnorm_pow, ← pow_mul, mul_comm]; rfl
instance νG_haar (μ : Measure (Fin n → Fin n → 𝕜)) [μ.IsAddHaarMeasure] : (νG μ).IsHaarMeasure :=
  hme_isHaarMeasure μ isOpenEmbedding_eG (continuous_groupDensity.inv₀ (m_ne mG)) (fun g => inv_ne_zero (m_ne mG g)) <|
  hme_isMulLeftInvariant μ isOpenEmbedding_eG mG continuous_groupDensity (fun g => tr.toLinearMap ∘ₗ RowRightMulLinearMap g.valᵀ ∘ₗ tr.symm.toLinearMap) (fun g x => by
    ext a b; rfl) fun g => by
      rw [LinearMap.det_conj, det_RG, det_transpose, nnnorm_pow, ← pow_mul, mul_comm]; rfl
theorem null_sub (μ : Measure (Fin n → Fin n → 𝕜)) [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ι → Fin n} (hf : Function.Injective f) : μ {x | (Matrix.submatrix x f f).det = 0} = 0 :=
  null_det μ (M := fun x => Matrix.submatrix x f f) (by fun_prop) (1 : Matrix _ _ 𝕜) fun x t => by
    ext a b
    show x (f a) (f b) + t • (1 : Matrix _ _ 𝕜) (f a) (f b) = x (f a) (f b) + (t : 𝕜) • (1 : Matrix _ _ 𝕜) a b
    simp [one_apply, hf.eq_iff, RCLike.real_smul_eq_coe_mul]
def eB (b : BB 𝕜 n) : UpperTriangularIndex n → 𝕜 := fun p => b.1.val p.1.1 p.1.2
theorem uM_eB_eq_val (b : BB 𝕜 n) : uM (eB b) = b.1.val := by
  ext a c; unfold uM; split_ifs with h
  · rfl
  · exact (b.2 (not_le.1 h)).symm
theorem continuous_upperMatrix : Continuous (uM (𝕜 := 𝕜) (n := n)) :=
  continuous_pi fun a => continuous_pi fun c => by unfold uM; split_ifs <;> fun_prop
theorem range_eB : (range (eB (𝕜 := 𝕜) (n := n)))ᶜ = {x | (uM x).det = 0} := by
  ext x
  refine not_iff_comm.1 ⟨fun h => ⟨⟨GeneralLinearGroup.mkOfDetNeZero (uM x) h, fun a c (e : c < a) => dif_neg e.not_ge⟩,
    funext fun p => dif_pos p.2⟩, ?_⟩
  rintro ⟨g, rfl⟩
  rw [mem_ofPred_eq, uM_eB_eq_val]; exact g.1.det_ne_zero
theorem isOpenEmbedding_eB : IsOpenEmbedding (eB (𝕜 := 𝕜) (n := n)) where
  toIsEmbedding := IsEmbedding.of_comp (by unfold eB; fun_prop) continuous_upperMatrix (by
    rw [show uM ∘ eB = fun b : BB 𝕜 n => b.1.val from funext uM_eB_eq_val]
    exact isOpenEmbedding_eG.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ BB 𝕜 n))))
  isOpen_range := by
    rw [← isClosed_compl_iff, range_eB]; exact isClosed_eq continuous_upperMatrix.matrix_det continuous_const
theorem measure_compl_range_eB (β : Measure (UpperTriangularIndex n → 𝕜)) [β.IsAddHaarMeasure] : β (range eB)ᶜ = 0 := by
  rw [range_eB]
  refine null_det β continuous_upperMatrix (fun p => (1 : Matrix _ _ 𝕜) p.1.1 p.1.2) fun x t => ?_
  ext a c; rw [Matrix.add_apply]; unfold uM; split_ifs with h
  · simp [RCLike.real_smul_eq_coe_mul]
  · simp [one_apply_ne (not_le.1 h).ne']
def dg (a : Fin n) : BB 𝕜 n →* ℝ≥0 where
  toFun b := ‖b.1.val a a‖₊
  map_one' := by simp
  map_mul' x y := by
    rw [← nnnorm_mul, Subgroup.coe_mul, Units.val_mul, mul_apply, Finset.sum_eq_single a]
    · intro c _ h
      rcases lt_or_gt_of_ne h with h | h
      · rw [x.2 h, zero_mul]
      · rw [y.2 h, mul_zero]
    · simp
theorem continuous_diagonalEntry (a) : Continuous (dg (𝕜 := 𝕜) (n := n) a) :=
  show Continuous fun b : BB 𝕜 n => ‖b.1.val a a‖₊ by fun_prop
def mB (e : Fin n → ℕ) : BB 𝕜 n →* ℝ≥0 where
  toFun b := ∏ a, dg a b ^ (dk 𝕜 * e a)
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, Finset.prod_mul_distrib]
theorem continuous_borelDensity (e) : Continuous (mB (𝕜 := 𝕜) (n := n) e) :=
  continuous_finsetProd (f := fun a b => dg a b ^ (dk 𝕜 * e a)) Finset.univ fun a _ => (continuous_diagonalEntry a).pow _
theorem sum_upperTriangularIndex (f : Fin n × Fin n → 𝕜) (h : ∀ a c, c < a → f (a, c) = 0) : ∑ q : UpperTriangularIndex n, f q = ∑ a, ∑ c, f (a, c) := by
  rw [← Fintype.sum_prod_type, ← Finset.sum_subtype (Finset.univ.filter fun p => p.1 ≤ p.2) (by simp),
    Finset.sum_filter_of_ne]
  exact fun p _ e => not_lt.1 fun e' => e (h _ _ e')
theorem prod_upperTriangularIndex (f : Fin n × Fin n → ℝ≥0) : ∏ q : UpperTriangularIndex n, f q = ∏ a, ∏ c, if a ≤ c then f (a, c) else 1 := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p => p.1 ≤ p.2) (by simp), Finset.prod_filter,
    Fintype.prod_prod_type]
theorem injective_toLex_upperTriangularIndex : Function.Injective fun p : UpperTriangularIndex n => toLex p.1 := fun _ _ h => Subtype.ext (toLex.injective h)
def βB (β : Measure (UpperTriangularIndex n → 𝕜)) (e : Fin n → ℕ) : Measure (BB 𝕜 n) := hme β eB fun b => (mB e b)⁻¹
instance βB_haar (β : Measure (UpperTriangularIndex n → 𝕜)) [β.IsAddHaarMeasure] : (βB β fun a => n - a).IsHaarMeasure :=
  hme_isHaarMeasure β isOpenEmbedding_eB ((continuous_borelDensity _).inv₀ (m_ne _)) (fun g => inv_ne_zero (m_ne _ g)) <|
  hme_isMulLeftInvariant β isOpenEmbedding_eB _ (continuous_borelDensity _)
    (fun g => toLin' (of fun p q : UpperTriangularIndex n => if p.1.2 = q.1.2 then g.1.val p.1.1 q.1.1 else 0)) (fun g x => by
    ext p
    simp only [toLin'_apply, mulVec, dotProduct, eB, of_apply]
    rw [sum_upperTriangularIndex fun q => (if p.1.2 = q.2 then g.1.val p.1.1 q.1 else 0) * x.1.val q.1 q.2]
    · simp [mul_apply]
    · intro a c h; simp [x.2 h]) fun g => by
    rw [LinearMap.det_toLin', det_tri _ injective_toLex_upperTriangularIndex]
    · simp only [of_apply, if_true, nnnorm_prod]
      rw [prod_upperTriangularIndex fun p => ‖g.1.val p.1 p.1‖₊, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_filter]
      simp only []
      rw [Finset.prod_const, Finset.filter_le_eq_Ici, Fin.card_Ici, ← pow_mul, mul_comm]; rfl
    · intro p q h
      rcases Prod.Lex.toLex_lt_toLex.1 h with h | h
      · simp [g.2 h]
      · simp [h.2.ne']
theorem βB_right (β : Measure (UpperTriangularIndex n → 𝕜)) [β.IsAddHaarMeasure] : (βB β fun a => a + 1).IsMulRightInvariant :=
  hme_isMulRightInvariant β isOpenEmbedding_eB _ (continuous_borelDensity _)
    (fun g => toLin' (of fun p q : UpperTriangularIndex n => if p.1.1 = q.1.1 then g.1.val q.1.2 p.1.2 else 0)) (fun g x => by
    ext p
    simp only [toLin'_apply, mulVec, dotProduct, eB, of_apply]
    rw [sum_upperTriangularIndex fun q => (if p.1.1 = q.1 then g.1.val q.2 p.1.2 else 0) * x.1.val q.1 q.2]
    · simp [mul_apply, mul_comm]
    · intro a c h; simp [x.2 h]) fun g => by
    rw [LinearMap.det_toLin', ← det_transpose, det_tri _ injective_toLex_upperTriangularIndex]
    · simp only [transpose_apply, of_apply, if_true, nnnorm_prod]
      rw [prod_upperTriangularIndex fun p => ‖g.1.val p.2 p.2‖₊, Finset.prod_comm, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_filter]
      simp only []
      rw [Finset.prod_const, Finset.filter_ge_eq_Iic, Fin.card_Iic, ← pow_mul, mul_comm]; rfl
    · intro p q h
      rcases Prod.Lex.toLex_lt_toLex.1 h with h | h
      · simp [h.ne]
      · simp [g.2 h.2]
end LocalHarmonicAnalysis.Lr.A
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.A
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
instance hmK : (hm (MaximalCompactGL 𝕜 n)).IsHaarMeasure := hm_isHaarMeasure _
instance hmM (j) : (hm (MaximalCompactInterLevi 𝕜 n j)).IsHaarMeasure := hm_isHaarMeasure _
theorem iwasawa_exists_mem_BB_mul_mem_KK (g : G 𝕜 n) : ∃ b ∈ BB 𝕜 n, ∃ k ∈ MaximalCompactGL 𝕜 n, g = b * k :=
  let ⟨b, k, h1, h2, h3⟩ := iwasawa_decomposition₂ g; ⟨b, h2, k, h1, h3⟩
variable (μ : Measure (Fin n → Fin n → 𝕜)) [μ.IsAddHaarMeasure] (β : Measure (UpperTriangularIndex n → 𝕜)) [β.IsAddHaarMeasure]
def HaarProductFormula {X : Type} [MeasurableSpace X] (c : ℝ≥0∞) (σ : Measure X) (s : X → G 𝕜 n) : Prop :=
  ∀ φ : G 𝕜 n → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂νG μ = c * ∫⁻ b, ∫⁻ x, φ (b.1 * s x) ∂σ ∂βB β fun a => n - a
theorem pfK : ∃ c : ℝ≥0, c ≠ 0 ∧ HaarProductFormula μ β c (hm (MaximalCompactGL 𝕜 n)) Subtype.val := by
  have e : {g : G 𝕜 n | ∃ a ∈ BB 𝕜 n, ∃ b ∈ MaximalCompactGL 𝕜 n, g = a * b} = univ := eq_univ_of_forall iwasawa_exists_mem_BB_mul_mem_KK
  obtain ⟨c, c0, c1, h⟩ := WhittakerFunctionals.inProdHaar _ (BB 𝕜 n) (MaximalCompactGL 𝕜 n) (νG μ) (βB β fun a => n - a) (hm _) isClosed_BB
    Loc.isCompact_unitaryMaximalCompact.isClosed (Loc.isCompact_unitaryMaximalCompact.inter_left isClosed_BB) (e ▸ isOpen_univ) inferInstance inferInstance
    inferInstance inferInstance
  lift c to ℝ≥0 using c1
  refine ⟨c, by simpa using c0, fun φ hφ => ?_⟩
  have := h φ hφ
  rw [e, restrict_univ] at this
  rw [this]
  congr 1
  exact lintegral_congr fun b => lintegral_inv_eq_self (fun k : MaximalCompactGL 𝕜 n => φ (b.1 * k.1))
theorem det_K (k : MaximalCompactGL 𝕜 n) : ‖k.1.val.det‖₊ = 1 := by
  have := congrArg (fun x => ‖det x‖₊) (Loc.mem_unitaryMaximalCompact.1 k.2)
  simp only [det_mul, det_conjTranspose, nnnorm_mul, nnnorm_star, det_one, nnnorm_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [sq, this])
end LocalHarmonicAnalysis.Lr.A
namespace LocalHarmonicAnalysis.Lr
open A SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem iwasawaLebesgueMeasure_holds : IwasawaLebesgueMeasure 𝕜 := by
  intro n μ β _ _
  obtain ⟨c, c0, h⟩ := pfK μ β
  refine ⟨c, c0, fun φ hφ => ?_⟩
  have m1 : Measurable fun g : G 𝕜 n => mG g * φ (eG g) :=
    continuous_groupDensity.measurable.coe_nnreal_ennreal.mul (hφ.comp isOpenEmbedding_eG.continuous.measurable)
  rw [← lintegral_hme μ isOpenEmbedding_eG (continuous_groupDensity.inv₀ (m_ne mG)) (by rw [range_eG]; exact null_sub μ Function.injective_id) m1
    fun g => by rw [← mul_assoc, ← ENNReal.coe_mul, Pi.inv_apply, inv_mul_cancel₀ (m_ne _ _)]; simp]
  refine (h _ m1).trans ?_
  congr 1
  have m2 : Measurable fun p : BB 𝕜 n × MaximalCompactGL 𝕜 n => mG (p.1.1 * p.2.1) * φ (eG (p.1.1 * p.2.1)) :=
    m1.comp (Continuous.measurable (by fun_prop))
  refine lintegral_hme β isOpenEmbedding_eB ((continuous_borelDensity _).inv₀ (m_ne _)) (measure_compl_range_eB β) m2.lintegral_prod_right' fun b => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun k => ?_
  rw [uM_eB_eq_val, ← mul_assoc, ← ENNReal.coe_mul]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  have : mG (b.1 * k.1) = mB (fun a => n - a) b * ∏ a, A.dg a b ^ (dk 𝕜 * a.val) := by
    rw [map_mul]
    show ‖b.1.val.det‖₊ ^ _ * ‖k.1.val.det‖₊ ^ _ = (∏ a, A.dg a b ^ _) * _
    rw [det_K, one_pow, mul_one, det_of_isUpperTriangular b.2, nnnorm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel a.2.le]; rfl
  rw [this, Pi.inv_apply, inv_mul_cancel_left₀ (m_ne _ _)]
  push_cast; rfl
namespace A
def δB (b : BB 𝕜 n) : ℝ≥0 := mB (fun a => n - a) b * (mB (fun a => a + 1) b)⁻¹
theorem δB_cont : Continuous (δB (𝕜 := 𝕜) (n := n)) := (continuous_borelDensity _).mul ((continuous_borelDensity _).inv₀ (m_ne _))
theorem δB_eq (b : BB 𝕜 n) : (∏ a, (‖b.1.val a a‖ : ℂ) ^ (2 * (dk 𝕜 : ℂ) * rhoB n a)) = δB b := by
  show _ = (((((∏ a, _) * (∏ a, _)⁻¹ : ℝ≥0) : ℝ) : ℂ))
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun a _ => ?_
  have h : (‖b.1.val a a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 (m_ne (dg a) b))
  have : 2 * (dk 𝕜 : ℂ) * rhoB n a = ((dk 𝕜 * (n - a) : ℕ) : ℂ) - ((dk 𝕜 * (a + 1) : ℕ) : ℂ) := by
    push_cast [Nat.cast_sub a.2.le, rhoB]; ring
  rw [this, Complex.cpow_sub _ _ h, Complex.cpow_natCast, Complex.cpow_natCast, div_eq_mul_inv]; rfl
variable {μ : Measure (Fin n → Fin n → 𝕜)} [μ.IsAddHaarMeasure] {β : Measure (UpperTriangularIndex n → 𝕜)} [β.IsAddHaarMeasure]
theorem HaarProductFormula.cmp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {c c'} {σ : Measure X} {σ' : Measure Y}
    [SFinite σ] [SFinite σ'] {s s'} (h : HaarProductFormula μ β c σ s) (h' : HaarProductFormula μ β c' σ' s') (ms : Measurable s) (ms' : Measurable s')
    {F : G 𝕜 n → ℂ} (hF : Continuous F) (e : EqD F) {θ : ℂ → ℝ≥0} (hθ : Continuous θ)
    (hθ' : ∀ (r : ℝ≥0) z, θ (r * z) = r * θ z) : c * ∫⁻ x, θ (F (s x)) ∂σ = c' * ∫⁻ x, θ (F (s' x)) ∂σ' := by
  obtain ⟨ψ, mψ, d, d0, k⟩ := cutoff isClosed_BB Loc.isCompact_unitaryMaximalCompact iwasawa_exists_mem_BB_mul_mem_KK (βB β fun a => n - a) δB_cont
    (fun b => mul_ne_zero (m_ne _ _) (inv_ne_zero (m_ne _ _))) (by
      convert βB_right β using 1
      rw [βB, βB, hme, hme, ← withDensity_mul _ (f := fun x => ((mB (fun a => n - a) x)⁻¹ : ℝ≥0)) ((continuous_borelDensity _).inv₀ (m_ne _)).measurable.coe_nnreal_ennreal
        δB_cont.measurable.coe_nnreal_ennreal]
      congr 1; ext b
      rw [Pi.mul_apply, ← ENNReal.coe_mul, δB, inv_mul_cancel_left₀ (m_ne _ _)])
  have m : Measurable fun g => (θ (F g) : ℝ≥0∞) := (hθ.comp hF).measurable.coe_nnreal_ennreal
  have k := k _ m fun b g => by rw [e b.1 g b.2, δB_eq, hθ', ENNReal.coe_mul]
  have := (h _ (m.mul mψ)).symm.trans (h' _ (m.mul mψ))
  simp only [Pi.mul_apply] at this
  rw [k X σ s ms, k Y σ' s' ms', mul_left_comm, mul_left_comm c'] at this
  exact (ENNReal.mul_right_inj (by simpa using d0) ENNReal.coe_ne_top).1 this
theorem int_K {S : Subgroup (G 𝕜 n)} [CompactSpace S] {F : S → ℂ} (h : Continuous F) : Integrable F (hm S) :=
  have := isProbabilityMeasure_hm S
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
end A
theorem inv : Inv 𝕜 := by
  intro n F hF e g
  let μ : Measure (Fin n → Fin n → 𝕜) := addHaar
  let β : Measure (UpperTriangularIndex n → 𝕜) := addHaar
  obtain ⟨c, c0, h⟩ := pfK μ β
  have h' : HaarProductFormula μ β c (hm (MaximalCompactGL 𝕜 n)) fun k => k * g := fun φ hφ => by
    rw [← lintegral_mul_right_eq_self φ g, h (fun x => φ (x * g)) (hφ.comp (measurable_mul_const g))]
    simp [mul_assoc]
  simpa using (integral_eq_of_lintegral_homogeneous (c := 1) (int_K (F := fun k : MaximalCompactGL 𝕜 n => F (k * g)) (by fun_prop))
    (hF.comp continuous_subtype_val).measurable one_ne_zero fun θ a b => by
      simpa using (ENNReal.mul_right_inj (by simpa using c0) ENNReal.coe_ne_top).1
        (h'.cmp h (Continuous.measurable (by fun_prop)) measurable_subtype_coe hF e a b)).2
end LocalHarmonicAnalysis.Lr
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.A
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {j : ℕ}
theorem nM_entries_eq_self {Y : Matrix (Fin n) (Fin n) 𝕜} (h : ∀ a b : Fin n, a.val < j ∨ j ≤ b.val → Y a b = 0) :
    nM j (fun p => Y p.1.1 p.1.2) = Y := by
  ext a b; unfold nM; split_ifs with e
  · rfl
  · exact (h a b (by omega)).symm
theorem nM_apply_eq_zero (X : LowerLeftBlockIndex n j → 𝕜) (a b : Fin n) (h : a.val < j ∨ j ≤ b.val) : nM j X a b = 0 := dif_neg (by omega)
theorem nM_apply_index (X : LowerLeftBlockIndex n j → 𝕜) (p : LowerLeftBlockIndex n j) : nM j X p.1.1 p.1.2 = X p := dif_pos p.2
def nMLinearMap (j : ℕ) : (LowerLeftBlockIndex n j → 𝕜) →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜 where
  toFun := nM j
  map_add' X Y := by ext a b; rw [Matrix.add_apply]; unfold nM; split_ifs <;> simp
  map_smul' c X := by ext a b; rw [Matrix.smul_apply]; unfold nM; split_ifs <;> simp
theorem continuous_nilpotentMatrix : Continuous (nM (𝕜 := 𝕜) (n := n) j) :=
  continuous_pi fun a => continuous_pi fun c => by unfold nM; split_ifs <;> fun_prop
theorem continuous_oppositeUnipotent : Continuous (nb (𝕜 := 𝕜) (n := n) j) :=
  Units.continuous_iff.2 ⟨continuous_const.add continuous_nilpotentMatrix, continuous_const.sub continuous_nilpotentMatrix⟩
theorem oppositeUnipotent_add (X Y : LowerLeftBlockIndex n j → 𝕜) : nb j (X + Y) = nb j X * nb j Y := Units.ext (by
  show 1 + nMLinearMap j (X + Y) = (1 + nM j X) * (1 + nM j Y)
  rw [map_add]; simp [mul_add, add_mul, nM_mul_nM, nMLinearMap, add_assoc])
theorem oppositeUnipotent_zero : nb j (0 : LowerLeftBlockIndex n j → 𝕜) = 1 := Units.ext (by
  show 1 + nMLinearMap j 0 = 1
  simp)
theorem nb_neg_eq_inv (X : LowerLeftBlockIndex n j → 𝕜) : nb j (-X) = (nb j X)⁻¹ := eq_inv_of_mul_eq_one_left (by
  rw [← oppositeUnipotent_add, neg_add_cancel, oppositeUnipotent_zero])
theorem oppositeUnipotent_apply (X : LowerLeftBlockIndex n j → 𝕜) (p : LowerLeftBlockIndex n j) : (nb j X).val p.1.1 p.1.2 = X p := by
  show (1 + nM j X) _ _ = _
  rw [Matrix.add_apply, nM_apply_index, one_apply_ne (by have := p.2; omega), zero_add]
theorem isClosedEmbedding_oppositeUnipotent : IsClosedEmbedding (nb (𝕜 := 𝕜) (n := n) j) :=
  Function.LeftInverse.isClosedEmbedding (f := fun g p => g.val p.1.1 p.1.2) (fun X => funext (oppositeUnipotent_apply X))
    (by fun_prop) continuous_oppositeUnipotent
theorem KM_entry_eq_zero (k : MaximalCompactInterLevi 𝕜 n j) (a b : Fin n) (h : a.val < j) (h' : j ≤ b.val) : k.1.val a b = 0 := by
  have e : (k.1⁻¹).val = k.1.valᴴ := Units.inv_eq_of_mul_eq_one_left (Loc.mem_unitaryMaximalCompact.1 k.2.1)
  have := (k⁻¹).2.2 b a h h'
  rw [Subgroup.coe_inv, e] at this
  simpa using this
def cj (k : MaximalCompactInterLevi 𝕜 n j) : (LowerLeftBlockIndex n j → 𝕜) →ₗ[𝕜] (LowerLeftBlockIndex n j → 𝕜) where
  toFun X p := (k.1.val * nMLinearMap (𝕜 := 𝕜) (n := n) j X * (k⁻¹ : MaximalCompactInterLevi 𝕜 n j).1.val : Matrix (Fin n) (Fin n) 𝕜) p.1.1 p.1.2
  map_add' X Y := by ext p; simp [mul_add, add_mul]
  map_smul' c X := by ext p; simp
theorem nilpotentMatrix_conj (k : MaximalCompactInterLevi 𝕜 n j) (X : LowerLeftBlockIndex n j → 𝕜) : nM j (cj k X) = k.1.val * nM j X * (k⁻¹).1.val := by
  refine nM_entries_eq_self (Y := k.1.val * nM j X * (k⁻¹).1.val) fun a b h => ?_
  show (k.1.val * nM j X * (k⁻¹).1.val) a b = 0
  simp only [mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun c _ => ?_
  by_cases e : c.val < j ∨ j ≤ d.val
  · rw [nM_apply_eq_zero X c d e]; simp
  · rcases h with h | h
    · rw [KM_entry_eq_zero k a c h (by omega)]; simp
    · rw [KM_entry_eq_zero k⁻¹ d b (by omega) h]; simp
theorem oppositeUnipotent_conj (k : MaximalCompactInterLevi 𝕜 n j) (X : LowerLeftBlockIndex n j → 𝕜) : nb j (cj k X) = k.1 * nb j X * k.1⁻¹ := Units.ext (by
  show 1 + nM j (cj k X) = k.1.val * (1 + nM j X) * (k⁻¹).1.val
  rw [nilpotentMatrix_conj, mul_add, add_mul, mul_one, ← Units.val_mul]; simp)
def cjH : MaximalCompactInterLevi 𝕜 n j →* Module.End 𝕜 (LowerLeftBlockIndex n j → 𝕜) where
  toFun := cj
  map_one' := LinearMap.ext fun X => isClosedEmbedding_oppositeUnipotent.injective (by simp [oppositeUnipotent_conj])
  map_mul' a b := LinearMap.ext fun X => isClosedEmbedding_oppositeUnipotent.injective (by simp [oppositeUnipotent_conj, mul_assoc])
theorem nnnorm_det_conj_eq_one (k : MaximalCompactInterLevi 𝕜 n j) : ‖(cj k).det‖₊ = 1 := by
  have c : Continuous fun k : MaximalCompactInterLevi 𝕜 n j => ‖(cj k).det‖₊ := by
    simp only [← LinearMap.det_toMatrix']
    refine (Continuous.matrix_det (continuous_pi fun p => continuous_pi fun q => ?_)).nnnorm
    rw [show (fun k : MaximalCompactInterLevi 𝕜 n j => LinearMap.toMatrix' (cj k) p q) = fun k =>
      (k.1.val * nMLinearMap (𝕜 := 𝕜) (n := n) j (Pi.single q 1) * (k⁻¹).1.val : Matrix (Fin n) (Fin n) 𝕜) p.1.1 p.1.2
      from funext fun k => LinearMap.toMatrix'_apply _ _ _]
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_range c).bddAbove
  exact WhittakerFunctionals.char_one ((nnnormHom.toMonoidHom.comp (LinearMap.det (A := 𝕜))).comp cjH) (u := k) (B := B) fun m => hB ⟨k ^ m, rfl⟩
theorem measurePreserving_conj_nilradical (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] (k : MaximalCompactInterLevi 𝕜 n j) : MeasurePreserving (cj k) μ μ :=
  have m := (cj k).continuous_of_finiteDimensional.measurable
  ⟨m, Measure.ext fun s hs => by
    rw [map_apply m hs, pre_lin μ _ (fun h => by simpa [h] using nnnorm_det_conj_eq_one k), nnnorm_det_conj_eq_one]; simp⟩
theorem mul_S (k k' : MaximalCompactInterLevi 𝕜 n j) (X X' : LowerLeftBlockIndex n j → 𝕜) :
    (k * k').1 * nb j (cj k'⁻¹ X + X') = k.1 * nb j X * (k'.1 * nb j X') := by simp [oppositeUnipotent_add, oppositeUnipotent_conj, mul_assoc]
def CompactLeviUnipotentSubgroup (𝕜 : Type) [RCLike 𝕜] (n j : ℕ) : Subgroup (G 𝕜 n) where
  carrier := range fun p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j => p.2.1 * nb j p.1
  one_mem' := ⟨(0, 1), by simp [oppositeUnipotent_zero]⟩
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨(_, _), mul_S ..⟩
  inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨(cj p.2 (-p.1), p.2⁻¹), by simp [oppositeUnipotent_conj, nb_neg_eq_inv]⟩
theorem isCompact_KM : IsCompact (MaximalCompactInterLevi 𝕜 n j : Set (G 𝕜 n)) := Loc.isCompact_unitaryMaximalCompact.inter_right (isClosed_Pj j)
theorem isClosed_compactLeviUnipotentSubgroup : IsClosed (CompactLeviUnipotentSubgroup 𝕜 n j : Set (G 𝕜 n)) := by
  convert (isClosedEmbedding_oppositeUnipotent (𝕜 := 𝕜) (n := n) (j := j)).isClosed_range.mul_left_of_isCompact (isCompact_KM (j := j)) using 1
  ext g
  exact ⟨fun ⟨p, h⟩ => ⟨_, p.2.2, _, ⟨_, rfl⟩, h⟩, fun ⟨k, hk, _, ⟨X, e⟩, h⟩ => ⟨(X, ⟨k, hk⟩), by rw [← h, ← e]⟩⟩
def Ψ (p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j) : CompactLeviUnipotentSubgroup 𝕜 n j := (⟨_, p, rfl⟩ : CompactLeviUnipotentSubgroup 𝕜 n j)⁻¹
theorem Ψ_cont : Continuous (Ψ (𝕜 := 𝕜) (n := n) (j := j)) :=
  (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul (continuous_oppositeUnipotent.comp continuous_fst)) _).inv
theorem Ψ_surj : Function.Surjective (Ψ (𝕜 := 𝕜) (n := n) (j := j)) := fun s =>
  let ⟨p, h⟩ := (s⁻¹).2; ⟨p, inv_eq_iff_eq_inv.2 (Subtype.ext h)⟩
theorem map_prod_hm_isHaarMeasure (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] : ((μ.prod (hm _)).map Ψ).IsHaarMeasure where
  toIsOpenPosMeasure := Ψ_cont.isOpenPosMeasure_map Ψ_surj
  map_mul_left_eq_self g := by
    obtain ⟨q, rfl⟩ := Ψ_surj g
    have mp := ((measurePreserving_add_right μ q.1).comp (measurePreserving_conj_nilradical μ q.2⁻¹)).prod
      (measurePreserving_mul_right (hm (MaximalCompactInterLevi 𝕜 n j)) q.2)
    rw [Measure.map_map (measurable_const_mul _) Ψ_cont.measurable]
    conv_rhs => rw [← mp.map_eq, Measure.map_map Ψ_cont.measurable mp.measurable]
    congr 1
    funext p
    show Ψ q * Ψ p = _
    rw [Ψ, Ψ, ← _root_.mul_inv_rev]
    exact congrArg _ (Subtype.ext (mul_S ..).symm)
  lt_top_of_isCompact C hC := by
    rw [map_apply Ψ_cont.measurable hC.measurableSet]
    have c := (isClosedEmbedding_oppositeUnipotent (j := j)).isCompact_preimage ((isCompact_KM (j := j)).mul (hC.image continuous_subtype_val).inv)
    refine lt_of_le_of_lt (measure_mono fun p hp => ?_) (c.prod isCompact_univ).measure_lt_top
    exact ⟨⟨_, (p.2⁻¹).2, p.2.1 * nb j p.1, mem_inv.2 ⟨_, hp, rfl⟩, by simp⟩, trivial⟩
theorem BB_le_Pj : BB 𝕜 n ≤ MaximalParabolicSubgroup 𝕜 n j := fun _ h a b h1 h2 => h (show b < a from h1.trans_le h2)
theorem isCompact_BB_inf_SS : IsCompact ((BB 𝕜 n ⊓ CompactLeviUnipotentSubgroup 𝕜 n j : Subgroup _) : Set (G 𝕜 n)) := by
  refine (isCompact_KM (j := j)).of_isClosed_subset (isClosed_BB.inter isClosed_compactLeviUnipotentSubgroup) ?_
  rintro _ ⟨h, ⟨X, k⟩, rfl⟩
  have : nb j X ∈ MaximalParabolicSubgroup 𝕜 n j := ((MaximalParabolicSubgroup 𝕜 n j).mul_mem_cancel_left k.2.2).1 (BB_le_Pj h)
  have : X = 0 := funext fun p => (oppositeUnipotent_apply X p).symm.trans (this _ _ p.2.1 p.2.2)
  simp [this, oppositeUnipotent_zero]
end LocalHarmonicAnalysis.Lr.A
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.A
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {j : ℕ}
theorem cell {g : G 𝕜 n} (h : (g.val.submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → _) Subtype.val).det ≠ 0) :
    ∃ a ∈ BB 𝕜 n, ∃ b ∈ CompactLeviUnipotentSubgroup 𝕜 n j, g = a * b := by
  set D := g.val.submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → _) Subtype.val
  let C := g.val.submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → _) id
  let X : LowerLeftBlockIndex n j → 𝕜 := fun p => (D⁻¹ * C) ⟨p.1.1, p.2.2⟩ p.1.2
  have hp : g * (nb j X)⁻¹ ∈ MaximalParabolicSubgroup 𝕜 n j := fun a b h1 h2 => by
    show (g.val * (1 - nM j X)) a b = 0
    have := congrFun₂ (mul_nonsing_inv_cancel_left D C h.isUnit) ⟨a, h2⟩ b
    rw [mul_sub, mul_one, Matrix.sub_apply, sub_eq_zero]
    refine this.symm.trans ?_
    rw [mul_apply, mul_apply, ← Finset.sum_filter_of_ne (p := fun c : Fin n => j ≤ c.val)
      fun c _ e => not_lt.1 fun e' => e (by rw [nM_apply_eq_zero X c b (.inl e'), mul_zero]),
      Finset.sum_subtype (p := fun c : Fin n => j ≤ c.val) _ (by simp)]
    exact Finset.sum_congr rfl fun c _ => congrArg _ (nM_apply_index X ⟨(c, b), h1, c.2⟩).symm
  obtain ⟨b, hb, k, hk, e⟩ := iwasawa_exists_mem_BB_mul_mem_KK (g * (nb j X)⁻¹)
  exact ⟨b, hb, _, ⟨(X, ⟨k, hk, ((MaximalParabolicSubgroup 𝕜 n j).mul_mem_cancel_left (BB_le_Pj hb)).1 (e ▸ hp)⟩), rfl⟩, by
    simp [← mul_assoc, ← e]⟩
theorem cell_open : IsOpen {g : G 𝕜 n | ∃ a ∈ BB 𝕜 n, ∃ b ∈ CompactLeviUnipotentSubgroup 𝕜 n j, g = a * b} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have o : IsOpen {g : G 𝕜 n | ((a⁻¹ * g * b⁻¹).val.submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → _)
    Subtype.val).det ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  refine mem_of_superset (o.mem_nhds (by simp [submatrix_one _ Subtype.val_injective])) fun g hg => ?_
  obtain ⟨a', ha', b', hb', e⟩ := cell hg
  exact ⟨_, mul_mem ha ha', _, mul_mem hb' hb, by rw [mul_assoc, ← mul_assoc a', ← e]; simp [mul_assoc]⟩
theorem pfS (μ : Measure (Fin n → Fin n → 𝕜)) [μ.IsAddHaarMeasure] (β : Measure (UpperTriangularIndex n → 𝕜)) [β.IsAddHaarMeasure]
    (ν : Measure (LowerLeftBlockIndex n j → 𝕜)) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ HaarProductFormula μ β c (ν.prod (hm (MaximalCompactInterLevi 𝕜 n j))) fun p => p.2.1 * nb j p.1 := by
  obtain ⟨c, c0, c1, h⟩ := WhittakerFunctionals.inProdHaar _ (BB 𝕜 n) (CompactLeviUnipotentSubgroup 𝕜 n j) (νG μ) (βB β fun a => n - a) _ isClosed_BB
    isClosed_compactLeviUnipotentSubgroup isCompact_BB_inf_SS cell_open inferInstance inferInstance inferInstance (map_prod_hm_isHaarMeasure ν)
  lift c to ℝ≥0 using c1
  refine ⟨c, by simpa using c0, fun φ hφ => ?_⟩
  have := h φ hφ
  rw [restrict_eq_self_of_ae_mem (μ := νG μ) (s := {g : G 𝕜 n | ∃ a ∈ BB 𝕜 n, ∃ b ∈ CompactLeviUnipotentSubgroup 𝕜 n j, g = a * b}) (measure_mono_null (fun g hg => not_not.1 fun e => hg (cell e))
    (hme_preimage_eq_zero μ isOpenEmbedding_eG _ (null_sub μ (f := (Subtype.val : {a : Fin n // j ≤ a.val} → _)) Subtype.val_injective)))] at this
  rw [this]
  congr 1
  refine lintegral_congr fun b => ?_
  rw [lintegral_map (f := fun s : CompactLeviUnipotentSubgroup 𝕜 n j => φ (b.1 * s.1⁻¹)) (hφ.comp (Continuous.measurable (by fun_prop))) Ψ_cont.measurable]
  simp [Ψ]
end LocalHarmonicAnalysis.Lr.A
namespace LocalHarmonicAnalysis.Lr
open A SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
theorem big {𝕜 : Type} [RCLike 𝕜] : Big 𝕜 := by
  intro n j ν _
  let μ : Measure (Fin n → Fin n → 𝕜) := addHaar
  let β : Measure (UpperTriangularIndex n → 𝕜) := addHaar
  obtain ⟨c, c0, h⟩ := pfK μ β
  obtain ⟨d, d0, h'⟩ := pfS μ β ν
  refine ⟨(d / c : ℝ≥0), by positivity, fun F hF e => ?_⟩
  have m : Continuous fun p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j => p.2.1 * nb j p.1 :=
    (continuous_subtype_val.comp continuous_snd).mul (continuous_oppositeUnipotent.comp continuous_fst)
  obtain ⟨i, k⟩ := integral_eq_of_lintegral_homogeneous (c := d / c) (ν := ν.prod (hm _)) (int_K (hF.comp continuous_subtype_val))
    (hF.comp m).measurable (div_ne_zero d0 c0) fun θ a b => by
      refine (ENNReal.mul_right_inj (a := c) (by simpa using c0) ENNReal.coe_ne_top).1 ?_
      rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ c0]
      exact h.cmp h' measurable_subtype_coe m.measurable hF e a b
  exact ⟨i, k.trans (by rw [integral_prod _ i]; rfl)⟩
end LocalHarmonicAnalysis.Lr
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.LinearMapModulus
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.A
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem ex_row {ξ : Fin (m + 1) → 𝕜} (h : ξ ≠ 0) : ∃ s : G 𝕜 (m + 1), s.val 0 = ξ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : ∑ k, ξ k • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) k = ξ := by
    ext j; simp [Finset.sum_apply, Matrix.one_apply]
  have d := det_updateRow_sum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i ξ
  rw [e] at d
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (((1 : Matrix _ _ 𝕜).updateRow i ξ).submatrix (Equiv.swap 0 i) id) ?_, ?_⟩
  · rw [det_permute, d]
    refine mul_ne_zero ?_ (by simpa using hi)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 i)) with h | h <;> simp [h]
  · ext j; simp
theorem row_mul (a b : G 𝕜 (m + 1)) : (a * b).val 0 = a.val 0 ᵥ* b.val := by
  ext j; simp [Matrix.mul_apply, vecMul, dotProduct]
def lm (s : G 𝕜 m) : (Fin m → Fin m → 𝕜) ≃ₗ[ℝ] (Fin m → Fin m → 𝕜) where
  toFun x := (s.val * Matrix.of x : Matrix _ _ 𝕜)
  invFun x := ((s⁻¹).val * Matrix.of x : Matrix _ _ 𝕜)
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' c x := Matrix.mul_smul s.val c (Matrix.of x)
  left_inv x := Units.inv_mul_cancel_left s (Matrix.of x)
  right_inv x := Units.mul_inv_cancel_left s (Matrix.of x)
theorem continuous_uncurry_of_strongly_continuous (τ : G 𝕜 m →* (H ≃ₗᵢ[ℂ] H)) (hτ : ∀ u, Continuous fun g => τ g u) :
    Continuous fun p : H × G 𝕜 m => τ p.2 p.1 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 hτ fun g => (τ g).lipschitz
theorem swap_ae (τ : G 𝕜 m →* (H ≃ₗᵢ[ℂ] H)) (hτ : ∀ u, Continuous fun g => τ g u) (μ : Measure (Fin m → 𝕜)) [SFinite μ]
    (ν : Measure (Fin m → Fin m → 𝕜)) [SFinite ν] {F₀ F : (Fin m → 𝕜) → H} (m0 : StronglyMeasurable F₀)
    (m1 : StronglyMeasurable F) (h : ∀ g : G 𝕜 m, ∀ᵐ ξ ∂μ, ⟪F₀ ξ, τ g (F (ξ ᵥ* g.val))⟫_ℂ = 0) :
    ∀ᵐ ξ ∂μ, ∀ᵐ x ∂ν, ∀ g : G 𝕜 m, eG g = x → ⟪F₀ ξ, τ g (F (ξ ᵥ* g.val))⟫_ℂ = 0 := by
  have he := (isOpenEmbedding_eG (𝕜 := 𝕜) (n := m)).measurableEmbedding
  have : SecondCountableTopology (G 𝕜 m) := isOpenEmbedding_eG.isEmbedding.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace (G 𝕜 m) := isOpenEmbedding_eG.isEmbedding.metrizableSpace
  have a1 : Measurable fun p : (Fin m → Fin m → 𝕜) × (Fin m → 𝕜) => he.invFun p.1 :=
    he.measurable_invFun.comp measurable_fst
  have c1 : Continuous fun p : G 𝕜 m × (Fin m → 𝕜) => p.2 ᵥ* p.1.val := by fun_prop
  have a2 : StronglyMeasurable fun p : (Fin m → Fin m → 𝕜) × (Fin m → 𝕜) => F (p.2 ᵥ* (he.invFun p.1).val) :=
    m1.comp_measurable (c1.measurable.comp (a1.prodMk measurable_snd))
  have a3 := ((m0.comp_measurable measurable_snd).inner (𝕜 := ℂ)
    ((continuous_uncurry_of_strongly_continuous τ hτ).comp_stronglyMeasurable (a2.prodMk a1.stronglyMeasurable))).measurable
  have := (ae_ae_comm (μ := ν) (ν := μ) (p := fun x ξ => ⟪F₀ ξ, τ (he.invFun x) (F (ξ ᵥ* (he.invFun x).val))⟫_ℂ = 0)
    (a3 (measurableSet_singleton 0))).1 (ae_of_all _ fun x => h _)
  refine this.mono fun ξ h1 => h1.mono fun x h2 g hg => ?_
  rwa [← hg, he.leftInverse_invFun g] at h2
theorem meas_succ (τ : G 𝕜 (m + 1) →* (H ≃ₗᵢ[ℂ] H)) (hτ : ∀ u, Continuous fun g => τ g u) (e : Fin (m + 1) → 𝕜) (he : e ≠ 0 ∨ m + 1 = 0)
    (irr : ∀ u₀ u : H, (∀ p : G 𝕜 (m + 1), e ᵥ* p.val = e → ⟪u₀, τ p u⟫_ℂ = 0) → u = 0 ∨ u₀ = 0)
    (μ : Measure (Fin (m + 1) → 𝕜)) [μ.IsAddHaarMeasure] {F₀ F : (Fin (m + 1) → 𝕜) → H} (m0 : StronglyMeasurable F₀)
    (m1 : StronglyMeasurable F) (h : ∀ g : G 𝕜 (m + 1), ∀ᵐ ξ ∂μ, ⟪F₀ ξ, τ g (F (ξ ᵥ* g.val))⟫_ℂ = 0) :
    F =ᵐ[μ] 0 ∨ F₀ =ᵐ[μ] 0 := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : (𝓝[≠] (0 : Fin (m + 1) → 𝕜)).NeBot := inferInstance
  have : NullSingletonClass μ := IsAddHaarMeasure.nullSingletonClass μ
  have : IsAddHaarMeasure (Measure.pi fun _ : Fin (m + 1) => μ) := pi.isAddHaarMeasure _
  have : IsAddHaarMeasure (Measure.pi fun _ : Fin m => μ) := pi.isAddHaarMeasure _
  refine or_iff_not_imp_right.2 fun hF => ?_
  have nz : ∀ᵐ ξ ∂μ, ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Fin (m + 1) → 𝕜))
  obtain ⟨ξ, x0, x1, x2⟩ := ((not_eventually.1 hF).and_eventually
    (nz.and (swap_ae τ hτ μ (Measure.pi fun _ => μ) m0 m1 h))).exists
  obtain ⟨s, hs⟩ := ex_row x1
  obtain ⟨t, ht⟩ := ex_row (he.resolve_right (by simp))
  have o : ∀ g : G 𝕜 (m + 1), g.val 0 ᵥ* (g⁻¹).val = (1 : G 𝕜 (m + 1)).val 0 := fun g => by rw [← row_mul]; simp
  have o' : ∀ g : G 𝕜 (m + 1), (1 : G 𝕜 (m + 1)).val 0 ᵥ* g.val = g.val 0 := fun g => by rw [← row_mul]; simp
  have h3 : ∀ᵐ x ∂(Measure.pi fun _ : Fin (m + 1) => μ), ∀ g : G 𝕜 (m + 1), eG g = x →
      ⟪F₀ ξ, τ (s⁻¹ * g) (F (x 0))⟫_ℂ = 0 := by
    refine ((LinearMap.quasiMeasurePreserving _ (lm s⁻¹).toLinearMap (lm s⁻¹).isUnit_det'.ne_zero).ae x2).mono
      fun x hx g hg => ?_
    have := hx (s⁻¹ * g) (by rw [← hg]; rfl)
    rwa [Units.val_mul, ← vecMul_vecMul, ← hs, o, o', hs, show g.val 0 = x 0 from congrFun hg 0] at this
  have h4 := ae_ae_of_ae_prod
    (((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm _).quasiMeasurePreserving.ae h3)
  filter_upwards [h4, nz] with η h5 hη
  have h6 : ∀ g : G 𝕜 (m + 1), g.val 0 = η → ⟪F₀ ξ, τ (s⁻¹ * g) (F η)⟫_ℂ = 0 := by
    intro g hg
    by_contra hne
    have c : Continuous fun g : G 𝕜 (m + 1) => ⟪F₀ ξ, τ (s⁻¹ * g) (F η)⟫_ℂ :=
      continuous_const.inner ((hτ _).comp (continuous_const.mul continuous_id))
    have op := (isOpenEmbedding_eG.isOpenMap _ (isOpen_ne_fun c (continuous_const (y := (0 : ℂ))))).preimage
      (f := fun r : Fin m → Fin (m + 1) → 𝕜 => (Fin.cons η r : Fin (m + 1) → Fin (m + 1) → 𝕜)) (by fun_prop)
    refine op.measure_ne_zero (Measure.pi fun _ => μ) ⟨Fin.tail (eG g), g, hne, ?_⟩ (measure_mono_null ?_ h5)
    · rw [← hg]; exact (Fin.cons_self_tail _).symm
    · rintro r ⟨g', h1, h2⟩ k
      refine h1 ?_
      simpa using k g' (by simpa [Fin.consEquiv] using h2)
  obtain ⟨s', hs'⟩ := ex_row hη
  rcases irr ((τ (s⁻¹ * t)).symm (F₀ ξ)) (τ (t⁻¹ * s') (F η)) fun p hp => by
    have := h6 (t * p * t⁻¹ * s') (by rw [row_mul, row_mul, row_mul, ht, hp, ← ht, o, o', hs'])
    rw [← (τ (s⁻¹ * t)).inner_map_map, LinearIsometryEquiv.apply_symm_apply, ← this,
      show s⁻¹ * (t * p * t⁻¹ * s') = s⁻¹ * t * (p * (t⁻¹ * s')) by group, map_mul τ _ (p * _), map_mul τ p]
    rfl with k | k
  · simpa using k
  · exact absurd (by simpa using k) x0
theorem meas_part (τ : G 𝕜 m →* (H ≃ₗᵢ[ℂ] H)) (hτ : ∀ u, Continuous fun g => τ g u) (e : Fin m → 𝕜) (he : e ≠ 0 ∨ m = 0)
    (irr : ∀ u₀ u : H, (∀ p : G 𝕜 m, e ᵥ* p.val = e → ⟪u₀, τ p u⟫_ℂ = 0) → u = 0 ∨ u₀ = 0)
    (μ : Measure (Fin m → 𝕜)) [μ.IsAddHaarMeasure] {F₀ F : (Fin m → 𝕜) → H} (m0 : StronglyMeasurable F₀)
    (m1 : StronglyMeasurable F) (h : ∀ g : G 𝕜 m, ∀ᵐ ξ ∂μ, ⟪F₀ ξ, τ g (F (ξ ᵥ* g.val))⟫_ℂ = 0) :
    F =ᵐ[μ] 0 ∨ F₀ =ᵐ[μ] 0 := by
  cases m with
  | zero =>
    have : ∀ a b : Fin 0 → 𝕜, a = b := fun a b => Subsingleton.elim a b
    refine (irr (F₀ 0) (F 0) fun p _ => ?_).imp (fun k => ae_of_all _ fun x => this 0 x ▸ k)
      fun k => ae_of_all _ fun x => this 0 x ▸ k
    obtain ⟨ξ, hξ⟩ := (h p).exists
    rwa [this (ξ ᵥ* _) 0, this ξ 0] at hξ
  | succ m => exact meas_succ τ hτ e he irr μ m0 m1 h
end LocalHarmonicAnalysis.LinearMapModulus
end
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Matrix FourierTransform
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.LinearMapModulus
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}
abbrev EuclideanCoordinateSpace₂ (𝕜 : Type) [RCLike 𝕜] (m : ℕ) := PiLp 2 fun _ : Fin m => 𝕜
def eV : EuclideanCoordinateSpace₂ 𝕜 m ≃L[ℝ] (Fin m → 𝕜) := PiLp.continuousLinearEquiv 2 ℝ _
def mv (g : G 𝕜 m) : (Fin m → 𝕜) ≃L[ℝ] (Fin m → 𝕜) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => g.val *ᵥ x
    invFun := fun x => (g⁻¹).val *ᵥ x
    map_add' := fun x y => mulVec_add _ _ _
    map_smul' := fun c x => mulVec_smul _ _ _
    left_inv := fun x => by simp [mulVec_mulVec]
    right_inv := fun x => by simp [mulVec_mulVec] }
theorem mv_apply (g : G 𝕜 m) (x) : mv g x = g.val *ᵥ x := rfl
theorem inner_eV (x y : EuclideanCoordinateSpace₂ 𝕜 m) : ⟪x, y⟫_ℝ = RCLike.re (star (eV y) ⬝ᵥ eV x) := by
  rw [real_inner_comm, PiLp.inner_apply, dotProduct, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show RCLike.re (inner 𝕜 (y i) (x i)) = _
  simp [eV, mul_comm]
def transposeInverseHom₂ : G 𝕜 m →* G 𝕜 m where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp)
theorem continuous_transposeInverseHom : Continuous (transposeInverseHom₂ : G 𝕜 m → G 𝕜 m) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
end LocalHarmonicAnalysis.LinearMapModulus
namespace LocalHarmonicAnalysis.Lr
open LocalHarmonicAnalysis.LinearMapModulus
variable {𝕜 : Type} [RCLike 𝕜]
theorem mackeyCol : MackeyCol 𝕜 := by
  intro m H _ _ _ τ hτ e he irr μ hμ F₀ F m0 m1 h
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let _ : MeasurableSpace (EuclideanCoordinateSpace₂ 𝕜 m) := borel _
  have : BorelSpace (EuclideanCoordinateSpace₂ 𝕜 m) := ⟨rfl⟩
  let E : EuclideanCoordinateSpace₂ 𝕜 m ≃ᵐ (Fin m → 𝕜) := eV.toHomeomorph.toMeasurableEquiv
  have hv : IsAddHaarMeasure (Measure.map E (volume : Measure (EuclideanCoordinateSpace₂ 𝕜 m))) :=
    (eV : EuclideanCoordinateSpace₂ 𝕜 m ≃L[ℝ] (Fin m → 𝕜)).isAddHaarMeasure_map volume
  obtain ⟨c, c0, hc⟩ : ∃ c : NNReal, c ≠ 0 ∧ Measure.map E volume = c • μ :=
    ⟨_, (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', isAddLeftInvariant_eq_smul _ _⟩
  have mL : ∀ {F : (Fin m → 𝕜) → H}, MemLp F 2 μ → MemLp (fun x => F (E x)) 2 volume := fun k =>
    MemLp.comp_of_map (f := E) (hc ▸ k.smul_measure ENNReal.coe_ne_top) E.measurable.aemeasurable
  have fin : ∀ {F : (Fin m → 𝕜) → H} (k : MemLp F 2 μ), (𝓕 ((mL k).toLp _) : Lp H 2 (volume : Measure (EuclideanCoordinateSpace₂ 𝕜 m))) =ᵐ[volume] 0 →
      F =ᵐ[μ] 0 := fun {F} k z => by
    have z1 := Lp.norm_fourier_eq ((mL k).toLp _)
    rw [Lp.eq_zero_iff_ae_eq_zero.2 z, norm_zero, eq_comm, norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero] at z1
    have z2 : ∀ᵐ x ∂(Measure.map E volume), F x = 0 := E.measurableEmbedding.ae_map_iff.2 ((mL k).coeFn_toLp.symm.trans z1)
    rw [hc] at z2
    exact (ae_smul_measure_iff c0).1 z2
  let S : (Fin m → 𝕜) ≃L[ℝ] EuclideanCoordinateSpace₂ 𝕜 m := (starL' ℝ).trans eV.symm
  have hS : IsAddHaarMeasure (Measure.map S μ) := S.isAddHaarMeasure_map _
  have q : QuasiMeasurePreserving S μ volume := ⟨S.continuous.measurable, absolutelyContinuous_isAddHaarMeasure _ _⟩
  have q' : QuasiMeasurePreserving S.symm volume μ :=
    ⟨S.symm.continuous.measurable, have := S.symm.isAddHaarMeasure_map volume; absolutelyContinuous_isAddHaarMeasure _ _⟩
  have key := meas_part τ hτ e he irr μ
    ((Lp.stronglyMeasurable (𝓕 ((mL m0).toLp _) : Lp H 2 (volume : Measure (EuclideanCoordinateSpace₂ 𝕜 m)))).comp_measurable q.1)
    ((Lp.stronglyMeasurable (𝓕 ((mL m1).toLp _) : Lp H 2 (volume : Measure (EuclideanCoordinateSpace₂ 𝕜 m)))).comp_measurable q.1) fun g => ?_
  · refine key.imp (fun k => fin m1 ?_) fun k => fin m0 ?_ <;>
    exact (q'.ae k).mono fun x hx => by simpa using hx
  let A : EuclideanCoordinateSpace₂ 𝕜 m ≃L[ℝ] EuclideanCoordinateSpace₂ 𝕜 m := (eV.trans (mv g⁻¹)).trans eV.symm
  let B : EuclideanCoordinateSpace₂ 𝕜 m ≃L[ℝ] EuclideanCoordinateSpace₂ 𝕜 m := (S.symm.trans (mv (transposeInverseHom₂ g⁻¹))).trans S
  have hB : ∀ ξ, B (S ξ) = S (ξ ᵥ* g.val) := fun ξ => by
    simp only [B, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply, mv_apply]
    congr 1; exact mulVec_transpose _ _
  have hs : ∀ ξ, star (eV (S ξ)) = ξ := fun ξ => by simp [S]
  have := ae_orth ((mL m0).toLp _) ((mL m1).toLp _) A B (fun x ξ => ?_) (τ g).toContinuousLinearEquiv fun v => ?_
  · refine (q.ae this).mono fun ξ k => ?_
    rw [hB] at k; exact k
  · obtain ⟨ξ, rfl⟩ := S.surjective ξ
    rw [hB, inner_eV, inner_eV, hs, hs]
    simp only [A, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply, mv_apply]
    rw [← dotProduct_mulVec, mulVec_mulVec]; simp
  · have qa : QuasiMeasurePreserving (fun x => A (x + v)) volume volume :=
      (LinearMap.quasiMeasurePreserving _ (A : EuclideanCoordinateSpace₂ 𝕜 m →ₗ[ℝ] EuclideanCoordinateSpace₂ 𝕜 m) (det_ne A)).comp
        (measurePreserving_add_right volume v).quasiMeasurePreserving
    rw [integral_congr_ae (g := fun x => ⟪F₀ (E x), τ g (F ((g⁻¹).val *ᵥ (E x + E v)))⟫_ℂ),
      ← integral_map_equiv E fun X => ⟪F₀ X, τ g (F ((g⁻¹).val *ᵥ (X + E v)))⟫_ℂ, hc, integral_smul_nnreal_measure, h, smul_zero]
    filter_upwards [(mL m0).coeFn_toLp, qa.ae (mL m1).coeFn_toLp] with x h0 h1
    rw [h0, h1]; rfl
theorem mackeyRow : MackeyRow 𝕜 := by
  intro m H _ _ _ τ hτ e he irr μ hμ F₀ F m0 m1 h
  refine mackeyCol m H (τ.comp transposeInverseHom₂) (fun u => (hτ u).comp continuous_transposeInverseHom) e he (fun u₀ u k => irr u₀ u fun p hp => ?_)
    μ hμ F₀ F m0 m1 fun Y g => ?_
  · refine k (transposeInverseHom₂ p) ?_
    show e ᵥ* (p⁻¹).valᵀ = e
    rw [vecMul_transpose]
    conv_lhs => rw [← hp]
    rw [mulVec_mulVec]; simp
  · rw [← h Y (transposeInverseHom₂ g)]
    simp only [← vecMul_transpose]; rfl
end LocalHarmonicAnalysis.Lr
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.I
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ}
def ContinuousEquivariantFunctions (χ : Fin n → 𝕜 → ℂ) : Submodule ℂ (G 𝕜 n → ℂ) where
  carrier := {f | Continuous f ∧ Eqv χ f}
  zero_mem' := ⟨continuous_const, fun _ _ _ => by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun p x h => by simp only [Pi.add_apply, a.2 p x h, b.2 p x h, mul_add]⟩
  smul_mem' c f a := ⟨a.1.const_smul c, fun p x h => by simp only [Pi.smul_apply, a.2 p x h, smul_eq_mul]; ring⟩
def rightTranslationCE (g : G 𝕜 n) : ContinuousEquivariantFunctions χ →ₗ[ℂ] ContinuousEquivariantFunctions χ where
  toFun f := ⟨fun x => f.1 (x * g), f.2.1.comp (continuous_mul_const g), fun b x h => by simp only [mul_assoc, f.2.2 b _ h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rC (g : G 𝕜 n) : ContinuousEquivariantFunctions χ ≃ₗ[ℂ] ContinuousEquivariantFunctions χ := .ofLinearMap (rightTranslationCE g) (rightTranslationCE g⁻¹) (by ext f x; simp [rightTranslationCE]) (by ext f x; simp [rightTranslationCE])
def Un (χ : Fin n → 𝕜 → ℂ) : Prop := (∀ a, χ a 1 = 1) ∧ ∀ a x, x ≠ 0 → ‖χ a x‖ = 1
theorem eqd (h : Un χ) (f₀ f : ContinuousEquivariantFunctions χ) : EqD fun x => conj (f₀.1 x) * f.1 x := fun b g hb => by
  simp only [f₀.2.2 b g hb, f.2.2 b g hb, map_mul]
  rw [mul_mul_mul_comm, cB, map_prod, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun a _ => ?_
  have p := norm_pos_iff.2 (tri_ne hb a)
  rw [Complex.conj_mul', norm_mul, h.2 _ _ (tri_ne hb a), one_mul, Complex.norm_cpow_eq_rpow_re_of_pos p,
    Complex.ofReal_cpow p.le, sq, ← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]
  congr 1
  rw [← L.rho_c a]; simp; ring
structure Md (χ : Fin n → 𝕜 → ℂ) (π : UnitaryContinuousRep (G 𝕜 n)) (e : ContinuousEquivariantFunctions χ →ₗ[ℂ] π.E) : Prop where
  den : DenseRange e
  inj : Function.Injective e
  inn : ∀ f₀ f : ContinuousEquivariantFunctions χ, ⟪e f₀, e f⟫_ℂ = ∫ k : MaximalCompactGL 𝕜 n, conj (f₀.1 k) * f.1 k ∂hm _
  eqv : ∀ g f, π.ρ g (e f) = e (rC g f)
  ct : ∀ (X : Type) [TopologicalSpace X] (F : X → ContinuousEquivariantFunctions χ), Continuous (fun p : X × G 𝕜 n => (F p.1).1 p.2) →
    Continuous fun x => e (F x)
theorem cont_den {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : X → E ≃ₗᵢ[ℂ] E) : IsClosed {u | Continuous fun g => τ g u} := by
  refine isClosed_of_closure_subset fun u hu => continuous_of_uniform_approx_of_continuous fun s hs => ?_
  obtain ⟨ε, h0, h⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨v, hv, d⟩ := Metric.mem_closure_iff.1 hu ε h0
  exact ⟨_, hv, fun g => h (by rwa [LinearIsometryEquiv.dist_map])⟩
theorem exists_isPrincipalSeriesModel (h : Un χ) : ∃ π e, Md χ π e := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  let rs : ContinuousEquivariantFunctions χ →ₗ[ℂ] C(MaximalCompactGL 𝕜 n, ℂ) :=
    { toFun := fun f => ⟨fun k => f.1 k, f.2.1.comp continuous_subtype_val⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let e0 := (ContinuousMap.toLp (E := ℂ) 2 (hm (MaximalCompactGL 𝕜 n)) ℂ).toLinearMap ∘ₗ rs
  let W := (LinearMap.range e0).topologicalClosure
  let e : ContinuousEquivariantFunctions χ →ₗ[ℂ] W := e0.codRestrict W fun f => Submodule.le_topologicalClosure _ ⟨f, rfl⟩
  have den : DenseRange e := fun x => by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]; exact x.2
  have inn : ∀ f₀ f : ContinuousEquivariantFunctions χ, ⟪e f₀, e f⟫_ℂ = ∫ k : MaximalCompactGL 𝕜 n, conj (f₀.1 k) * f.1 k ∂hm _ := fun f₀ f =>
    (ContinuousMap.inner_toLp _ (rs f₀) (rs f)).trans (integral_congr_ae (.of_forall fun k => mul_comm _ _))
  have nm : ∀ g f, ‖e (rC g f)‖ = ‖e f‖ := fun g f => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inn, inn]
    exact congrArg (fun z : ℂ => √(RCLike.re z)) (inv n _ ((Complex.continuous_conj.comp f.2.1).mul f.2.1) (eqd h f f) g)
  let τ0 := fun g => (rC g).extendOfIsometry e e den den (nm g)
  have t0 : ∀ g f, τ0 g (e f) = e (rC g f) := fun g f => LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _
  have ct : ∀ (X : Type) [TopologicalSpace X] (F : X → ContinuousEquivariantFunctions χ), Continuous (fun p : X × G 𝕜 n => (F p.1).1 p.2) →
      Continuous fun x => e (F x) := fun X _ F hF => Continuous.subtype_mk
    ((ContinuousMap.toLp (E := ℂ) 2 (hm (MaximalCompactGL 𝕜 n)) ℂ).continuous.comp (ContinuousMap.continuous_of_continuous_uncurry
      (fun x => rs (F x)) (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))) _
  let τ : G 𝕜 n →* (W ≃ₗᵢ[ℂ] W) := MonoidHom.mk' τ0 fun a b => LinearIsometryEquiv.ext fun x =>
    den.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => by
      show _ = τ0 a (τ0 b _)
      rw [t0, t0, t0]; congr 1; ext x; simp [rC, rightTranslationCE, mul_assoc]
  refine ⟨{ E := W, ρ := τ, cont := fun x => den.induction_on x (cont_den τ0) fun f => ?_ }, e, den,
    (injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (funext fun g => ?_), inn, t0, ct⟩
  · exact (ct _ (fun g => rC g f) (f.2.1.comp (continuous_snd.mul continuous_fst))).congr fun g => (t0 g f).symm
  · obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    have : rs f = 0 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (hm (MaximalCompactGL 𝕜 n))
      ((congrArg Subtype.val z).trans (map_zero _).symm)
    rw [f.2.2 b k hb, show f.1 k = 0 from DFunLike.congr_fun this ⟨k, hk⟩, mul_zero]; rfl
theorem cl_ae {V E : Type} [MeasurableSpace V] {μ : Measure V} [NormedAddCommGroup E] {A : V → V}
    (hA : Measure.QuasiMeasurePreserving A μ μ) {T : E → E} (hT : Continuous T) :
    IsClosed {p : Lp E 2 μ × Lp E 2 μ | ∀ᵐ X ∂μ, p.1 X = T (p.2 (A X))} := by
  refine IsSeqClosed.isClosed fun s p hs hp => ?_
  obtain ⟨a, ha, h1⟩ := (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto p).comp hp)).exists_seq_tendsto_ae
  obtain ⟨b, hb, h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_snd.tendsto p).comp hp).comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h1, hA.ae h2, ae_all_iff.2 hs] with X c1 c2 c3
  exact tendsto_nhds_unique (c1.comp hb.tendsto_atTop) (((hT.tendsto _).comp c2).congr fun i => (c3 _).symm)
end LocalHarmonicAnalysis.Lr.I
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.I
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath L
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin (n + 1) → 𝕜 → ℂ}
def ix (n : ℕ) : LowerLeftBlockIndex (n + 1) n ≃ Fin n where
  toFun p := ⟨p.1.2, p.2.1⟩
  invFun b := ⟨(Fin.last n, b.castSucc), b.2, le_rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Fin.ext (by have := p.1.1.2; have := p.2.2; simp; omega)) rfl)
  right_inv _ := rfl
def ps (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : (Fin n → 𝕜) ≃L[𝕜] (LowerLeftBlockIndex (n + 1) n → 𝕜) :=
  (LinearEquiv.funCongrLeft 𝕜 𝕜 (ix n)).toContinuousLinearEquiv
def nr (X : Fin n → 𝕜) : G 𝕜 (n + 1) := nb n (ps 𝕜 n X)
theorem nr_cont : Continuous (nr (𝕜 := 𝕜) (n := n)) := continuous_nb.comp (ps 𝕜 n).continuous
def lb (A : Matrix (Fin n) (Fin n) 𝕜) (X : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 (replicateRow (Fin 1) X) 1)
theorem lb_mul (A B : Matrix (Fin n) (Fin n) 𝕜) (X Y) : lb A X * lb B Y = lb (A * B) (X ᵥ* B + Y) := by
  simp [lb, submatrix_mul_equiv, fromBlocks_multiply, replicateRow_add, replicateRow_vecMul]
theorem emb_lb (g : G 𝕜 n) : (emb 1 g).val = lb g.val 0 := by
  show bm _ _ = _; simp [bm, lb]
theorem nr_lb (X : Fin n → 𝕜) : (nr X).val = lb 1 X := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  show (1 + nM n (ps 𝕜 n X) : Matrix _ _ 𝕜) _ _ = _
  rcases a with a | a <;> rcases b with b | b <;> simp [lb, nM, one_apply, Fin.ext_iff, ps, ix] <;> omega
theorem nr_alg (h g : G 𝕜 n) (X Y) : emb 1 h * nr X * (nr Y * emb 1 g) = emb 1 (h * g) * nr ((X + Y) ᵥ* g.val) :=
  Units.ext (by simp [emb_lb, nr_lb, lb_mul, add_vecMul])
def el (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (a : Fin n) : 𝕜 := if a.val + 1 = n then 1 else 0
theorem lowerBlock_mulVec_lastVector (A : Matrix (Fin n) (Fin n) 𝕜) (X) : lb A X *ᵥ el 𝕜 (n + 1) = el 𝕜 (n + 1) := by
  have : el 𝕜 (n + 1) = Pi.single (finSumFinEquiv (.inr 0 : Fin n ⊕ Fin 1)) 1 := funext fun a => by
    simp [el, Pi.single_apply, Fin.ext_iff]
  rw [this, mulVec_single_one]
  ext a
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  rcases a with a | a <;> simp [lb, Pi.single_apply, Fin.ext_iff, -Fin.natAdd_eq_addNat]
  · omega
  · rw [Subsingleton.elim a 0, one_apply_eq]
def rr (h : Un χ) (X : Fin n → 𝕜) : ContinuousEquivariantFunctions χ →ₗ[ℂ] ContinuousEquivariantFunctions fun a : Fin n => χ (Fin.castAdd 1 a) where
  toFun f := ⟨fun g => nuCpow (-((1 : ℕ) / 2 : ℂ)) g * f.1 (emb 1 g * nr X),
    (continuous_of_smoothG₄ (smoothG_nuCpow _)).mul (f.2.1.comp (emb_cont.mul continuous_const)), fun b g hb => by
      simp only [map_mul, mul_assoc (emb 1 b)]
      rw [f.2.2 _ _ (emb_tri hb), ← nus_mul_cB_emb h.1 hb]; ring⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)
theorem rr_rC_nr_mul_emb (h : Un χ) (X Y) (g : G 𝕜 n) (f : ContinuousEquivariantFunctions χ) : rr h X (rC (nr Y * emb 1 g) f) =
    nuCpow ((1 : ℕ) / 2 : ℂ) g • rC g (rr h ((X + Y) ᵥ* g.val) f) := Subtype.ext (funext fun x => by
  show _ * f.1 (_ * _) = _ * (_ * f.1 _)
  rw [nr_alg, map_mul (nuCpow _)]
  linear_combination (-nuCpow (-((1 : ℕ) / 2 : ℂ)) x * f.1 (emb 1 (x * g) * nr ((X + Y) ᵥ* g.val))) * nuCpow_neg_mul ((1 : ℕ) / 2 : ℂ) g)
def kH (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : MaximalCompactInterLevi 𝕜 (n + 1) n →* MaximalCompactGL 𝕜 n :=
  MonoidHom.mk' (fun k => ⟨kap (l := 1) k, mem_unitaryMaximalCompact.2 (tl_conjTranspose_mul_self k.2)⟩) fun a b => Subtype.ext (Units.ext (by
    have := val_eq_bm_of_mem_KM (l := 1) (a * b).2
    rw [Subgroup.coe_mul, Units.val_mul, val_eq_bm_of_mem_KM (l := 1) a.2, val_eq_bm_of_mem_KM (l := 1) b.2, blockDiagMatrix_mul₂] at this
    exact (left_eq_of_bm_eq this).symm))
theorem embed_mem_maximalCompactInterLevi {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : emb 1 k ∈ MaximalCompactInterLevi 𝕜 (n + 1) n := ⟨mem_unitaryMaximalCompact.2 (by
    show (bm _ _)ᴴ * bm _ _ = 1
    rw [conjTranspose_bm, blockDiagMatrix_mul₂, mem_unitaryMaximalCompact.1 hk]; simp [blockDiagMatrix_one]), fun a b h1 h2 => by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  show bm _ _ _ _ = 0
  rcases a with a | a <;> rcases b with b | b <;> simp [bm] <;> simp at h1 h2 <;> omega⟩
theorem integral_maximalCompactInterLevi_eq {F : G 𝕜 (n + 1) → ℂ} (c : Continuous F) (e : EqD F) (x) :
    ∫ k : MaximalCompactInterLevi 𝕜 (n + 1) n, F (k * x) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, F (emb 1 k * x) ∂hm _ := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := hm_isHaarMeasure (MaximalCompactInterLevi 𝕜 (n + 1) n)
  have := isProbabilityMeasure_hm (MaximalCompactInterLevi 𝕜 (n + 1) n)
  have mp := (kH 𝕜 n).measurePreserving (μ := hm _) (ν := hm _) (kap_cont.subtype_mk _) (fun k => ⟨⟨_, embed_mem_maximalCompactInterLevi k.2⟩,
    Subtype.ext (Units.ext (left_eq_of_bm_eq (val_eq_bm_of_mem_KM (l := 1) (embed_mem_maximalCompactInterLevi k.2))).symm)⟩) (by simp)
  have ec := emb_cont (𝕜 := 𝕜) (j := n) (l := 1)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun k => ?_)
  have m : k.1 * (emb 1 (kH 𝕜 n k).1)⁻¹ ∈ MaximalCompactGL 𝕜 (n + 1) := mul_mem k.2.1 (inv_mem (embed_mem_maximalCompactInterLevi (kH 𝕜 n k).2).1)
  have t : (k.1 * (emb 1 (kH 𝕜 n k).1)⁻¹).val.BlockTriangular id := by
    rw [← map_inv]
    show (k.1.val * bm (tl (l := 1) k.1)ᴴ 1).BlockTriangular id
    rw [val_eq_bm_of_mem_KM (l := 1) k.2, blockDiagMatrix_mul₂]
    erw [mul_eq_one_comm.1 (tl_conjTranspose_mul_self (l := 1) k.2)]
    intro a b h
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rcases a with a | a <;> rcases b with b | b <;> simp [bm]
    · exact one_apply_ne (by rintro rfl; exact lt_irrefl _ h)
    · exact absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl _)
  have := e _ (emb 1 (kH 𝕜 n k).1 * x) t
  rw [mul_assoc, inv_mul_cancel_left, prod_eq_one fun a _ => ?_, one_mul] at this
  · exact this
  generalize k.1 * (emb 1 (kH 𝕜 n k).1)⁻¹ = u at m t
  have q := (tri_inv t).2 a
  rw [inv_val m, conjTranspose_apply] at q
  have p := norm_pos_iff.2 (tri_ne t a)
  have q := congrArg norm q
  rw [norm_star, norm_inv] at q
  rw [show ‖u.val a a‖ = 1 by field_simp at q; nlinarith]; simp
end LocalHarmonicAnalysis.Lr.I
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.I
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath L
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin (n + 1) → 𝕜 → ℂ}
theorem pairing (h : Un χ) {π e π' e'} (M : Md χ π e) (M' : Md (fun a : Fin n => χ (Fin.castAdd 1 a)) π' e')
    (μ : Measure (Fin n → 𝕜)) [μ.IsAddHaarMeasure] : ∃ c : ℝ, 0 < c ∧ ∀ f₀ f : ContinuousEquivariantFunctions χ,
      Integrable (fun X => ⟪e' (rr h X f₀), e' (rr h X f)⟫_ℂ) μ ∧
      ⟪e f₀, e f⟫_ℂ = c * ∫ X, ⟪e' (rr h X f₀), e' (rr h X f)⟫_ℂ ∂μ := by
  obtain ⟨c, c0, hc⟩ := big (𝕜 := 𝕜) (n + 1) n (μ.map (ps 𝕜 n)) inferInstance
  refine ⟨c, c0, fun f₀ f => ?_⟩
  have ct : Continuous fun x => conj (f₀.1 x) * f.1 x := (Complex.continuous_conj.comp f₀.2.1).mul f.2.1
  obtain ⟨i, q⟩ := hc _ ct (eqd h f₀ f)
  have := isProbabilityMeasure_hm (MaximalCompactInterLevi 𝕜 (n + 1) n)
  have k : ∀ X, ⟪e' (rr h X f₀), e' (rr h X f)⟫_ℂ =
      ∫ k : MaximalCompactInterLevi 𝕜 (n + 1) n, conj (f₀.1 (k * nb n (ps 𝕜 n X))) * f.1 (k * nb n (ps 𝕜 n X)) ∂hm _ := fun X => by
    rw [M'.inn, integral_maximalCompactInterLevi_eq ct (eqd h f₀ f)]
    refine integral_congr_ae (.of_forall fun k => ?_)
    show conj (nuCpow _ _ * _) * (nuCpow _ _ * _) = _
    rw [detNormPow_eq_one_of_mem_maximalCompact _ k.2, one_mul, one_mul]; rfl
  simp only [k]
  have me := (ps 𝕜 n).toHomeomorph.measurableEmbedding
  exact ⟨me.integrable_map_iff.1 i.integral_prod_left, (M.inn _ _).trans (q.trans (congrArg _ (me.integral_map _)))⟩
theorem quasiMeasurePreserving_add_vecMul (μ : Measure (Fin n → 𝕜)) [μ.IsAddHaarMeasure] (Y) (g : G 𝕜 n) :
    Measure.QuasiMeasurePreserving (fun X => (X + Y) ᵥ* g.val) μ μ := by
  let A := (LinearEquiv.ofLinearMap (vecMulLinear g.val) (vecMulLinear (g⁻¹).val)
    (LinearMap.ext fun x => by simp) (LinearMap.ext fun x => by simp)).toContinuousLinearEquiv
  exact Measure.QuasiMeasurePreserving.comp (g := A) ⟨A.continuous.measurable,
    Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩ (measurePreserving_add_right μ Y).quasiMeasurePreserving
def Irr (π : UnitaryContinuousRep (G 𝕜 n)) : Prop := ∀ u₀ u : π.E, (∀ p : G 𝕜 n, p.val *ᵥ el 𝕜 n = el 𝕜 n → ⟪u₀, π.ρ p u⟫_ℂ = 0) →
  u = 0 ∨ u₀ = 0
theorem step (hM : MackeyRow 𝕜) (h : Un χ) {π e π' e'} (M : Md χ π e)
    (M' : Md (fun a : Fin n => χ (Fin.castAdd 1 a)) π' e') (I : Irr π') : Irr π := by
  let μ : Measure (Fin n → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := pairing h M M' μ
  have ec := emb_cont (𝕜 := 𝕜) (j := n) (l := 1)
  have nc := nr_cont (𝕜 := 𝕜) (n := n)
  have ml : ∀ f : ContinuousEquivariantFunctions χ, MemLp (fun X => e' (rr h X f)) 2 μ := fun f => (memLp_two_iff_integrable_sq_norm
    (M'.ct _ _ (((continuous_of_smoothG₄ (smoothG_nuCpow _)).comp continuous_snd).mul (f.2.1.comp (by fun_prop)))).aestronglyMeasurable).2
      ((hc f f).1.norm.congr (.of_forall fun X => by simp [inner_self_eq_norm_sq_to_K]))
  let J0 : ContinuousEquivariantFunctions χ →ₗ[ℂ] Lp π'.E 2 μ :=
    { toFun := fun f => (ml f).toLp _
      map_add' := fun a b => by rw [← MemLp.toLp_add]; congr 1; funext X; simp
      map_smul' := fun a b => by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; congr 1; funext X; simp }
  have j0 : ∀ f, J0 f =ᵐ[μ] fun X => e' (rr h X f) := fun f => (ml f).coeFn_toLp
  have ip : ∀ a b, ⟪e a, e b⟫_ℂ = c * ⟪J0 a, J0 b⟫_ℂ := fun a b => by
    rw [(hc a b).2, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [j0 a, j0 b] with X p q
    rw [p, q]
  have bd : ∃ C, ∀ x, ‖J0 x‖ ≤ C * ‖e x‖ := ⟨(√c)⁻¹, fun x => by
    have := congrArg norm (ip x x)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg c0.le,
      norm_algebraMap', norm_norm] at this
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 c0), ← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero,
      mul_pow, Real.sq_sqrt c0.le, this]⟩
  let J := J0.extendOfNorm e
  have je : ∀ f, J (e f) = J0 f := LinearMap.extendOfNorm_eq M.den bd
  have ip' : ∀ x y, ⟪x, y⟫_ℂ = c * ⟪J x, J y⟫_ℂ := fun x y =>
    M.den.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => by rw [je, je, ip]) x y
  have ji : ∀ x, J x =ᵐ[μ] 0 → x = 0 := fun x z => inner_self_eq_zero.1 (by
    rw [ip' x x, show J x = 0 from Lp.eq_zero_iff_ae_eq_zero.2 z, inner_zero_left, mul_zero])
  have eq : ∀ Y (g : G 𝕜 n) y, ∀ᵐ X ∂μ, J (π.ρ (nr Y * emb 1 g) y) X =
      nuCpow ((1 : ℕ) / 2 : ℂ) g • π'.ρ g (J y ((X + Y) ᵥ* g.val)) := fun Y g y => by
    refine M.den.induction_on y ((cl_ae (quasiMeasurePreserving_add_vecMul μ Y g) (T := fun v => nuCpow ((1 : ℕ) / 2 : ℂ) g • π'.ρ g v)
      (by fun_prop)).preimage (f := fun y => (J (π.ρ (nr Y * emb 1 g) y), J y)) (by fun_prop)) fun f => ?_
    rw [M.eqv, je, je]
    filter_upwards [j0 (rC (nr Y * emb 1 g) f), (quasiMeasurePreserving_add_vecMul μ Y g).ae (j0 f)] with X p q
    rw [p, q, rr_rC_nr_mul_emb, map_smul, M'.eqv]
  intro u₀ u H
  refine (hM n _ π'.ρ π'.cont (el 𝕜 n) ?_ I μ inferInstance _ _ (Lp.memLp (J u₀)) (Lp.memLp (J u)) fun Y g => ?_).imp
    (ji _) (ji _)
  · rcases n with _ | n
    · exact .inr rfl
    · exact .inl fun z => by simpa [el] using congrFun z (Fin.last n)
  have := H (nr Y * emb 1 g) (by rw [Units.val_mul, nr_lb, emb_lb, lb_mul, lowerBlock_mulVec_lastVector])
  rw [ip', L2.inner_def, integral_congr_ae ((eq Y g u).mono fun X q => by
    show _ = nuCpow ((1 : ℕ) / 2 : ℂ) g * ⟪J u₀ X, π'.ρ g (J u ((X + Y) ᵥ* g.val))⟫_ℂ
    rw [q, inner_smul_right]), integral_const_mul] at this
  simpa [c0.ne', nuCpow_ne_zero] using this
theorem base {χ : Fin 0 → 𝕜 → ℂ} {π e} (M : Md χ π e) : Irr π := fun u₀ u H => by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 0)
  have s : ∀ k : G 𝕜 0, k = 1 := fun k => Units.ext (Subsingleton.elim _ _)
  have : ⟪u₀, u⟫_ℂ * ⟪u, u₀⟫_ℂ = ⟪u, u⟫_ℂ * ⟪u₀, u₀⟫_ℂ := M.den.induction_on₂
    (p := fun x y => ⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ = ⟪y, y⟫_ℂ * ⟪x, x⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by
      have k : ∀ a b : ContinuousEquivariantFunctions χ, ⟪e a, e b⟫_ℂ = conj (a.1 1) * b.1 1 := fun a b => by
        rw [M.inn, integral_congr_ae (.of_forall fun k : MaximalCompactGL 𝕜 0 => by rw [s k])]; simp
      simp only [k]; ring) u₀ u
  have h := H 1 (by simp)
  rw [π.one] at h
  simpa [h] using this
theorem irr (hM : MackeyRow 𝕜) : ∀ (n : ℕ) (χ : Fin n → 𝕜 → ℂ), Un χ → ∀ π e, Md χ π e → Irr π
  | 0, _, _, _, _, M => base M
  | n + 1, χ, h, _, _, M =>
    have h' : Un fun a : Fin n => χ (Fin.castAdd 1 a) := ⟨fun _ => h.1 _, fun _ => h.2 _⟩
    let ⟨π', e', M'⟩ := exists_isPrincipalSeriesModel h'
    step hM h M M' (irr hM n _ h' π' e' M')
theorem gn (hM : MackeyRow 𝕜) {χ : Fin n → 𝕜 → ℂ} (h : Un χ) (f₀ f : ContinuousEquivariantFunctions χ) (z : pr f₀.1 f.1 = 0) :
    f₀.1 = 0 ∨ f.1 = 0 := by
  obtain ⟨π, e, M⟩ := exists_isPrincipalSeriesModel h
  refine (irr hM n χ h π e M (e f₀) (e f) fun p _ => ?_).symm.imp
    (fun z => congrArg Subtype.val (M.inj (z.trans (map_zero e).symm)))
    fun z => congrArg Subtype.val (M.inj (z.trans (map_zero e).symm))
  rw [M.eqv, M.inn]; exact congrFun z p
end LocalHarmonicAnalysis.Lr.I
namespace LocalHarmonicAnalysis.Lr
theorem irreducible_complex_of_mackeyRow (hM : MackeyRow ℂ) : UnitaryPrincipalSeriesIrreducible := fun _ _ q u f₀ f a b c d =>
  I.gn hM ⟨fun i => (q i).one, u⟩ ⟨f₀, a, c⟩ ⟨f, b, d⟩
end LocalHarmonicAnalysis.Lr
end
end
