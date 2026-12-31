import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Petersson

open Filter Complex CongruenceSubgroup MeasureTheory ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ENNReal

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Mean

theorem vol_lt : volume fd < ⊤ := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ (-2 : ℝ)) (Set.Icc (-1) 1 ×ˢ Set.Ioi (1 / 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod (f := fun _ => (1 : ℝ)) (integrable_const _) (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
  have h2 := (volume_preserving_equiv_real_prod.integrableOn_comp_preimage measurableEquivRealProd.measurableEmbedding).2 h1
  have h3 := (h2.mono_set (s := (↑) '' fd) (by
    rintro _ ⟨z, hz, rfl⟩
    have := three_le_four_mul_im_sq_of_mem_fd hz
    have h := abs_le.1 hz.2
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> nlinarith [z.im_pos])).2
  rw [volume_eq_lintegral]
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h3
  rw [enorm_eq_nnnorm]
  congr 1; ext
  simp [Real.rpow_neg_ofNat]

instance instIsFiniteMeasureUpperHalfPlaneRestrictVolumeFd : IsFiniteMeasure (volume.restrict fd) := isFiniteMeasure_restrict.2 vol_lt.ne

instance instIsOpenPosMeasureUpperHalfPlaneVolume : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  have : Measure.IsOpenPosMeasure (volume.comap UpperHalfPlane.coe) := .comap _ isOpenEmbedding_coe
  refine (withDensity_absolutelyContinuous' (μ := volume.comap UpperHalfPlane.coe) ?_ (.of_forall fun z => ?_)).isOpenPosMeasure
  · refine (Continuous.measurable (.pow (.div₀ continuous_const ?_ ?_) _)).coe_nnreal_ennreal.aemeasurable
    exacts [UpperHalfPlane.continuous_im.subtype_mk _, fun x => NNReal.ne_iff.mp x.im_ne_zero]
  · simpa [← NNReal.coe_eq_zero] using z.im_ne_zero

instance instCountableSpecialLinearGroupFinOfNatNatInt : Countable SL(2, ℤ) := inferInstanceAs (Countable {_A : Fin 2 → Fin 2 → ℤ // _})
instance instCountableQuotientSpecialLinearGroupFinOfNatNatIntSubgroup (Γ : Subgroup SL(2, ℤ)) : Countable (SL(2, ℤ) ⧸ Γ) := QuotientGroup.mk_surjective.countable

theorem eq_zero_of_ae {F : ℍ → ℝ} (c : Continuous F) (h : F =ᵐ[volume.restrict fd] 0) : ∀ z ∈ fd, F z = 0 :=
  Measure.eqOn_of_ae_eq h c.continuousOn continuousOn_const (by rw [← fdo_eq_interior_fd, ← fd_eq_closure_fdo])

theorem vol_ne : volume fd ≠ 0 := fun h => by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd UpperHalfPlane.I
  exact one_ne_zero (eq_zero_of_ae (F := 1) continuous_const (by rw [Measure.restrict_eq_zero.2 h]; simp [EventuallyEq]) _ hg)

theorem two : ∀ᵐ z : ℍ, ∑' γ : SL(2, ℤ), fd.indicator (1 : ℍ → ℝ≥0∞) (γ • z) = 2 := by
  filter_upwards [ae_all_iff.2 fun γ : SL(2, ℤ) => (Maass.Automorphic.Lift.measurePreserving_int γ).quasiMeasurePreserving.ae Maass.Automorphic.Lift.fd_ae] with z hz
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  have ho : g • z ∈ fdo := (hz g).mp hg
  rw [← (Equiv.mulRight g).tsum_eq, tsum_eq_sum (s := {1, -1}) fun γ hγ => ?_, Finset.sum_pair (by decide)]
  · simp [hg, one_add_one_eq_two, -sl_moeb]
  · refine Set.indicator_of_notMem (fun h => hγ ?_) _
    simpa using eq_one_or_neg_one_of_mem_fdo_mem_fd ho (by simpa [mul_smul] using h)

abbrev G := GL (Fin 2) ℝ

theorem unfold {H : Set G} (hc : H.Countable) (hi : ∀ σ ∈ H, σ⁻¹ ∈ H) {θ θ' : ℍ → ℝ≥0∞} (m : Measurable θ) (m' : Measurable θ')
    (h : ∀ᵐ z : ℍ, ∑' σ : H, θ (σ.1 • z) = 2) (h' : ∀ᵐ z : ℍ, ∑' σ : H, θ' (σ.1 • z) = 2)
    {F : ℍ → ℝ≥0∞} (mF : Measurable F) (i : ∀ σ ∈ H, ∀ z, F (σ • z) = F z) : ∫⁻ z, F z * θ z = ∫⁻ z, F z * θ' z := by
  have := hc.to_subtype
  have key {θ θ' : ℍ → ℝ≥0∞} (m : Measurable θ) (m' : Measurable θ') (h' : ∀ᵐ z : ℍ, ∑' σ : H, θ' (σ.1 • z) = 2) :
      (∫⁻ z, F z * θ z) * 2 = ∑' σ : H, ∫⁻ z, F z * θ z * θ' (σ.1 • z) := by
    rw [← lintegral_tsum fun σ => ((mF.fun_mul m).fun_mul (m'.fun_comp (measurable_const_smul _))).aemeasurable, ← lintegral_mul_const _ (mF.fun_mul m)]
    refine lintegral_congr_ae ?_
    filter_upwards [h'] with z hz
    rw [← hz, ENNReal.tsum_mul_left]
  refine (ENNReal.mul_left_inj two_ne_zero (by simp)).1 ?_
  rw [key m m' h', key m' m h, ← (Function.Involutive.toPerm (fun σ : H => ⟨σ.1⁻¹, hi _ σ.2⟩) fun σ => by simp).tsum_eq]
  refine tsum_congr fun σ => ?_
  rw [← (measurePreserving_smul σ.1 volume).lintegral_comp_emb (measurableEmbedding_const_smul _)]
  simp [i _ σ.2, mul_right_comm]

variable (Γ : Subgroup SL(2, ℤ)) (g : G)
def θ (z : ℍ) : ℝ≥0∞ := ∑' q : SL(2, ℤ) ⧸ Γ, fd.indicator 1 (q.out • g⁻¹ • z)
def ν : Measure ℍ := .sum fun q : SL(2, ℤ) ⧸ Γ => (volume.restrict fd).map fun z => g • q.out⁻¹ • z
def cj : Set G := (fun γ : SL(2, ℤ) => g * γ * g⁻¹) '' Γ

theorem ms (γ : SL(2, ℤ)) : Measurable fun z : ℍ => γ • z := (Maass.Automorphic.Lift.measurePreserving_int γ).measurable
theorem mi : Measurable (fd.indicator (1 : ℍ → ℝ≥0∞)) := measurable_one.indicator isClosed_fd.measurableSet
theorem mθ : Measurable (θ Γ g) := .tsum fun _ => mi.comp ((ms _).comp (measurable_const_smul _))

theorem ν_eq {F : ℍ → ℝ≥0∞} (mF : Measurable F) : ∫⁻ z, F z ∂ν Γ g = ∫⁻ z, F z * θ Γ g z := by
  simp only [θ, ← ENNReal.tsum_mul_left]
  have mq (q : SL(2, ℤ) ⧸ Γ) : Measurable fun z => F z * fd.indicator 1 (q.out • g⁻¹ • z) := mF.mul (mi.comp ((ms _).comp (measurable_const_smul _)))
  rw [ν, lintegral_sum_measure, lintegral_tsum fun q => (mq q).aemeasurable]
  refine tsum_congr fun q => ?_
  have p : MeasurePreserving (fun z : ℍ => g • q.out⁻¹ • z) := (measurePreserving_smul g volume).comp (Maass.Automorphic.Lift.measurePreserving_int q.out⁻¹)
  rw [lintegral_map mF p.measurable, ← p.lintegral_comp (mq q), ← lintegral_indicator isClosed_fd.measurableSet]
  refine lintegral_congr fun z => ?_
  simp only [inv_smul_smul, smul_inv_smul]
  by_cases hz : z ∈ fd <;> simp [hz]

theorem inj : Function.Injective fun γ : SL(2, ℤ) => (γ : G) := mapGL_injective

theorem fund : ∀ᵐ z : ℍ, ∑' σ : cj Γ g, θ Γ g (σ.1 • z) = 2 := by
  filter_upwards [(measurePreserving_smul g⁻¹ volume).quasiMeasurePreserving.ae two] with z hz
  rw [cj, tsum_image (fun σ : G => θ Γ g (σ • z)) fun a _ b _ h => inj (mul_left_cancel (mul_right_cancel h)), ← hz]
  have b : Function.Bijective fun x : Γ × SL(2, ℤ) ⧸ Γ => x.2.out * x.1 := by
    refine ⟨fun ⟨a, q⟩ ⟨b, r⟩ h => ?_, fun γ => ?_⟩
    · obtain rfl : q = r := by simpa using congrArg (QuotientGroup.mk (s := Γ)) h
      simpa using h
    · obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul Γ γ
      exact ⟨(a⁻¹, γ), by simp [ha]⟩
  rw [← (Equiv.ofBijective _ b).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => tsum_congr fun q => ?_
  simp only [mul_smul, inv_smul_smul, Equiv.ofBijective_apply]
  rfl

theorem integral_eq {Γ Γ' : Subgroup SL(2, ℤ)} {g g' : G} (h : cj Γ g = cj Γ' g') {Φ : ℍ → ℂ} (c : Continuous Φ) (i : ∀ σ ∈ cj Γ g, ∀ z, Φ (σ • z) = Φ z) :
    ∫ z, Φ z ∂ν Γ g = ∫ z, Φ z ∂ν Γ' g' := by
  have : (ν Γ g).map Φ = (ν Γ' g').map Φ := Measure.ext_of_lintegral _ fun F mF => by
    have m := mF.fun_comp c.measurable
    rw [lintegral_map mF c.measurable, lintegral_map mF c.measurable, ν_eq _ _ m, ν_eq _ _ m]
    refine unfold (H := cj Γ g) ((Set.to_countable _).image _) ?_ (mθ ..) (mθ ..) (fund Γ g) (h ▸ fund Γ' g') m fun σ hσ z => congrArg F (i σ hσ z)
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ⁻¹, Γ.inv_mem hγ, by simp [mul_assoc]⟩
  rw [← integral_map (f := fun x => x) c.aemeasurable aestronglyMeasurable_id, this, integral_map (f := fun x => x) c.aemeasurable aestronglyMeasurable_id]

theorem integral_ν [Γ.FiniteIndex] {Φ : ℍ → ℂ} (c : Continuous Φ) {C : ℝ} (b : ∀ z, ‖Φ z‖ ≤ C) :
    ∫ z, Φ z ∂ν Γ g = ∑ᶠ q : SL(2, ℤ) ⧸ Γ, ∫ z in fd, Φ (g • q.out⁻¹ • z) := by
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  rw [ν, Measure.sum_fintype, integral_finsetSum_measure fun q _ => .of_bound c.aestronglyMeasurable C (.of_forall b), finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun q _ => integral_map ((measurable_const_smul g).comp (ms _)).aemeasurable c.aestronglyMeasurable

end GeneralLinearForms.ClassicalNewforms.Mean
