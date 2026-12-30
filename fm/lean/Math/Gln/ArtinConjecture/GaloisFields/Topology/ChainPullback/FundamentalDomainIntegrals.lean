import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.CycleCondition
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.z4pull
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem F_cont (Z : Setup K N) {f : Z.Z → ℂ} (hf : ∀ a, ContinuousOn (fun y => f (y, a)) Z.cone)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ Z.U) : ContinuousOn (fun y => SlabIntegralUnfolding.F Z f (y, q)) Z.cone := by
  refine (hf q).mul (ContinuousOn.cpow_const
    (Complex.continuous_ofReal.comp (z6quo.continuous_dete₂ Z)).continuousOn fun y hy => ?_)
  exact Or.inl (by simpa using z6quo.coneDeterminant_pos_of_mem Z hy)

theorem meas_F (Z : Setup K N) {f : Z.Z → ℂ} (hf : ∀ a, ContinuousOn (fun y => f (y, a)) Z.cone) :
    Measurable ((z6quo.coneCylinder Z).indicator (SlabIntegralUnfolding.F Z f)) := by
  refine measurable_from_prod_countable_left fun q => ?_
  have e : (fun y => (z6quo.coneCylinder Z).indicator (SlabIntegralUnfolding.F Z f) (y, q)) =
      Z.cone.piecewise (fun y => SlabIntegralUnfolding.F Z f (y, q)) (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ Z.cone
    · simp [Set.indicator, Set.piecewise, z6quo.coneCylinder, hy]
    · simp [Set.indicator, Set.piecewise, z6quo.coneCylinder, hy]
  rw [e]
  exact (F_cont Z hf q).measurable_piecewise continuousOn_const (z6quo.cone_meas Z)

theorem aestronglyMeasurable_slabIntegrand (Z : Setup K N) {f : Z.Z → ℂ} (hf : ∀ a, ContinuousOn (fun y => f (y, a)) Z.cone)
    {s : Set Z.Z} (hs : s ⊆ z6quo.coneCylinder Z) (hsm : MeasurableSet s) :
    AEStronglyMeasurable (SlabIntegralUnfolding.F Z f) (Z.μ.restrict s) := by
  refine (meas_F Z hf).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hsm] with z hz
  exact Set.indicator_of_mem (hs hz) _

theorem lint_indep (Z : Setup K N) {D D' : Set Z.Z} (hD : Z.IsStrictFundamentalDomain D) (hD' : Z.IsStrictFundamentalDomain D') (φ : Z.Z → ℝ≥0∞)
    (hinv : ∀ g, ∀ z ∈ z6quo.coneCylinder Z, ENNReal.ofReal (z6quo.cc g) * φ (z6quo.T Z g z) = φ z) :
    ∫⁻ z in D', φ z ∂Z.μ = ∫⁻ z in D, φ z ∂Z.μ := by
  have key : ∀ {A B : Set Z.Z}, Z.IsStrictFundamentalDomain A → Z.IsStrictFundamentalDomain B →
      ∫⁻ z in A, φ z ∂Z.μ = ∑' g : GL (Fin N) K, ∫⁻ z in A ∩ z6quo.T Z g ⁻¹' B, φ z ∂Z.μ :=
    fun {A B} hA hB => by
    have hu : (⋃ g : GL (Fin N) K, A ∩ z6quo.T Z g ⁻¹' B) = A := by
      rw [← Set.inter_iUnion, z6quo.pre_union Z hB]; exact Set.inter_eq_left.2 fun z hz => hA.2.1 z hz
    rw [← lintegral_iUnion (fun g => hA.1.inter (z6quo.pre_meas Z hB g))
      (fun a b hab => (z6quo.pre_disj Z hB hab).mono Set.inter_subset_right Set.inter_subset_right), hu]
  rw [key hD' hD, key hD hD']
  refine ((Equiv.inv (GL (Fin N) K)).tsum_eq _).symm.trans (tsum_congr fun g => ?_)
  show ∫⁻ z in D' ∩ z6quo.T Z g⁻¹ ⁻¹' D, φ z ∂Z.μ = _
  have e : z6quo.T Z g ⁻¹' (D' ∩ z6quo.T Z g⁻¹ ⁻¹' D) = D ∩ z6quo.T Z g ⁻¹' D' := by
    ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, z6quo.T_inv, and_comm]
  have := z6quo.setLInt_T Z g (D' ∩ z6quo.T Z g⁻¹ ⁻¹' D) φ
  rw [e, z6quo.cc_inv] at this
  have e2 : ∫⁻ z in D ∩ z6quo.T Z g ⁻¹' D', φ z ∂Z.μ =
      ∫⁻ z in D ∩ z6quo.T Z g ⁻¹' D', ENNReal.ofReal (z6quo.cc g) * φ (z6quo.T Z g z) ∂Z.μ :=
    setLIntegral_congr_fun (hD.1.inter (z6quo.pre_meas Z hD' g)) fun z hz => (hinv g z (hD.2.1 z hz.1)).symm
  rw [e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, this, ← mul_assoc,
    ← ENNReal.ofReal_mul (z6quo.cc_pos g).le, mul_inv_cancel₀ (z6quo.cc_pos g).ne', ENNReal.ofReal_one, one_mul]

variable (X Y : Setup K N)

def rho (z : (mix X Y).Z) : X.Z := (z.1, pr X Y z.2)

def SheetMap (i : LevelCosetIndex X Y) : X.Z → (mix X Y).Z := Prod.map id fun A => ev X Y (A, i)

theorem rho_meas : Measurable (rho X Y) :=
  measurable_fst.prodMk ((Measurable.of_discrete (f := pr X Y)).comp measurable_snd)

variable {X Y} (hVU : Y.U ≤ X.U)
include hVU

theorem measurableEmbedding_Ei (i : LevelCosetIndex X Y) : MeasurableEmbedding (SheetMap X Y i) := by
  have he : MeasurableEmbedding fun A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => ev X Y (A, i) :=
    ⟨fun A A' h => by rw [← pr_ev_eq_fst hVU A i, ← pr_ev_eq_fst hVU A' i]; exact congrArg _ h,
      Measurable.of_discrete, fun s _ => MeasurableSet.of_discrete⟩
  exact MeasurableEmbedding.id.prodMap he

theorem ev_bij : Function.Bijective (ev X Y) := by
  refine ⟨fun p p' h => ?_, fun x => ⟨_, (ev_surj hVU x).choose_spec⟩⟩
  obtain ⟨A, i⟩ := p
  obtain ⟨A', i'⟩ := p'
  have hA : A = A' := by rw [← pr_ev_eq_fst hVU A i, h, pr_ev_eq_fst hVU]
  subst hA
  rw [ev_inj_i hVU A h]

omit hVU in
theorem mu_apply (Z : Setup K N) {R : Set Z.Z} (hR : MeasurableSet R) :
    Z.μ R = ∫⁻ y, ∑' q, R.indicator 1 (y, q) ∂(volume : Measure Z.H) := by
  rw [← lintegral_indicator_one hR, Setup.μ, lintegral_prod _ (measurable_one.indicator hR).aemeasurable]
  simp only [lintegral_count]

theorem restrict_rho {S : Set X.Z} (hS : MeasurableSet S) :
    (mix X Y).μ.restrict (rho X Y ⁻¹' S) = ∑ i, (X.μ.restrict S).map (SheetMap X Y i) := by
  ext T hT
  rw [Measure.restrict_apply hT, Measure.finsetSum_apply]
  simp only [Measure.map_apply (measurableEmbedding_Ei hVU _).measurable hT, Measure.restrict_apply ((measurableEmbedding_Ei hVU _).measurable hT)]
  rw [mu_apply _ (hT.inter ((rho_meas X Y) hS))]
  simp only [mu_apply _ (((measurableEmbedding_Ei hVU _).measurable hT).inter hS)]
  rw [← lintegral_finsetSum _ fun i _ => ?_]
  swap
  · exact Measurable.ennreal_tsum fun q =>
      (measurable_one.indicator (((measurableEmbedding_Ei hVU i).measurable hT).inter hS)).comp measurable_prodMk_right
  refine lintegral_congr fun y => ?_
  rw [← (Equiv.ofBijective _ (ev_bij hVU)).tsum_eq, ENNReal.tsum_prod', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun A => ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.ofBijective_apply, Set.indicator, Set.mem_inter_iff, Set.mem_preimage, rho, SheetMap, Prod.map,
    pr_ev_eq_fst hVU, id]
  split_ifs <;> rfl

theorem int_rho {S : Set X.Z} (hS : MeasurableSet S) (φ : (mix X Y).Z → ℂ)
    (hφ : IntegrableOn φ (rho X Y ⁻¹' S) (mix X Y).μ) :
    ∫ z in rho X Y ⁻¹' S, φ z ∂(mix X Y).μ = ∫ z in S, ∑ i, φ (SheetMap X Y i z) ∂X.μ := by
  unfold IntegrableOn at hφ
  rw [restrict_rho hVU hS] at hφ ⊢
  have hi : ∀ i, Integrable (fun z => φ (SheetMap X Y i z)) (X.μ.restrict S) := fun i =>
    (measurableEmbedding_Ei hVU i).integrable_map_iff.1 ((integrable_finsetSum_measure.1 hφ) i (Finset.mem_univ _))
  rw [integral_finsetSum_measure (fun i _ => (integrable_finsetSum_measure.1 hφ) i (Finset.mem_univ _)),
    integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => (measurableEmbedding_Ei hVU i).integral_map _

theorem lint_rho {S : Set X.Z} (hS : MeasurableSet S) (φ : (mix X Y).Z → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z in rho X Y ⁻¹' S, φ z ∂(mix X Y).μ = ∫⁻ z in S, ∑ i, φ (SheetMap X Y i z) ∂X.μ := by
  rw [restrict_rho hVU hS, lintegral_finsetSum_measure, lintegral_finsetSum _ fun i _ => ?_]
  · exact Finset.sum_congr rfl fun i _ => (measurableEmbedding_Ei hVU i).lintegral_map _
  · exact hφ.comp (measurableEmbedding_Ei hVU i).measurable

end ArtinGaloisProofs.z4pull
