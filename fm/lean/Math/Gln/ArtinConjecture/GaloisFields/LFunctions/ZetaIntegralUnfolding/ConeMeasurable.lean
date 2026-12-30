import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.UnfoldedIntegrand
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma continuous_hm_coords : Continuous (fun x : Fin N → Fin N → ℝ => hm x) := by
  unfold hm
  fun_prop

lemma continuous_setup_dete (X : Setup K N) : Continuous X.detProduct₂ := by
  unfold Setup.detProduct₂
  refine continuous_finsetProd _ fun σ _ => ?_
  exact Complex.continuous_re.comp ((continuous_hm_coords.comp (continuous_apply σ)).matrix_det)

lemma measurableSingletonClass_levelQuotient (X : Setup K N) : MeasurableSingletonClass (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

lemma m_meas (X : Setup K N) (hc : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : Measurable X.m := by
  have := measurableSingletonClass_levelQuotient X
  have h2 : Measurable (fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => Setup.adet q.out) := measurable_of_countable _
  exact ((continuous_setup_dete X).measurable.comp measurable_fst).mul (h2.comp measurable_snd)

lemma measurableSet_slab₅ (X : Setup K N) (hc : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (D : Set X.Z) (hD : MeasurableSet D) :
    MeasurableSet (X.slab D) :=
  hD.inter ((measurableSet_le measurable_const (m_meas X hc)).inter (measurableSet_le (m_meas X hc) measurable_const))

lemma B_meas (X : Setup K N) (hc : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) :
    MeasurableSet (B X c) := by
  have := measurableSingletonClass_levelQuotient X
  have hp : Measurable (fun w : X.Z × X.Z => (w.1.2, w.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  exact hp (Set.to_countable {p : (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) |
      DoubleCoset.mk X.U X.U (p.1.out⁻¹ * p.2.out) = c}).measurableSet

lemma fin_T (X : Setup K N) (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) :
    Set.Finite {g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U | DoubleCoset.mk X.U X.U g.out = c} := by
  have hd := QuotientGroup.discreteTopology X.opn
  have hcont : Continuous (fun u : FiniteAdelicGeneralLinear₂ K N => (QuotientGroup.mk (u * c.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) :=
    continuous_quot_mk.comp (continuous_id.mul continuous_const)
  have hK := X.cptU.image hcont
  refine hK.finite_of_discrete.subset ?_
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg
  have h1 : DoubleCoset.mk X.U X.U g.out = DoubleCoset.mk X.U X.U c.out := by
    rw [hg]; exact (CompatibilityTheory.DoubleCoset.out_eq' _ _ c).symm
  obtain ⟨h, hh, k, hk, he⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).mp h1.symm
  refine ⟨h, hh, ?_⟩
  simp only
  rw [← QuotientGroup.out_eq' g, he, QuotientGroup.eq]
  simpa [mul_assoc] using X.U.inv_mem hk

lemma ker_add (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β₁ β₂ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' l α (β₁ + β₂) = X.ker x x' l α β₁ + X.ker x x' l α β₂ := by
  unfold Setup.ker
  simp only [ContinuousAlternatingMap.add_apply, Matrix.mulVec_add, dotProduct_add, mul_add,
    Finset.sum_add_distrib]

lemma ker_smul (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (c : ℂ) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' l α (c • β) = c * X.ker x x' l α β := by
  unfold Setup.ker
  simp only [ContinuousAlternatingMap.smul_apply, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

lemma ker_sum (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    {ι : Type} (S : Finset ι) (c : ι → ℂ) (β : ι → X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x' l α (∑ i ∈ S, c i • β i) = ∑ i ∈ S, c i * X.ker x x' l α (β i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := ker_smul X x x' l α 0 0
    have h0 : ((0 : ℂ) • (0 : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))) = 0 := by
      ext v i; simp
    rw [h0, zero_mul] at this
    exact this
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ker_add, ker_smul, ih]

lemma zero_lt_coneDeterminant (X : Setup K N) (x : X.H) (hx : x ∈ X.cone) : 0 < X.detProduct₂ x := by
  unfold Setup.detProduct₂
  refine Finset.prod_pos fun σ _ => ?_
  have := (hx σ).det_pos
  exact (Complex.lt_def.mp this).1

lemma adet_eq_adet_doubleCoset_out (X : Setup K N) (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) (g : FiniteAdelicGeneralLinear₂ K N)
    (hg : DoubleCoset.mk X.U X.U g = c) : Setup.adet g = Setup.adet c.out := by
  have h1 : DoubleCoset.mk X.U X.U g = DoubleCoset.mk X.U X.U c.out := hg.trans (CompatibilityTheory.DoubleCoset.out_eq' _ _ c).symm
  obtain ⟨h, hh, k, hk, he⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).mp h1.symm
  rw [he, adelicDet_map_mul, adelicDet_map_mul, adet_eq_one_of_mem_level X h hh, adet_eq_one_of_mem_level X k hk, one_mul, mul_one]

lemma doubleCoset_mk_mul_of_mem (X : Setup K N) (g u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) :
    DoubleCoset.mk X.U X.U (g * u) = DoubleCoset.mk X.U X.U g := by
  rw [DoubleCoset.eq]
  exact ⟨1, X.U.one_mem, u⁻¹, X.U.inv_mem hu, by group⟩

lemma core (X : Setup K N) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (s : ℂ)
    (c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) (z : X.Z) (hz : z.1 ∈ X.cone) (x' : X.H) (hx' : x' ∈ X.cone) :
    ∑' q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, (B X c).indicator (fun w : X.Z × X.Z => ((X.m w.2 / X.m w.1 : ℝ) : ℂ) ^ s *
      φ (w.1.2.out⁻¹ * w.2.2.out).val * X.ker w.1.1 w.2.1 1 α (η w.2.1 w.2.2.out)) (z, (x', q)) =
    (Setup.adet c.out : ℂ) ^ s * (((X.detProduct₂ x' / X.detProduct₂ z.1 : ℝ) : ℂ) ^ s * X.ker z.1 x' 1 α (X.conv φ c η x' z.2.out)) := by
  set a := z.2.out with ha
  set T := (fin_T X c).toFinset with hT
  have hconv : X.conv φ c η x' a = ∑ g ∈ T, φ g.out.val • η x' (a * g.out) := by
    unfold Setup.conv
    exact finsum_mem_eq_finite_toFinset_sum _ (fin_T X c)
  rw [hconv, ker_sum]
  have hdz := zero_lt_coneDeterminant X z.1 hz
  have hda := adelicDet_positive a
  set e : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → FiniteAdelicGeneralLinear₂ K N ⧸ X.U := fun g => QuotientGroup.mk (a * g.out) with he
  have hinj : ∀ g₁ ∈ T, ∀ g₂ ∈ T, e g₁ = e g₂ → g₁ = g₂ := by
    intro g₁ _ g₂ _ h12
    simp only [he, QuotientGroup.eq] at h12
    rw [← QuotientGroup.out_eq' g₁, ← QuotientGroup.out_eq' g₂, QuotientGroup.eq]
    simpa [mul_assoc] using h12
  have hzero : ∀ q ∉ T.image e, (B X c).indicator (fun w : X.Z × X.Z => ((X.m w.2 / X.m w.1 : ℝ) : ℂ) ^ s *
      φ (w.1.2.out⁻¹ * w.2.2.out).val * X.ker w.1.1 w.2.1 1 α (η w.2.1 w.2.2.out)) (z, (x', q)) = 0 := by
    intro q hq
    refine Set.indicator_of_notMem (fun hB => hq ?_) _
    have hB' : DoubleCoset.mk X.U X.U (a⁻¹ * q.out) = c := hB
    refine Finset.mem_image.mpr ⟨QuotientGroup.mk (a⁻¹ * q.out), ?_, ?_⟩
    · rw [hT, Set.Finite.mem_toFinset]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (a⁻¹ * q.out)
      show DoubleCoset.mk X.U X.U (QuotientGroup.mk (a⁻¹ * q.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out = c
      rw [hu, doubleCoset_mk_mul_of_mem X _ _ u.2, hB']
    · simp only [he]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (a⁻¹ * q.out)
      rw [hu, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
      simpa [mul_assoc] using X.U.inv_mem u.2
  rw [tsum_eq_sum hzero, Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgc : DoubleCoset.mk X.U X.U g.out = c := by rw [hT, Set.Finite.mem_toFinset] at hg; exact hg
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (a * g.out)
  have hq : a⁻¹ * (e g).out = g.out * u := by simp only [he]; rw [hu]; group
  have hmem : (z, (x', e g)) ∈ B X c := by
    show DoubleCoset.mk X.U X.U (a⁻¹ * (e g).out) = c
    rw [hq, doubleCoset_mk_mul_of_mem X _ _ u.2, hgc]
  rw [Set.indicator_of_mem hmem]
  dsimp only
  have hadet : Setup.adet (e g).out = Setup.adet a * Setup.adet c.out := by
    simp only [he]; rw [hu, adelicDet_map_mul, adelicDet_map_mul, adet_eq_one_of_mem_level X u u.2, adet_eq_adet_doubleCoset_out X c g.out hgc, mul_one]
  have hratio : X.m (x', e g) / X.m z = X.detProduct₂ x' / X.detProduct₂ z.1 * Setup.adet c.out := by
    unfold Setup.m
    rw [hadet, ← ha]
    field_simp
  rw [hq, hratio, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (div_pos (zero_lt_coneDeterminant X x' hx') hdz).le (adelicDet_positive _).le,
    Units.val_mul, (hφ.2.2 u u.2 g.out.val).1]
  have hη' : η x' (e g).out = η x' (a * g.out) := by
    simp only [he]; rw [hu]; exact hη.lev u u.2 x' hx' (a * g.out)
  rw [hη']
  ring

lemma posDef_iff_sphere (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1, 0 < (star v ⬝ᵥ M *ᵥ v).re := by
  constructor
  · intro h v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact (Complex.lt_def.mp (h.dotProduct_mulVec_pos hv0)).1
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun v hv => ?_
    have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : Fin N → ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hw
    have hwS : w ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hw, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    have h1 := h w hwS
    have h2 : star w ⬝ᵥ M *ᵥ w = ((‖v‖⁻¹ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ M *ᵥ v) := by
      rw [hw, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    rw [h2, Complex.re_ofReal_mul] at h1
    have h3 : 0 < (star v ⬝ᵥ M *ᵥ v).re := by
      have : 0 < ‖v‖⁻¹ ^ 2 := by positivity
      exact pos_of_mul_pos_right h1 this.le
    have h4 : (star v ⬝ᵥ M *ᵥ v).im = 0 := by
      have := hM.im_star_dotProduct_mulVec_self v
      simpa using this
    exact Complex.lt_def.mpr ⟨by simpa using h3, by simpa using h4.symm⟩

lemma open_pos : IsOpen {M : Matrix (Fin N) (Fin N) ℂ | ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1,
    0 < (star v ⬝ᵥ M *ᵥ v).re} := by
  have hS : CompactSpace (Metric.sphere (0 : Fin N → ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let C : Set (Matrix (Fin N) (Fin N) ℂ × Metric.sphere (0 : Fin N → ℂ) 1) :=
    {p | (star p.2.1 ⬝ᵥ p.1 *ᵥ p.2.1).re ≤ 0}
  have hcont : Continuous fun p : Matrix (Fin N) (Fin N) ℂ × Metric.sphere (0 : Fin N → ℂ) 1 =>
      (star p.2.1 ⬝ᵥ p.1 *ᵥ p.2.1).re := by
    fun_prop
  have hC : IsClosed C := isClosed_le hcont continuous_const
  have hF := isClosedMap_fst_of_compactSpace C hC
  rw [← isClosed_compl_iff]
  convert hF using 1
  ext M
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, Set.mem_image, C, Prod.exists]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨M, ⟨v, hv⟩, h, rfl⟩
  · rintro ⟨M', ⟨v, hv⟩, h, rfl⟩; exact ⟨v, hv, h⟩

theorem coneMeas_proof (X : Setup K N) : MeasurableSet X.cone := by
  have h : X.cone = ⋂ σ : X.Φ, (fun x : X.H => hm (x σ)) ⁻¹'
      {M : Matrix (Fin N) (Fin N) ℂ | ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1, 0 < (star v ⬝ᵥ M *ᵥ v).re} := by
    ext x
    simp only [Setup.cone, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact forall_congr' fun σ => posDef_iff_sphere _ (isHermitian_hm_coords _)
  rw [h]
  exact (isOpen_iInter_of_finite fun σ => open_pos.preimage (continuous_hm_coords.comp (continuous_apply σ))).measurableSet

def ConeMeas : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), MeasurableSet X.cone

theorem grp_of (hC : Cnt) (hcm : ConeMeas) : Grp := by
  intro K _ _ N X D η' η hFD hη' hη φ hφ s hint c
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hB := B_meas X hc c
  have hsl := measurableSet_slab₅ X hc D hFD.1
  have hco := hcm K N X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  rw [← integral_indicator hB, integral_prod _ (hint.indicator hB)]
  unfold Setup.KernelIntegral₂
  rw [← integral_const_mul, ← integral_indicator hsl]
  refine integral_congr_ae ?_
  filter_upwards [(hint.indicator hB).prod_right_ae] with z hz
  by_cases hzs : z ∈ X.slab D
  · rw [Set.indicator_of_mem hzs]
    have hz1 : z.1 ∈ X.cone := hFD.2.1 z hzs.1
    have hz' : Integrable (fun z'' : X.Z => (B X c).indicator (f X D φ η' η s) (z, z''))
        ((volume : Measure X.H).prod (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) := hz
    show ∫ z'', (B X c).indicator (f X D φ η' η s) (z, z'') ∂((volume : Measure X.H).prod Measure.count) = _
    rw [integral_prod _ hz']
    rw [← integral_indicator hco, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hz'.prod_right_ae] with x' hx'i
    rw [integral_countable hx'i]
    have h1 : ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).real {q} = 1 := by
      intro q; simp [Measure.real]
    simp only [h1, one_smul]
    by_cases hx' : x' ∈ X.cone
    · rw [Set.indicator_of_mem hx']
      rw [← core X hφ hη (η' z.1 z.2.out) s c z hz1 x' hx']
      congr 1
      funext q
      simp only [Set.indicator_apply]
      split_ifs with hb
      · unfold f
        rw [Set.indicator_of_mem (show (z, (x', q)) ∈ X.slab D ×ˢ {z : X.Z | z.1 ∈ X.cone} from ⟨hzs, hx'⟩)]
      · rfl
    · rw [Set.indicator_of_notMem hx', mul_zero]
      have h0 : ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, (B X c).indicator (f X D φ η' η s) (z, (x', q)) = 0 := by
        intro q
        by_cases hb : (z, (x', q)) ∈ B X c
        · rw [Set.indicator_of_mem hb]
          exact Set.indicator_of_notMem (fun h => hx' h.2) _
        · exact Set.indicator_of_notMem hb _
      simp only [h0, tsum_zero]
  · rw [Set.indicator_of_notMem hzs]
    have h0 : ∀ z'', (B X c).indicator (f X D φ η' η s) (z, z'') = 0 := by
      intro z''
      by_cases hb : (z, z'') ∈ B X c
      · rw [Set.indicator_of_mem hb]
        exact Set.indicator_of_notMem (fun h => hzs h.1) _
      · exact Set.indicator_of_notMem hb _
    simp only [h0, integral_zero]

theorem grpN_holds : GrpN := fun hC _ => grp_of hC (fun _ _ _ _ X => coneMeas_proof X)
end ArtinGaloisProofs.ThetaIntegralUnfolding
