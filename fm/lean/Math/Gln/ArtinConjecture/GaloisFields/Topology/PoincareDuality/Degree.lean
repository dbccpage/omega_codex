import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.Boundary
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def bq (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (x : X.H) : ℝ := bump X q x * X.detProduct₂ x ^ N

def spread (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (z : X.Z) : ℂ :=
  ∑ᶠ g : GL (Fin N) K, if iK K N g • q = z.2 then (bq X q (X.act g⁻¹ z.1) : ℂ) else 0

lemma spread_inv (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (g : GL (Fin N) K) (z : X.Z) : spread X q (X.vertexAction₂ g z) = spread X q z := by
  rw [spread, spread, ← finsum_comp_equiv (Equiv.mulLeft g)]
  refine finsum_congr fun g' => ?_
  simp only [Equiv.coe_mulLeft, map_mul, mul_smul, Setup.vertexAction₂, smul_left_cancel_iff, _root_.mul_inv_rev,
    ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel_right]

lemma mem_tsupport_bump_of_ne_zero {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {x : X.H} (h : bq X q x ≠ 0) : x ∈ tsupport (bump X q) :=
  subset_tsupport _ fun e => h (by simp [bq, e])

lemma spread_cont (hS : X.Std) (q b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ContinuousOn (fun y => spread X q (y, b)) X.cone := by
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X q
  intro y hy
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hy)
  have hT := proper X hS hs (fun x hx => (hsub hx).1) (isCompact_closedBall y ε) hb q b
  have hev : ∀ᶠ w in 𝓝 y, spread X q (w, b) =
      ∑ g ∈ hT.toFinset, if iK K N g • q = b then (bq X q (X.act g⁻¹ w) : ℂ) else 0 := by
    filter_upwards [Metric.closedBall_mem_nhds y hε] with w hw
    refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
    refine Set.Finite.mem_toFinset hT |>.2 ⟨hg.1, _, mem_tsupport_bump_of_ne_zero X (x := X.act g⁻¹ w) (fun e => hg.2 (by simp [e])), ?_⟩
    rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
    exact hw
  refine (ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)).continuousWithinAt
  refine (continuous_finsetSum _ fun g _ => ?_).continuousAt
  split_ifs
  · exact Complex.continuous_ofReal.comp ((hc.comp (ArtinGaloisProofs.z6quo.continuous_setup_act X _)).mul
      (((ArtinGaloisProofs.z6quo.continuous_dete₂ X).comp (ArtinGaloisProofs.z6quo.continuous_setup_act X _)).pow N))
  · exact continuous_const

lemma spread_short (hS : X.Std) {c : ℝ} {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (hcs : ∀ x ∈ tsupport (bump X q), ¬ X.Short c (x, q))
    (z : X.Z) (hz : X.Short c z) : spread X q z = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
  split_ifs with hg
  swap; · rfl
  by_contra hne
  refine hcs _ (mem_tsupport_bump_of_ne_zero X (fun e => hne (by simp [e]))) ((short_T_iff X hS c g (X.act g⁻¹ z.1, q)).1 ?_)
  show X.Short c (X.act g (X.act g⁻¹ z.1), iK K N g • q)
  rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one, hg]
  exact hz

lemma cc_mul_dete_pow_eq_dete_act_pow (g : GL (Fin N) K) {z : X.Z} (hz : z.1 ∈ X.cone) :
    ArtinGaloisProofs.z6quo.cc g * X.detProduct₂ z.1 ^ N = X.detProduct₂ (X.act g z.1) ^ N := by
  have h := ArtinGaloisProofs.SlabIntegralUnfolding.F_T X (f := fun _ => (1 : ℂ)) (fun _ _ => rfl) g (z := z) hz
  simp only [ArtinGaloisProofs.SlabIntegralUnfolding.F, ArtinGaloisProofs.z6quo.T, one_mul, Complex.cpow_neg, Complex.cpow_natCast] at h
  have h1 := pow_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hz) N
  have h2 := pow_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (ArtinGaloisProofs.z6quo.act_cone X g hz)) N
  have h' : ArtinGaloisProofs.z6quo.cc g * (X.detProduct₂ (X.act g z.1) ^ N)⁻¹ = (X.detProduct₂ z.1 ^ N)⁻¹ := by exact_mod_cast h
  field_simp at h'
  linarith

lemma cast_term (a : ℝ) (x : ℝ) : (a : ℂ) * (x : ℂ) ^ (-(N : ℂ)) = ((a * (x ^ N)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  push_cast
  rfl

lemma int_piece (σ : Fin (Fintype.card X.ι) → X.Z) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
    (g : GL (Fin N) K) (hg : iK K N g • q = X.tag σ) (τ : Fin (Fintype.card X.ι) → X.Z)
    (hτ : ∀ i, (τ i).1 = X.act g⁻¹ (σ i).1) :
    ∫ y in ArtinGaloisProofs.SlabIntegralUnfolding.A X σ, bq X q (X.act g⁻¹ y) * (X.detProduct₂ y ^ N)⁻¹ = ∫ x in X.openSimplexCone τ, bump X q x := by
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X q
  set Φ : X.H → ℝ := (ArtinGaloisProofs.SlabIntegralUnfolding.A X σ).indicator fun y => bq X q (X.act g⁻¹ y) * (X.detProduct₂ y ^ N)⁻¹
  have hA : MeasurableSet (ArtinGaloisProofs.SlabIntegralUnfolding.A X σ) := ArtinGaloisProofs.SlabIntegralUnfolding.A_meas X σ
  have hΦ : Measurable Φ := ((((hc.measurable.mul ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.pow_const N)).comp
    (ArtinGaloisProofs.z6quo.continuous_setup_act X g⁻¹).measurable)).mul (((ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.pow_const N).inv)).indicator hA
  have hd : LinearMap.det (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g) ≠ 0 := by
    rw [ArtinGaloisProofs.z6quo.det_coneActionLinear]; exact (ArtinGaloisProofs.z6quo.cc_pos g).ne'
  have h1 : ∫ x, Φ (X.act g x) = (ArtinGaloisProofs.z6quo.cc g)⁻¹ * ∫ y, Φ y := by
    rw [← integral_map (ArtinGaloisProofs.z6quo.continuous_setup_act X g).measurable.aemeasurable hΦ.aestronglyMeasurable,
      show X.act g = ⇑(ArtinGaloisProofs.z6quo.coneActionLinear₂ X g) from rfl, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd,
      integral_smul_measure, ArtinGaloisProofs.z6quo.det_coneActionLinear, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.2 (ArtinGaloisProofs.z6quo.cc_pos g)), smul_eq_mul]
  have hlc : ∀ x, X.act g x ∈ X.openSimplexCone σ ↔ x ∈ X.openSimplexCone τ := fun x => by
    have e : ∀ t : Fin (Fintype.card X.ι) → ℝ, X.act g (∑ i, t i • (τ i).1) = ∑ i, t i • (σ i).1 := fun t => by
      refine (map_sum (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g) (fun i => t i • (τ i).1) Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_smul, ArtinGaloisProofs.z6quo.coneActionLinear_apply, hτ, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨t, ht, ?_⟩
      have := congrArg (X.act g⁻¹) (h.trans (e t).symm)
      simpa only [← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel, ArtinGaloisProofs.z6quo.act_one] using this
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, e t⟩
  have h2 : ∀ x, Φ (X.act g x) = (ArtinGaloisProofs.z6quo.cc g)⁻¹ * (X.openSimplexCone τ).indicator (bump X q) x := fun x => by
    simp only [Φ, Set.indicator_apply, bq, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel, ArtinGaloisProofs.z6quo.act_one]
    by_cases hb : bump X q x = 0
    · simp [hb]
    obtain ⟨hxc, hx1, hx2⟩ := hsub (subset_tsupport _ hb)
    have hmem : X.act g x ∈ ArtinGaloisProofs.SlabIntegralUnfolding.A X σ ↔ x ∈ X.openSimplexCone τ := by
      refine (and_iff_left ?_).trans (hlc x)
      have hm : X.m (X.act g x, iK K N g • q) = X.m (x, q) := ArtinGaloisProofs.z6quo.m_T X g (x, q)
      rw [hg] at hm
      show 1 ≤ X.m (X.act g x, X.tag σ) ∧ X.m (X.act g x, X.tag σ) ≤ Real.exp 1
      rw [hm]
      exact ⟨hx1.le, hx2.le⟩
    simp only [hmem]
    split_ifs
    · rw [← cc_mul_dete_pow_eq_dete_act_pow X g (z := (x, q)) hxc]
      have := pow_ne_zero N (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hxc).ne'
      have := (ArtinGaloisProofs.z6quo.cc_pos g).ne'
      field_simp
    · simp
  simp only [h2, integral_const_mul] at h1
  have := mul_left_cancel₀ (inv_ne_zero (ArtinGaloisProofs.z6quo.cc_pos g).ne') h1
  rw [← integral_indicator hA, ← integral_indicator (ArtinGaloisProofs.SlabIntegralUnfolding.openSimplexCone_meas X τ)]
  exact this.symm

lemma int_bump (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    Integrable (fun z : X.Z => if z.2 = q then (bump X q z.1 : ℂ) else 0) X.μ ∧
      ∫ z, (if z.2 = q then (bump X q z.1 : ℂ) else 0) ∂X.μ = 1 := by
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X q
  have hb : Integrable (fun x => (bump X q x : ℂ)) := (hc.integrable_of_hasCompactSupport hs).ofReal
  have hM : MeasurableSet ((Set.univ : Set X.H) ×ˢ ({q} : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) :=
    MeasurableSet.univ.prod (measurableSet_singleton _)
  have e : X.μ.restrict ((Set.univ : Set X.H) ×ˢ ({q} : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) =
      (volume : Measure X.H).prod (Measure.dirac q) := by
    rw [Setup.μ, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton, Measure.count_singleton,
      one_smul]
  have he : (fun z : X.Z => if z.2 = q then (bump X q z.1 : ℂ) else 0) =
      ((Set.univ : Set X.H) ×ˢ ({q} : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))).indicator fun z => (bump X q z.1 : ℂ) := by
    funext z; simp [Set.indicator_apply]
  have hI : Integrable (fun z : X.Z => (bump X q z.1 : ℂ)) ((volume : Measure X.H).prod (Measure.dirac q)) :=
    hb.comp_fst _
  rw [he]
  refine ⟨(integrable_indicator_iff hM).2 (by rw [IntegrableOn, e]; exact hI), ?_⟩
  rw [integral_indicator hM, e, integral_prod _ hI]
  simp only [integral_dirac]
  rw [integral_complex_ofReal, hi, Complex.ofReal_one]

theorem degree (hS : X.Std) {c : ℝ} {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hch : X.IsFund (oX X) c ch)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (hcs : ∀ x ∈ tsupport (bump X q), ¬ X.Short c (x, q)) :
    ChainValueAtComponent X ch q (fun u => (AveragedIntersectionCount X (Fintype.card X.ι) u (fun _ : Fin 1 => ν0 X q) : ℂ)) =
      (-1) ^ (Fintype.card X.ι + 1) := by
  obtain ⟨hsupp, -, hint⟩ := hch
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X q
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.StabilizerFiniteness.exists_FD X
  have hI := hint D hD (spread X q) (spread_cont X hS q) (spread_inv X q) (spread_short X hS hcs)
  have rhs : ∫ z in X.slab D, spread X q z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ = 1 := by
    obtain ⟨hint', hval⟩ := int_bump X q
    have hzero : ∀ z, z ∉ ArtinGaloisProofs.z6quo.coneCylinder X → (if z.2 = q then (bump X q z.1 : ℂ) else 0) = 0 := fun z hz => by
      split_ifs
      · rw [Complex.ofReal_eq_zero]
        by_contra hb
        exact hz (hsub (subset_tsupport _ hb)).1
      · rfl
    rw [← hval, ArtinGaloisProofs.z6quo.int_fd X hD hint' hzero, show X.slab D = D ∩ ArtinGaloisProofs.SlabIntegralUnfolding.unitToExpBand X from rfl,
      ← setIntegral_indicator (ArtinGaloisProofs.SlabIntegralUnfolding.measurableSet_band₂ X)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hD.1] with z hz
    have hzc : z.1 ∈ X.cone := hD.2.1 z hz
    have hfin := proper X hS (isCompact_singleton (x := z.1)) (by simpa using hzc) hs (fun x hx => (hsub hx).1) z.2 q
    have hsum : ∑' g : GL (Fin N) K, (ArtinGaloisProofs.z6quo.cc g : ℂ) *
        (if (ArtinGaloisProofs.z6quo.T X g z).2 = q then (bump X q (ArtinGaloisProofs.z6quo.T X g z).1 : ℂ) else 0) =
        ∑ᶠ g : GL (Fin N) K, (ArtinGaloisProofs.z6quo.cc g : ℂ) *
        (if (ArtinGaloisProofs.z6quo.T X g z).2 = q then (bump X q (ArtinGaloisProofs.z6quo.T X g z).1 : ℂ) else 0) := by
      refine tsum_eq_finsum (hfin.subset fun g hg => ?_)
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, ite_eq_right_iff, not_forall, exists_prop] at hg
      exact ⟨hg.2.1, z.1, rfl, subset_tsupport _ fun e => hg.2.2 (by show ((bump X q (X.act g z.1) : ℝ) : ℂ) = 0; rw [e, Complex.ofReal_zero])⟩
    rw [hsum, Set.indicator_apply]
    by_cases hb : z ∈ ArtinGaloisProofs.SlabIntegralUnfolding.unitToExpBand X
    · rw [if_pos hb, spread, finsum_mul' _ _ (Set.Finite.subset (hfin.image (fun g => g⁻¹)) fun g hg => ?_)]
      swap
      · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
        exact ⟨g⁻¹, ⟨by rw [← hg.1, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul], z.1, rfl,
          mem_tsupport_bump_of_ne_zero X fun e => hg.2 (by simp [e])⟩, inv_inv g⟩
      rw [← finsum_comp_equiv (Equiv.inv (GL (Fin N) K))]
      refine finsum_congr fun g => ?_
      simp only [Equiv.inv_apply, inv_inv, ArtinGaloisProofs.z6quo.T, map_inv, inv_smul_eq_iff, eq_comm (a := q)]
      by_cases h : iK K N g • z.2 = q
      · simp only [h, ↓reduceIte]
        rw [cast_term, ← Complex.ofReal_mul]
        congr 1
        rw [bq, ← cc_mul_dete_pow_eq_dete_act_pow X g hzc]
        have := pow_ne_zero N (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hzc).ne'
        field_simp
      · simp only [h, ↓reduceIte, zero_mul, mul_zero]
    · rw [if_neg hb]
      refine (finsum_eq_zero_of_forall_eq_zero fun g => ?_).symm
      split_ifs with h
      swap; · simp
      by_contra hne
      obtain ⟨-, h1, h2⟩ := hsub (subset_tsupport _ fun e => hne (by rw [e]; simp))
      refine hb ?_
      have hm : X.m (ArtinGaloisProofs.z6quo.T X g z) = X.m z := ArtinGaloisProofs.z6quo.m_T X g z
      have hT : ArtinGaloisProofs.z6quo.T X g z = ((ArtinGaloisProofs.z6quo.T X g z).1, q) := by rw [← h]
      rw [hT] at hm
      show 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1
      rw [← hm]
      exact ⟨h1.le, h2.le⟩
  rw [rhs] at hI
  refine Eq.trans ?_ ((congrArg ((-1 : ℂ) ^ (Fintype.card X.ι + 1) * ·) hI).trans (mul_one _))
  rw [Finset.mul_sum, ChainValueAtComponent]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hcσ := (hsupp σ hσ).1
  have hfin := meets_fin X hS hs (fun x hx => (hsub hx).1) q (X.tag σ) (seq X σ) (seq_cone X hcσ)
  let τ : GL (Fin N) K → Fin (Fintype.card X.ι) → X.Z := fun g i => (X.act g⁻¹ (σ i).1, q)
  have hτ : ∀ g (i : Fin (Fintype.card X.ι)), moved X g σ i = (τ g i).1 := fun g i => by
    simp only [moved, seq, dif_pos i.isLt, τ]
  have hmeet : ∀ g x, x ∈ X.openSimplexCone (τ g) → x ∈ tsupport (bump X q) →
      Meets X (tsupport (bump X q)) (Fintype.card X.ι) (moved X g σ) := fun g x ⟨t, ht, hx⟩ hxs => by
    refine ⟨fun l => if h : l < Fintype.card X.ι then t ⟨l, h⟩ else 0,
      fun l hl => by simp only [dif_pos hl]; exact (ht _).le, ?_⟩
    convert hxs using 1
    rw [hx, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp only [dif_pos i.isLt, hτ]
  have hor : ∀ g, X.orient (oX X) (τ g) = X.orient (oX X) σ := fun g =>
    (show X.orient (oX X) (τ g) = X.orient (oX X) (ArtinGalois.SmallTriangulationOrientation.tr X g⁻¹ σ) from rfl).trans (ArtinGaloisProofs.OrientationInvariance.orient_tr X _ g⁻¹ σ)
  have hA : ∀ y, y ∈ ArtinGaloisProofs.SlabIntegralUnfolding.A X σ → spread X q (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
      ∑ g ∈ hfin.toFinset, ((bq X q (X.act g⁻¹ y) * (X.detProduct₂ y ^ N)⁻¹ : ℝ) : ℂ) := fun y hy => by
    simp only [← cast_term, ← Finset.sum_mul]
    refine congrArg (· * _) ?_
    rw [spread, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun g hg => ?_]
    · exact Finset.sum_congr rfl fun g hg => if_pos (hfin.mem_toFinset.1 hg).1
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
    refine hfin.mem_toFinset.2 ⟨hg.1, hmeet g (X.act g⁻¹ y) ?_ (mem_tsupport_bump_of_ne_zero X fun e => hg.2 (by simp [e]))⟩
    obtain ⟨t, ht, e⟩ := hy.1
    refine ⟨t, ht, ?_⟩
    show X.act g⁻¹ y = _
    rw [e]
    refine (map_sum (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g⁻¹) (fun i => t i • (σ i).1) Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, ArtinGaloisProofs.z6quo.coneActionLinear_apply]
  have hAc : ArtinGaloisProofs.SlabIntegralUnfolding.A X σ ⊆ X.cone := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := hy.1
    by_contra h
    have hne : (Finset.univ : Finset (Fin (Fintype.card X.ι))).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X))
    have hT : 0 < ∑ i, t i := Finset.sum_pos (fun i _ => ht i) hne
    refine h ?_
    have := (ArtinGaloisProofs.SlabIntegralUnfolding.cone_convex X).sum_mem (t := (Finset.univ : Finset (Fin (Fintype.card X.ι))))
      (w := fun i => t i / ∑ i, t i) (z := fun i => (σ i).1) (fun i _ => (div_pos (ht i) hT).le)
      (by rw [← Finset.sum_div, div_self hT.ne']) fun i _ => hcσ i
    have := ArtinGaloisProofs.z6quo.smul_cone X hT this
    simpa [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hT.ne'] using this
  have hAm : MeasurableSet (ArtinGaloisProofs.SlabIntegralUnfolding.A X σ) := ArtinGaloisProofs.SlabIntegralUnfolding.A_meas X σ
  obtain ⟨C, hC, hC', hAC⟩ := ArtinGaloisProofs.SlabIntegralUnfolding.A_cover X (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X) σ hcσ
  have hint2 : ∀ g : GL (Fin N) K, IntegrableOn (fun y => bq X q (X.act g⁻¹ y) * (X.detProduct₂ y ^ N)⁻¹) (ArtinGaloisProofs.SlabIntegralUnfolding.A X σ) := fun g =>
    ((((hc.comp (ArtinGaloisProofs.z6quo.continuous_setup_act X _)).mul (((ArtinGaloisProofs.z6quo.continuous_dete₂ X).comp (ArtinGaloisProofs.z6quo.continuous_setup_act X _)).pow N)).continuousOn.mul
      (((ArtinGaloisProofs.z6quo.continuous_dete₂ X).pow N).continuousOn.inv₀ fun y hy =>
        pow_ne_zero N (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hC' hy)).ne')).integrableOn_compact hC).mono_set hAC
  show _ = _ * (_ * ∫ y in ArtinGaloisProofs.SlabIntegralUnfolding.A X σ, _)
  rw [setIntegral_congr_fun hAm hA, integral_finsetSum _ fun g _ => Integrable.ofReal (hint2 g)]
  simp only [integral_complex_ofReal]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun g hg => ?_]
  swap
  · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
    refine hfin.mem_toFinset.2 ⟨hg.1, ?_⟩
    by_contra hm
    refine hg.2 ?_
    rw [Jc_point_eq_orient_mul_integral X (τ g) _ (hτ g) q, setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_]
    · simp
    by_contra hb
    exact hm (hmeet g x hx (subset_tsupport _ hb))
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgq := (hfin.mem_toFinset.1 hg).1
  rw [if_pos hgq, Jc_point_eq_orient_mul_integral X (τ g) _ (hτ g) q, int_piece X σ q g hgq (τ g) (fun i => rfl), hor]
  push_cast
  ring

end ArtinGaloisProofs.IntersectionSignPoincareDuality
