import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.IntersectionCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma kpos : N * X.Φ.card ≠ 0 := by
  obtain ⟨i⟩ : Nonempty X.ι := Fintype.card_pos_iff.1 (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X)
  exact mul_ne_zero X.pos.ne' (Finset.card_ne_zero.2 ⟨_, i.1.2⟩)

def nrm (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (x : X.H) : X.H := ((X.m (x, q)) ^ ((1 : ℝ) / (N * X.Φ.card : ℕ)))⁻¹ • x

lemma nrm_cont (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ContinuousOn (nrm X q) X.cone :=
  (((m_cont X q).continuousOn.rpow_const fun _ hx => Or.inl (m_pos X (z := (_, q)) hx).ne').inv₀
    fun _ hx => (Real.rpow_pos_of_pos (m_pos X (z := (_, q)) hx) _).ne').smul continuousOn_id

lemma nrm_mem (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {x : X.H} (hx : x ∈ X.cone) : nrm X q x ∈ X.cone :=
  ArtinGaloisProofs.z6quo.smul_cone X (inv_pos.2 (Real.rpow_pos_of_pos (m_pos X (z := (x, q)) hx) _)) hx

lemma nrm_act (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (x : X.H) :
    nrm X (iK K N g • q) (X.act g x) = X.act g (nrm X q x) := by
  rw [nrm, nrm, show X.m (X.act g x, iK K N g • q) = X.m (x, q) from ArtinGaloisProofs.z6quo.m_T X g (x, q)]
  exact ((ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X g).map_smul _ _).symm

lemma nrm_smul (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) :
    nrm X q (r • x) = nrm X q x := by
  have h2 : 0 ≤ X.detProduct₂ x * Setup.adet q.out := (m_pos X (z := (x, q)) hx).le
  simp only [nrm, Setup.m, ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_assoc]
  rw [Real.mul_rpow (pow_nonneg hr.le _) h2, one_div, Real.pow_rpow_inv_natCast hr.le (kpos X), smul_smul]
  congr 1
  field_simp

def Meets (C : Set X.H) (L : ℕ) (u : ℕ → X.H) : Prop :=
  ∃ t : ℕ → ℝ, (∀ l < L, 0 ≤ t l) ∧ ∑ l ∈ Finset.range L, t l • u l ∈ C

lemma meets_mono {C : Set X.H} {L M : ℕ} (h : L ≤ M) {u : ℕ → X.H} (hu : Meets X C L u) : Meets X C M u := by
  obtain ⟨t, ht, hs⟩ := hu
  refine ⟨fun l => if l < L then t l else 0, fun l _ => by simp only; split_ifs with hl; exacts [ht l hl, le_rfl], ?_⟩
  convert hs using 1
  refine (Finset.sum_subset (Finset.range_mono h) (fun l _ hl => ?_)).symm.trans ?_
  · simp [Finset.mem_range] at hl; simp [not_lt.2 hl]
  · exact Finset.sum_congr rfl fun l hl => by simp [Finset.mem_range.1 hl]

lemma meets_hull {C : Set X.H} (hC : C ⊆ X.cone) {L : ℕ} {u : ℕ → X.H} (hu : Meets X C L u) :
    ∃ w ∈ convexHull ℝ (Set.range fun l : Fin L => u l), ∃ r : ℝ, 0 < r ∧ r • w ∈ C := by
  obtain ⟨t, ht, hs⟩ := hu
  set S := ∑ l : Fin L, t l
  have hS : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => ht l l.2) fun e => ?_
    have h0 : ∀ l : Fin L, t l = 0 := fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun l : Fin L => t l) fun l _ => ht l l.2).1 e.symm l
        (Finset.mem_univ _)
    have hz : ∑ l ∈ Finset.range L, t l • u l = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [h0 ⟨l, Finset.mem_range.1 hl⟩, zero_smul]
    rw [hz] at hs
    have := phi_pos X (hC hs)
    simp [phi, show hm (0 : Fin N → Fin N → ℝ) = 0 by ext a b; simp [hm]] at this
  refine ⟨∑ l : Fin L, (t l / S) • u l, ?_, S, hS, ?_⟩
  · exact (convex_convexHull ℝ _).sum_mem (fun l _ => div_nonneg (ht l l.2) hS.le)
      (by rw [← Finset.sum_div, div_self hS.ne']) fun l _ => subset_convexHull ℝ _ ⟨l, rfl⟩
  · rw [Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ hS.ne']
    rwa [← Finset.sum_range (fun l => t l • u l)]

lemma meets_fin (hS : X.Std) {C : Set X.H} (hC : IsCompact C) (hC' : C ⊆ X.cone) (q q' : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
    {L : ℕ} (u : ℕ → X.H) (hu : ∀ l < L, u l ∈ X.cone) :
    {g : GL (Fin N) K | iK K N g • q = q' ∧ Meets X C L fun l => X.act g⁻¹ (u l)}.Finite := by
  set Hu := convexHull ℝ (Set.range fun l : Fin L => u l)
  have hH : IsCompact Hu := (Set.finite_range _).isCompact_convexHull ℝ
  have hH' : Hu ⊆ X.cone := convexHull_min (by rintro _ ⟨l, rfl⟩; exact hu l l.2) (ArtinGaloisProofs.SlabIntegralUnfolding.cone_convex X)
  refine (proper X hS (hC.image_of_continuousOn ((nrm_cont X q).mono hC'))
    (by rintro _ ⟨x, hx, rfl⟩; exact nrm_mem X q (hC' hx))
    (hH.image_of_continuousOn ((nrm_cont X q').mono hH'))
    (by rintro _ ⟨x, hx, rfl⟩; exact nrm_mem X q' (hH' hx)) q q').subset ?_
  rintro g ⟨hq, hm⟩
  obtain ⟨w, hw, r, hr, hrw⟩ := meets_hull X hC' hm
  have hgw : X.act g w ∈ Hu := by
    have h1 : X.act g w ∈ (ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X g) '' convexHull ℝ (Set.range fun l : Fin L => X.act g⁻¹ (u l)) :=
      ⟨w, hw, rfl⟩
    rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
    convert h1 using 3
    funext l
    show u l = X.act g (X.act g⁻¹ (u l))
    rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
  have hwc : w ∈ X.cone := (ArtinGaloisProofs.z6quo.act_cone_iff X g).1 (hH' hgw)
  refine ⟨hq, _, ⟨r • w, hrw, rfl⟩, X.act g w, hgw, ?_⟩
  rw [nrm_smul X q hr hwc, ← nrm_act, hq]

lemma meets_not_short {C : Set X.H} {c : ℝ} {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (hC' : C ⊆ X.cone)
    (hc : ∀ x ∈ C, ¬ X.Short c (x, q)) {L : ℕ} {u : ℕ → X.H} (hu : ∀ l < L, u l ∈ X.cone) (hm : Meets X C L u) :
    ∃ w ∈ convexHull ℝ (Set.range fun l : Fin L => u l), ¬ X.Short c (w, q) := by
  obtain ⟨w, hw, r, hr, hrw⟩ := meets_hull X hC' hm
  refine ⟨w, hw, fun hsh => hc _ hrw ?_⟩
  exact (short_smul X c hr (convexHull_min (by rintro _ ⟨l, rfl⟩; exact hu l l.2) (ArtinGaloisProofs.SlabIntegralUnfolding.cone_convex X) hw) q).2 hsh

def mix (b : ℕ) (C : Set X.H) : Set X.H :=
  (fun p : (Fin b → ℝ) × (Fin b → X.H) => ∑ j, p.1 j • p.2 j) '' (stdSimplex ℝ (Fin b) ×ˢ Set.univ.pi fun _ => C)

lemma mix_compact (b : ℕ) {C : Set X.H} (hC : IsCompact C) : IsCompact (mix X b C) :=
  ((isCompact_stdSimplex ℝ (Fin b)).prod (isCompact_univ_pi fun _ => hC)).image
    (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd))

lemma mix_cone (b : ℕ) {C : Set X.H} (hC : C ⊆ X.cone) : mix X b C ⊆ X.cone := by
  rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
  exact (ArtinGaloisProofs.SlabIntegralUnfolding.cone_convex X).sum_mem (fun j _ => ht.1 j) ht.2 fun j _ => hC (hx j trivial)

theorem meets_of_Jc_ne_zero (r b : ℕ) (hb : 0 < b) (hrb : r + b = Fintype.card X.ι + 1) (y : ℕ → X.H)
    (ν : Fin b → Measure X.H) (h : ∀ i, Good X (ν i)) (C : Set X.H) (hC : ∀ i, ∀ᵐ x ∂ν i, x ∈ C)
    (hne : AveragedIntersectionCount X r y ν ≠ 0) : Meets X (mix X b C) r y := by
  obtain ⟨t, s, x, ht, hs, hx, e⟩ := exists_sum_smul_eq_of_Jc_ne_zero X r b hrb y ν h C hC hne
  haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hS : 0 < ∑ j, s j := Finset.sum_pos (fun j _ => hs j) Finset.univ_nonempty
  refine ⟨fun l => t l / ∑ j, s j, fun l hl => (div_pos (ht l hl) hS).le,
    ⟨fun j => s j / ∑ i, s i, x⟩, ⟨⟨fun j => (div_pos (hs j) hS).le, by rw [← Finset.sum_div, div_self hS.ne']⟩,
      fun j _ => hx j⟩, ?_⟩
  simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, e]

lemma bump_ex (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ ψ : X.H → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
    tsupport ψ ⊆ {x | x ∈ X.cone ∧ 1 < X.m (x, q) ∧ X.m (x, q) < Real.exp 1} ∧ ∫ x, ψ x = 1 := by
  set O := {x | x ∈ X.cone ∧ 1 < X.m (x, q) ∧ X.m (x, q) < Real.exp 1}
  have hO : IsOpen O := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).inter
    ((isOpen_lt continuous_const (m_cont X q)).inter (isOpen_lt (m_cont X q) continuous_const))
  obtain ⟨p, hp⟩ : O.Nonempty := by
    set x₀ : X.H := fun _ => un 1
    have hx₀ : x₀ ∈ X.cone := fun σ => by
      rw [ArtinGaloisProofs.z6quo.hermitianMatrix_realCoords₂ Matrix.isHermitian_one]; exact Matrix.PosDef.one
    have hm0 := m_pos X (z := (x₀, q)) hx₀
    set T : ℝ := (1 + Real.exp 1) / 2
    have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    set r := (T / X.m (x₀, q)) ^ ((1 : ℝ) / (N * X.Φ.card : ℕ))
    have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
    have hm : X.m (r • x₀, q) = T := by
      simp only [Setup.m, ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_assoc]
      rw [show r ^ (N * X.Φ.card) = T / X.m (x₀, q) by
        simp only [r, one_div]; exact Real.rpow_inv_natCast_pow (by positivity) (kpos X)]
      have : X.detProduct₂ x₀ * Setup.adet q.out ≠ 0 := hm0.ne'
      exact div_mul_cancel₀ T this
    exact ⟨r • x₀, ArtinGaloisProofs.z6quo.smul_cone X hr hx₀, by rw [hm]; simp only [T]; linarith, by rw [hm]; simp only [T]; linarith⟩
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp)
  set φ : X.H → ℝ := fun x => max 0 (ε - dist x p)
  have hsub : Function.support φ ⊆ Metric.closedBall p ε := fun x hx => by
    by_contra hc
    rw [Metric.mem_closedBall, not_le] at hc
    exact hx (max_eq_left (by linarith))
  have hφ : Continuous φ := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hφc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p ε) hsub
  have hI : 0 < ∫ x, φ x := hφ.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) hφc
    (fun x => le_max_left _ _) (by simp [φ, hε.le, hε.ne'])
  refine ⟨fun x => (∫ y, φ y)⁻¹ * φ x, continuous_const.mul hφ, hφc.mul_left,
    fun x => mul_nonneg (inv_nonneg.2 hI.le) (le_max_left _ _), ?_, by rw [integral_const_mul, inv_mul_cancel₀ hI.ne']⟩
  refine (closure_minimal (fun x hx => hsub ?_) Metric.isClosed_closedBall).trans hb
  exact fun e => hx (by simp [e])

def bump (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : X.H → ℝ := (bump_ex X q).choose
lemma bump_spec (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Continuous (bump X q) ∧ HasCompactSupport (bump X q) ∧ (∀ x, 0 ≤ bump X q x) ∧
    tsupport (bump X q) ⊆ {x | x ∈ X.cone ∧ 1 < X.m (x, q) ∧ X.m (x, q) < Real.exp 1} ∧ ∫ x, bump X q x = 1 :=
  (bump_ex X q).choose_spec
def ν0 (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Measure X.H := volume.withDensity fun x => ENNReal.ofReal (bump X q x)

def orb : Setoid X.Z where
  r s t := ∃ g, s = X.vertexAction₂ g t
  iseqv := ⟨fun s => ⟨1, (ArtinGaloisProofs.RelativeCycle.vertexAction_one X s).symm⟩,
    fun {s t} ⟨g, hg⟩ => ⟨g⁻¹, by rw [hg, ← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, inv_mul_cancel, ArtinGaloisProofs.RelativeCycle.vertexAction_one]⟩,
    fun {s t u} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, by rw [hg, hh, ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂]⟩⟩

def rep (z : X.Z) : X.Z := (Quotient.mk (orb X) z).out
lemma rep_spec (z : X.Z) : ∃ g, z = X.vertexAction₂ g (rep X z) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orb X) z)).symm
def gz (z : X.Z) : GL (Fin N) K := (rep_spec X z).choose
lemma eq_vact_gz_rep (z : X.Z) : z = X.vertexAction₂ (gz X z) (rep X z) := (rep_spec X z).choose_spec

def smear (z : X.Z) : Measure X.H := (ν0 X (rep X z).2).map (X.act (gz X z))

lemma stab (hS : X.Std) {z : X.Z} (hz : z.1 ∈ X.cone) {g : GL (Fin N) K} (hg : X.vertexAction₂ g z = z) : g = 1 := by
  let H : Subgroup (GL (Fin N) K) :=
    { carrier := {g | X.vertexAction₂ g z = z}
      mul_mem' := fun {a b} ha hb => by
        show X.vertexAction₂ (a * b) z = z
        rw [ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, show X.vertexAction₂ b z = z from hb]; exact ha
      one_mem' := ArtinGaloisProofs.RelativeCycle.vertexAction_one X z
      inv_mem' := fun {a} ha => by
        show X.vertexAction₂ a⁻¹ z = z
        conv_lhs => rw [← show X.vertexAction₂ a z = z from ha, ← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, inv_mul_cancel, ArtinGaloisProofs.RelativeCycle.vertexAction_one] }
  haveI : Finite H := ((proper X hS (isCompact_singleton (x := z.1)) (by simpa using hz)
    (isCompact_singleton (x := z.1)) (by simpa using hz) z.2 z.2).subset fun a (ha : X.vertexAction₂ a z = z) =>
      ⟨congrArg Prod.snd ha, z.1, rfl, congrArg Prod.fst ha⟩).to_subtype
  refine X.neat g z.2.out ?_ ?_
  · have h2 : iK K N g • z.2 = z.2 := congrArg Prod.snd hg
    rw [← QuotientGroup.out_eq' z.2] at h2
    rw [mul_assoc]
    exact QuotientGroup.eq.1 (show ((z.2.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = ((iK K N g * z.2.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) from h2.symm)
  · exact H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : H))

lemma smear_act (hS : X.Std) (g : GL (Fin N) K) {z : X.Z} (hz : z.1 ∈ X.cone) :
    smear X (X.vertexAction₂ g z) = (smear X z).map (X.act g) := by
  have hr : rep X (X.vertexAction₂ g z) = rep X z :=
    congrArg Quotient.out (Quotient.sound (s := orb X) ⟨g, rfl⟩)
  have hs := eq_vact_gz_rep X (X.vertexAction₂ g z)
  rw [hr] at hs
  have hrc : (rep X z).1 ∈ X.cone := (ArtinGaloisProofs.z6quo.act_cone_iff X (gz X z)).1 (by
    have := congrArg Prod.fst (eq_vact_gz_rep X z); rw [this] at hz; exact hz)
  have he : gz X (X.vertexAction₂ g z) = g * gz X z := by
    have h1 : X.vertexAction₂ ((gz X (X.vertexAction₂ g z))⁻¹ * (g * gz X z)) (rep X z) = rep X z := by
      rw [ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, ← eq_vact_gz_rep]
      refine (congrArg (X.vertexAction₂ _) hs).trans ?_
      rw [← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, inv_mul_cancel, ArtinGaloisProofs.RelativeCycle.vertexAction_one]
    exact inv_mul_eq_one.1 (stab X hS hrc h1)
  rw [smear, smear, hr, he, Measure.map_map (ArtinGaloisProofs.z6quo.continuous_setup_act X g).measurable
    (ArtinGaloisProofs.z6quo.continuous_setup_act X _).measurable]
  congr 1; funext x; exact ArtinGaloisProofs.z6quo.act_mul X _ _ x

lemma ν0_good (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Good X (ν0 X q) := by
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X q
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _, tsupport (bump X q), hs, fun x hx => (hsub hx).1, ?_⟩
  · rw [ν0, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs) (ae_of_all _ hn),
      hi, ENNReal.ofReal_one]
  · exact (ae_withDensity_iff hc.measurable.ennreal_ofReal).2 (ae_of_all _ fun x hx =>
      subset_tsupport _ fun e => hx (by rw [e, ENNReal.ofReal_zero]))

lemma smear_good {z : X.Z} : Good X (smear X z) := by
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X (rep X z).2
  have hp : IsProbabilityMeasure (ν0 X (rep X z).2) := ⟨by
    rw [ν0, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs) (ae_of_all _ hn)]
    rw [hi, ENNReal.ofReal_one]⟩
  have hg : Measurable (X.act (gz X z)) := (ArtinGaloisProofs.z6quo.continuous_setup_act X _).measurable
  refine ⟨Measure.isProbabilityMeasure_map hg.aemeasurable, ?_, X.act (gz X z) '' tsupport (bump X (rep X z).2),
    hs.image (ArtinGaloisProofs.z6quo.continuous_setup_act X _), ?_, ?_⟩
  · refine ((withDensity_absolutelyContinuous _ _).map hg).trans ?_
    have hd : LinearMap.det (ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X (gz X z)) ≠ 0 := (ArtinGaloisProofs.OrientationInvariance.det_conjugationActionLinearMap_pos X _).ne'
    rw [show X.act (gz X z) = ⇑(ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X (gz X z)) from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd]
    exact Measure.smul_absolutelyContinuous
  · rintro _ ⟨x, hx, rfl⟩
    exact ArtinGaloisProofs.z6quo.act_cone X _ (hsub hx).1
  · refine (ae_map_iff hg.aemeasurable (p := fun y => y ∈ X.act (gz X z) '' tsupport (bump X (rep X z).2))
      (hs.image (ArtinGaloisProofs.z6quo.continuous_setup_act X _)).measurableSet).2 ?_
    refine (ae_withDensity_iff hc.measurable.ennreal_ofReal).2 (ae_of_all _ fun x hx => ⟨x, ?_, rfl⟩)
    refine subset_tsupport _ fun e => hx ?_
    show ENNReal.ofReal (bump X (rep X z).2 x) = 0
    rw [e, ENNReal.ofReal_zero]

end ArtinGaloisProofs.IntersectionSignPoincareDuality
