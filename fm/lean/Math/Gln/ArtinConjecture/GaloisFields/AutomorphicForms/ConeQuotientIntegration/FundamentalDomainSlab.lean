import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.InvariantDensity
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped ComplexOrder Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.z6quo
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {D : Set X.Z}

instance cntG : Countable (GL (Fin N) K) := AutomorphicRepresentationsGL.glCount

theorem fd_cone (hD : X.IsStrictFundamentalDomain D) {g : GL (Fin N) K} {z : X.Z} (h : T X g z ∈ D) : z ∈ coneCylinder X := by
  have h1 : (T X g z).1 ∈ X.cone := hD.2.1 (T X g z) h
  have h2 : X.act g z.1 ∈ X.cone := h1
  exact (act_cone_iff X g).1 h2

theorem fd_ex (hD : X.IsStrictFundamentalDomain D) {z : X.Z} (h : z ∈ coneCylinder X) : ∃! g, T X g z ∈ D := by
  exact hD.2.2 z h

theorem pre_union (hD : X.IsStrictFundamentalDomain D) : (⋃ g : GL (Fin N) K, T X g ⁻¹' D) = coneCylinder X := by
  refine Set.ext fun z => ⟨fun hz => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hz
    exact fd_cone X hD (g := g) hg
  · exact Set.mem_iUnion.2 (fd_ex X hD h).exists

theorem pre_disj (hD : X.IsStrictFundamentalDomain D) : Pairwise (Function.onFun Disjoint fun g : GL (Fin N) K => T X g ⁻¹' D) := by
  intro a b h
  refine Set.disjoint_left.2 fun z ha hb => h ?_
  exact (fd_ex X hD (fd_cone X hD (g := a) ha)).unique ha hb

theorem pre_meas (hD : X.IsStrictFundamentalDomain D) (g : GL (Fin N) K) : MeasurableSet (T X g ⁻¹' D) := T_meas X g hD.1

theorem lint_fd (hD : X.IsStrictFundamentalDomain D) (F : X.Z → ENNReal) :
    ∫⁻ z in coneCylinder X, F z ∂X.μ = ∑' g : GL (Fin N) K, ENNReal.ofReal (cc g) * ∫⁻ z in D, F (T X g z) ∂X.μ := by
  rw [← pre_union X hD, lintegral_iUnion (pre_meas X hD) (pre_disj X hD)]
  refine (Equiv.inv (GL (Fin N) K)).tsum_eq _ |>.symm.trans (tsum_congr fun g => ?_)
  show ∫⁻ z in T X g⁻¹ ⁻¹' D, F z ∂X.μ = _
  have := setLInt_T X g⁻¹ D (fun z => F (T X g z))
  simp only [T_inv', inv_inv] at this
  exact this

theorem T_quasiMeasurePreserving (g : GL (Fin N) K) : Measure.QuasiMeasurePreserving (T X g) X.μ X.μ := by
  refine ⟨T_meas X g, ?_⟩
  rw [map_T]
  exact Measure.smul_absolutelyContinuous

theorem lint_sum (hD : X.IsStrictFundamentalDomain D) {F : X.Z → ENNReal} (hF : AEMeasurable F X.μ) :
    ∫⁻ z in coneCylinder X, F z ∂X.μ = ∫⁻ z in D, ∑' g : GL (Fin N) K, ENNReal.ofReal (cc g) * F (T X g z) ∂X.μ := by
  have hm : ∀ g : GL (Fin N) K, AEMeasurable (fun z => ENNReal.ofReal (cc g) * F (T X g z)) (X.μ.restrict D) :=
    fun g => ((hF.comp_quasiMeasurePreserving (T_quasiMeasurePreserving X g)).const_mul _).restrict
  rw [lint_fd X hD, lintegral_tsum hm]
  exact tsum_congr fun g => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

theorem int_fd (hD : X.IsStrictFundamentalDomain D) {h : X.Z → ℂ} (hh : Integrable h X.μ) (hs : ∀ z, z ∉ coneCylinder X → h z = 0) :
    ∫ z, h z ∂X.μ = ∫ z in D, ∑' g : GL (Fin N) K, (cc g : ℂ) * h (T X g z) ∂X.μ := by
  have h1 : ∫ z, h z ∂X.μ = ∫ z in coneCylinder X, h z ∂X.μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
  have h2 := hasSum_integral_iUnion (pre_meas X hD) (pre_disj X hD) (f := h) hh.integrableOn
  rw [pre_union X hD] at h2
  rw [h1, ← h2.tsum_eq]
  have hm : ∀ g : GL (Fin N) K, AEStronglyMeasurable (fun z => (cc g : ℂ) * h (T X g z)) (X.μ.restrict D) :=
    fun g => ((hh.1.comp_quasiMeasurePreserving (T_quasiMeasurePreserving X g)).const_mul _).restrict
  have hf : ∑' g : GL (Fin N) K, ∫⁻ z in D, ‖(cc g : ℂ) * h (T X g z)‖ₑ ∂X.μ ≠ ⊤ := by
    have : ∀ g : GL (Fin N) K, ∫⁻ z in D, ‖(cc g : ℂ) * h (T X g z)‖ₑ ∂X.μ =
        ENNReal.ofReal (cc g) * ∫⁻ z in D, ‖h (T X g z)‖ₑ ∂X.μ := fun g => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      rw [enorm_mul, ← ofReal_norm (cc g : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cc_pos g)]
    rw [tsum_congr this, ← lint_fd X hD (fun z => ‖h z‖ₑ)]
    exact ne_top_of_le_ne_top hh.2.ne (setLIntegral_le_lintegral _ _)
  rw [integral_tsum hm hf]
  refine (Equiv.inv (GL (Fin N) K)).tsum_eq _ |>.symm.trans (tsum_congr fun g => ?_)
  show ∫ z in T X g⁻¹ ⁻¹' D, h z ∂X.μ = _
  have := setInt_T X g⁻¹ D (fun z => h (T X g z))
  simp only [T_inv', inv_inv] at this
  rw [this, ← integral_const_mul]

theorem indep {D' : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (hD' : X.IsStrictFundamentalDomain D') {f : X.Z → ℂ} (hf : IntegrableOn f D X.μ)
    (hf' : IntegrableOn f D' X.μ) (hinv : ∀ g, ∀ z ∈ coneCylinder X, (cc g : ℂ) * f (T X g z) = f z) :
    ∫ z in D', f z ∂X.μ = ∫ z in D, f z ∂X.μ := by
  have key : ∀ {A B : Set X.Z}, X.IsStrictFundamentalDomain A → X.IsStrictFundamentalDomain B → IntegrableOn f A X.μ →
      HasSum (fun g : GL (Fin N) K => ∫ z in A ∩ T X g ⁻¹' B, f z ∂X.μ) (∫ z in A, f z ∂X.μ) := fun {A B} hA hB hi => by
    have hu : (⋃ g : GL (Fin N) K, A ∩ T X g ⁻¹' B) = A := by
      rw [← Set.inter_iUnion, pre_union X hB]; exact Set.inter_eq_left.2 fun z hz => hA.2.1 z hz
    have := hasSum_integral_iUnion (μ := X.μ) (f := f) (fun g => hA.1.inter (pre_meas X hB g))
      (fun a b hab => (pre_disj X hB hab).mono Set.inter_subset_right Set.inter_subset_right) (by rw [hu]; exact hi)
    rwa [hu] at this
  rw [← (key hD hD' hf).tsum_eq, ← (key hD' hD hf').tsum_eq]
  refine ((Equiv.inv (GL (Fin N) K)).tsum_eq _).symm.trans (tsum_congr fun g => ?_)
  show ∫ z in D' ∩ T X g⁻¹ ⁻¹' D, f z ∂X.μ = _
  have e : T X g ⁻¹' (D' ∩ T X g⁻¹ ⁻¹' D) = D ∩ T X g ⁻¹' D' := by
    ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, T_inv, and_comm]
  have := setInt_T X g (D' ∩ T X g⁻¹ ⁻¹' D) f
  rw [e, cc_inv] at this
  have e2 : ∫ z in D ∩ T X g ⁻¹' D', f z ∂X.μ = ∫ z in D ∩ T X g ⁻¹' D', (cc g : ℂ) * f (T X g z) ∂X.μ :=
    setIntegral_congr_fun (hD.1.inter (pre_meas X hD' g)) fun z hz => (hinv g z (hD.2.1 z hz.1)).symm
  rw [e2, integral_const_mul, this, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (cc_pos g).ne'), one_mul]

theorem coneDeterminant_pos_of_mem {x : X.H} (h : x ∈ X.cone) : 0 < X.detProduct₂ x :=
  Finset.prod_pos fun σ _ => (Complex.pos_iff.1 (h σ).det_pos).1

theorem continuous_dete₂ : Continuous X.detProduct₂ :=
  continuous_finsetProd _ fun σ _ => continuous_re.comp (continuous_hermitianMatrix₂.comp (continuous_apply σ)).matrix_det

theorem coneDeterminant_smul (r : ℝ) (x : X.H) : X.detProduct₂ (r • x) = r ^ (N * X.Φ.card) * X.detProduct₂ x := by
  simp only [Setup.detProduct₂, Pi.smul_apply, hermitianMatrix_smul₅, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]

theorem smul_cone {r : ℝ} (hr : 0 < r) {x : X.H} (h : x ∈ X.cone) : r • x ∈ X.cone := fun σ => by
  rw [Pi.smul_apply, hermitianMatrix_smul₅]
  exact (h σ).smul (Complex.zero_lt_real.2 hr)

theorem slab_translate_mem_compact {C : Set X.H} (hC : IsCompact C) (hC0 : C ⊆ X.cone) (a₀ : FiniteAdelicGeneralLinear₂ K N) :
    ∃ C' : Set X.H, IsCompact C' ∧ C' ⊆ X.cone ∧ ∀ r : ℝ, 0 < r → ∀ x ∈ C,
      1 ≤ X.m (r • x, (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) → X.m (r • x, (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) ≤ Real.exp 1 → r • x ∈ C' := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, Set.empty_subset _, fun r _ x hx => (Set.notMem_empty x hx).elim⟩
  obtain ⟨p, hp, hlo⟩ := hC.exists_isMinOn hne (continuous_dete₂ X).continuousOn
  obtain ⟨q, hq, hhi⟩ := hC.exists_isMaxOn hne (continuous_dete₂ X).continuousOn
  have ha := adelicDet_pos₃ (K := K) (N := N) a₀
  have hlp := mul_pos (coneDeterminant_pos_of_mem X (hC0 hp)) ha
  have hhp := mul_pos (coneDeterminant_pos_of_mem X (hC0 hq)) ha
  set d := N * X.Φ.card with hd
  have d1 : 1 ≤ d := by
    refine Nat.mul_pos X.pos (Finset.card_pos.2 ?_)
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    by_cases h : σ ∈ X.Φ
    · exact ⟨σ, h⟩
    · exact ⟨_, not_not.1 (mt (X.typ σ).2 h)⟩
  let ε := min 1 (1 / (X.detProduct₂ q * Setup.adet a₀))
  let R := max 1 (Real.exp 1 / (X.detProduct₂ p * Setup.adet a₀))
  have hε : 0 < ε := lt_min one_pos (one_div_pos.2 hhp)
  refine ⟨(fun z : ℝ × X.H => z.1 • z.2) '' (Set.Icc ε R ×ˢ C),
    (isCompact_Icc.prod hC).image (continuous_fst.smul continuous_snd), ?_, fun r hr x hx h1 h2 => ?_⟩
  · rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact smul_cone X (hε.trans_le hr.1) (hC0 hx)
  rw [m_eq, coneDeterminant_smul, ← hd, mul_assoc] at h1 h2
  refine ⟨(r, x), ⟨⟨?_, ?_⟩, hx⟩, rfl⟩
  · rcases le_total 1 r with h | h
    · exact (min_le_left _ _).trans h
    · refine (min_le_right _ _).trans ((div_le_iff₀ hhp).2 (h1.trans ?_))
      exact mul_le_mul (pow_le_of_le_one hr.le h (by omega)) (mul_le_mul_of_nonneg_right (hhi hx) ha.le)
        (mul_pos (coneDeterminant_pos_of_mem X (hC0 hx)) ha).le hr.le
  · rcases le_total r 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hlp]
      refine le_trans ?_ h2
      exact mul_le_mul (le_self_pow₀ h (by omega)) (mul_le_mul_of_nonneg_right (hlo hx) ha.le) hlp.le (pow_nonneg hr.le d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem integrableOn_slab (hD : X.IsStrictFundamentalDomain D) {A : X.ValuedDifferentialForm X.q'} {B : X.ValuedDifferentialForm X.q} (hA : X.Eqv true A) (hB : X.Eqv false B)
    (hc : ∃ (C : Set X.H) (A₀ : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, G X A B (x, ↑a) ≠ 0 →
      ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A₀, x = r • X.act g x₀ ∧ (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) :
    IntegrableOn (G X A B) (X.slab D) X.μ := by
  obtain ⟨C, A₀, hC, hC0, hw⟩ := hc
  choose C' hC' hC'0 hcov using fun a₀ : FiniteAdelicGeneralLinear₂ K N => slab_translate_mem_compact X hC hC0 a₀
  let K₀ : Set X.Z := ⋃ a₀ : A₀, C' a₀.1 ×ˢ {(a₀.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)}
  let H := (coneCylinder X).indicator (G X A B)
  have hH := G_meas X hA hB
  have hK : MeasurableSet K₀ := MeasurableSet.iUnion fun a₀ =>
    (hC' a₀.1).measurableSet.prod (measurableSet_singleton _)
  let F : X.Z → ENNReal := K₀.indicator fun z => ‖H z‖ₑ
  have hF : Measurable F := hH.enorm.indicator hK
  have fin : ∫⁻ z in coneCylinder X, F z ∂X.μ < ⊤ := by
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rw [lintegral_indicator hK]
    refine (lintegral_iUnion_le _ _).trans_lt ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun a₀ _ => ?_
    obtain ⟨a₀, ha₀⟩ := a₀
    obtain ⟨b, hb⟩ := (hC' a₀).exists_bound_of_continuousOn ((G_cont X hA hB (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).mono (hC'0 a₀))
    calc ∫⁻ z in C' a₀ ×ˢ {(a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)}, ‖H z‖ₑ ∂X.μ
        ≤ ∫⁻ _ in C' a₀ ×ˢ {(a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)}, ENNReal.ofReal b ∂X.μ := by
          refine setLIntegral_mono measurable_const fun z hz => ?_
          obtain ⟨x, q⟩ := z
          obtain ⟨hx, rfl : q = _⟩ := hz
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          show ‖(coneCylinder X).indicator (G X A B) (x, _)‖ ≤ b
          rw [Set.indicator_of_mem (show (x, _) ∈ coneCylinder X from hC'0 a₀ hx)]
          exact hb x hx
      _ < ⊤ := by
          rw [setLIntegral_const, Setup.μ, Measure.prod_prod, Measure.count_singleton, mul_one]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hC' a₀).measure_lt_top
  have hs : MeasurableSet (X.slab D) :=
    hD.1.inter ((measurableSet_le measurable_const (m_meas X)).inter (measurableSet_le (m_meas X) measurable_const))
  have hsc : X.slab D ⊆ coneCylinder X := fun z hz => hD.2.1 z hz.1
  refine IntegrableOn.congr_fun (f := H) ⟨hH.aestronglyMeasurable, ?_⟩
    (fun z hz => Set.indicator_of_mem (hsc hz) _) hs
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt ?_ fin
  rw [lint_sum X hD hF.aemeasurable]
  refine le_trans (setLIntegral_mono' hs fun z hz => ?_) (lintegral_mono_set fun z hz => hz.1)
  have hzc := hsc hz
  by_cases h0 : G X A B z = 0
  · simp [H, Set.indicator_of_mem hzc, h0]
  obtain ⟨x, q⟩ := z
  have h0' : G X A B (x, ↑q.out) ≠ 0 := by rwa [QuotientGroup.out_eq']
  obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, rfl, hq⟩ := hw x hzc q.out h0'
  rw [QuotientGroup.out_eq'] at hq
  subst hq
  have e : T X g (r • x₀, (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) = (r • X.act g x₀, iK K N g • (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) :=
    Prod.ext (by show coneActionLinear₂ X g (r • x₀) = _; rw [map_smul]; rfl) rfl
  rw [← e] at hz hzc h0 ⊢
  have hk : r • x₀ ∈ C' a₀ := hcov a₀ r hr x₀ hx₀ (by rw [← m_T X g]; exact hz.2.1) (by rw [← m_T X g]; exact hz.2.2)
  refine le_trans ?_ (ENNReal.le_tsum g⁻¹)
  rw [T_inv]
  simp only [F, Set.indicator_of_mem (show ((r • x₀, (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : X.Z) ∈ K₀ from
    Set.mem_iUnion.2 ⟨⟨a₀, ha₀⟩, hk, rfl⟩), H, Set.indicator_of_mem hzc,
    Set.indicator_of_mem (show ((r • x₀, (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : X.Z) ∈ coneCylinder X from hC'0 a₀ hk)]
  rw [← G_T X hA hB g (z := (r • x₀, (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) (hC'0 a₀ hk), enorm_mul, ← ofReal_norm (cc g : ℂ),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cc_pos g), ← mul_assoc, ← ENNReal.ofReal_mul (cc_pos _).le,
    cc_inv, inv_mul_cancel₀ (cc_pos g).ne', ENNReal.ofReal_one, one_mul]

end ArtinGaloisProofs.z6quo
