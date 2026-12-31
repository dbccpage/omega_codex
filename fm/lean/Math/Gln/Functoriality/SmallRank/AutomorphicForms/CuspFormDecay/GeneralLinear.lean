import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Symplectic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CuspFormDecay
open SymplecticTransfer AdelicSymplecticBasics EisensteinContinuation.K EisensteinContinuation.C AdelicThetaCover
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n : ℕ}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
def θL : AdelicGL F S0 ι →* ((v : S0) → GL ι (Fv F v.1)) × GL ι (Af F S0) :=
  (MonoidHom.pi fun v => GeneralLinearGroup.map (prS v)).prodMap (MonoidHom.id _)
theorem θL_cont : Continuous (θL : AdelicGL F S0 ι → _) :=
  (continuous_pi fun v => glMap_cont ((continuous_apply v).comp continuous_snd)).prodMap continuous_id
theorem θL_R {y : AdelicGL F S0 ι} (h : y ∈ ArchimedeanSubgroupGL ι F S0) : θL y = 1 :=
  Prod.ext (funext fun v => Units.ext (Matrix.ext fun a b => by
    have := congrFun (congrArg (fun g : GL ι _ => g.val a b) (mem_archimedeanSubgroupGL_iff.1 h).1) v
    refine Eq.trans this ?_
    simp only [Units.val_one, one_apply, Prod.fst_one, Pi.one_apply]; split_ifs <;> rfl)) (mem_archimedeanSubgroupGL_iff.1 h).2
theorem nhds_L : Tendsto id (comap (fun g : AdelicGL F S0 ι => (matL g, θL g)) (𝓝 (matL (1 : AdelicGL F S0 ι), 1))) (𝓝 1) := by
  set 𝓕 := comap (fun g : AdelicGL F S0 ι => (matL g, θL g)) (𝓝 (matL (1 : AdelicGL F S0 ι), 1))
  have t0 : Tendsto (fun g : AdelicGL F S0 ι => (matL g, θL g)) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι), 1)) := tendsto_comap
  obtain ⟨t1, t2⟩ := (Prod.tendsto_iff _ _).1 t0
  have o1 : ∀ w, of (matL (1 : AdelicGL F S0 ι) w) = 1 := fun w => Matrix.ext fun a b => by
    simp only [matL, of_apply, Prod.fst_one, Units.val_one, one_apply]; split_ifs <;> rfl
  have t3 : Tendsto (fun g : AdelicGL F S0 ι => matL g⁻¹) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι))) := tendsto_pi_nhds.2 fun w => by
    have c : ContinuousAt (Inv.inv : Matrix ι ι ℝ → _) 1 := continuousAt_matrix_inv _ (by
      rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
    have a : Tendsto (fun g : AdelicGL F S0 ι => of (matL g w)) 𝓕 (𝓝 1) := o1 w ▸ tendsto_pi_nhds.1 t1 w
    have b := c.tendsto.comp a
    rw [inv_one, ← o1 w] at b
    refine b.congr fun g => Matrix.inv_eq_left_inv ?_
    rw [← o1 w, ← inv_mul_cancel g, archimedeanEntries_mul]; rfl
  have k : ∀ f : AdelicGL F S0 ι → AdelicGL F S0 ι, Tendsto (fun g => matL (f g)) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι))) →
      Tendsto (fun g => θL (f g)) 𝓕 (𝓝 1) → Tendsto (fun y => (f y).1.val) 𝓕 (𝓝 1) := fun f h1 h2 => by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (Prod.tendsto_iff _ _).2
      ⟨tendsto_pi_nhds.2 fun w => ?_, tendsto_pi_nhds.2 fun v => ?_⟩
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 w) i) j
    · have := ((gl_entry_cont i j).tendsto _).comp (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h2) v)
      convert this using 2
      · rfl
      simp only [Units.val_one, one_apply, Prod.fst_one, Pi.one_apply]; split_ifs <;> rfl
  refine (Prod.tendsto_iff _ _).2 ⟨gl_closedEmb.isInducing.tendsto_nhds_iff.2 ((Prod.tendsto_iff _ _).2
    ⟨k id t1 t2, k (·⁻¹) t3 (by simpa using t2.inv)⟩), (continuous_snd.tendsto (1 : ((v : S0) → GL ι (Fv F v.1)) × GL ι (Af F S0))).comp t2⟩
theorem bump_L {V : Set (AdelicGL F S0 ι)} (hV : V ∈ 𝓝 1) : ∃ a : AdelicGL F S0 ι → ℝ, IsAdelicGLTestFunction (fun g => (a g : ℂ)) ∧
    Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ ∀ x, a x ≠ 0 → x ∈ V := by
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : AdelicGL F S0 ι)
  obtain ⟨U, hU, hUV⟩ := mem_comap.1 (nhds_L (inter_mem hV W1))
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨Vs, hs, Vf, hf, e2⟩ := mem_nhds_prod_iff.1 (show U2 ∈ 𝓝 (1, 1) from h2)
  rw [nhds_pi, Filter.mem_pi] at hs
  obtain ⟨Is, -, ts, hts, es⟩ := hs
  choose ms hms using fun v => exists_principalCongruenceSubgroupGL (hts v)
  obtain ⟨mf, hmf, hmf'⟩ := exists_adelicCongruenceGL_subset_of_nhds_one hf
  let J := (Subgroup.pi Set.univ fun v : S0 => PrincipalCongruenceSubgroupGL v.1 ι (ms v)).prod (KfL S0 ι mf)
  have Jo : IsOpen (J : Set (((v : S0) → GL ι (Fv F v.1)) × GL ι (Af F S0))) :=
    (isOpen_set_pi Set.finite_univ fun v _ => principalCongruenceSubgroupGL_open _).prod (isOpen_adelicCongruenceGL hmf)
  obtain ⟨f, f1, -, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) h1
  let b : AdelicGL F S0 ι → ℝ := fun g => (J : Set _).indicator 1 (θL g)
  have bJ : ∀ y z, θL y ∈ J → b (y * z) = b z := fun y z hy => by
    simp only [b, map_mul]
    by_cases hx : θL z ∈ J
    · rw [Set.indicator_of_mem (J.mul_mem hy hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left hy).1 h)), Set.indicator_of_notMem hx]
  have b01 : ∀ g, b g = 0 ∨ b g = 1 := fun g => by by_cases h : θL g ∈ J <;> simp [b, h]
  have ac : Continuous fun g => f (matL g) * b g := (f3.continuous.comp continuous_archimedeanEntries).mul
    ((IsClopen.continuous_indicator ⟨J.isClosed_of_isOpen Jo, Jo⟩ continuous_const).comp θL_cont)
  have sub : ∀ x, f (matL x) * b x ≠ 0 → x ∈ V ∩ W := fun x hx => by
    have k2 : θL x ∈ J := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
    exact hUV (e1 ⟨f1 (subset_tsupport _ (left_ne_zero_of_mul hx)),
      e2 ⟨es fun v _ => hms v _ (k2.1 v trivial), hmf' _ k2.2⟩⟩)
  have as : HasCompactSupport fun g => f (matL g) * b g :=
    HasCompactSupport.intro hW fun x hx => not_not.1 fun h => hx (sub x h).2
  refine ⟨_, ⟨Complex.continuous_ofReal.comp ac, as.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp),
    ⟨fun x => (f x : ℂ), fun g => (b g : ℂ), 1, Complex.ofRealCLM.contDiff.comp f3,
      fun g => by rcases b01 g with h | h <;> simp [h], fun y hy g => by
        simp only [bJ y g (by rw [θL_R hy]; exact one_mem _), Complex.ofReal_mul]⟩, ?_⟩, ac, as,
    fun x => mul_nonneg (f4 ⟨_, rfl⟩).1 (by rcases b01 x with h | h <;> simp [h]), by simp [f5, b],
    fun x hx => (sub x hx).1⟩
  filter_upwards [(θL_cont.tendsto' 1 1 (map_one _)).eventually (Jo.mem_nhds J.one_mem)] with y hy h1 z
  have : matL (y⁻¹ * z) = matL z := by
    have : pI (y⁻¹ * z).1 = pI z.1 := by simp [h1]
    funext w i j
    exact congrFun (congrArg (fun g : GL ι _ => g.val i j) this) w
  simp only [this, bJ y⁻¹ z (by rw [map_inv]; exact inv_mem hy)]
theorem rapidL [NeZero n] (e : Fin n ≃o ι) (e2 : E2Siegel F S0) (m : GeneralLinearMeasureData F S0 ι) {φ : G1 F S0 ι → ℂ}
    (hφ : φ ∈ C2 ((ΓL F S0 ι).subgroupOf (G1 F S0 ι)) (𝒩L F S0 ι) m.μ m.D) {α : AdelicGL F S0 ι → ℂ} (hα : IsAdelicGLTestFunction α)
    (N : ℕ) : ∃ B, ∀ g : G1 F S0 ι, ∃ γ, ‖∫ x, α x.1 * φ (g * x) ∂m.μ‖ * hL e (rationalToAdelicGL₃ γ * g.1) ^ N ≤ B := by
  have := m.haar
  exact convolution_cuspForm_rapid_decay_GL e e2 (MonoidHom.id _) continuous_id (j := (G1 F S0 ι).subtype) isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal
    (fun _ => rfl) hφ.1 hφ.2.1 hφ.2.2.2 (fun Ω hΩ => l2ModL e m hφ hΩ) hα N
theorem smL (e2 : E2Siegel F S0) : LeviSmoothingStatement F S0 := by
  intro ι _ _ _ _ m
  have := m.haar
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  refine smoother_of fun U hU => ?_
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced _ _ _).1 hU
  obtain ⟨a, ta, ac, as, a0, a1, aV⟩ := bump_L hV
  refine ⟨fun x => a x.1, ac.comp continuous_subtype_val,
    as.comp_isClosedEmbedding isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal, fun x => a0 _, a1, fun x hx => hVU (aV _ hx),
    fun φ hφ => ?_⟩
  obtain ⟨B, hB⟩ := rapidL (monoEquivOfFin ι rfl) e2 m hφ ta 0
  exact ⟨B, fun g => by simpa using hB g⟩
section
variable [NeZero n]
open E2
theorem push_le (μ' : Measure (AdelicGL F S0 (Fin n))) [μ'.IsHaarMeasure] (μ1 : Measure (NormOneAdelicGL F S0 n)) [μ1.IsHaarMeasure]
    {Ω : Set (AdelicGL F S0 (Fin n))} (hΩ : IsCompact Ω) : ∃ c : NNReal, ∀ f : NormOneAdelicGL F S0 n → ℝ≥0∞, Measurable f →
      ∫⁻ x in Ω, f (pj x) ∂μ' ≤ c * ∫⁻ y in pj '' Ω, f y ∂μ1 := by
  obtain ⟨T, hT⟩ := hΩ.exists_bound_of_continuousOn continuous_tA.continuousOn
  let S : Set (AdelicGL F S0 (Fin n)) := tA ⁻¹' Set.Icc (-T) T
  have pm : Measurable (pj : AdelicGL F S0 (Fin n) → NormOneAdelicGL F S0 n) := continuous_normOneProjection₂.measurable
  let la : Measure (NormOneAdelicGL F S0 n) := (μ'.restrict S).map pj
  have ev : ∀ A, MeasurableSet A → la A = μ' (pj ⁻¹' A ∩ S) := fun A hA => by
    rw [Measure.map_apply pm hA, Measure.restrict_apply (pm hA)]
  have : la.IsMulLeftInvariant := (forall_measure_preimage_mul_iff _).1 fun g A hA => by
    rw [ev _ hA, ev _ (measurable_const_mul g hA), ← measure_preimage_mul μ' g.1 (pj ⁻¹' A ∩ S)]
    congr 1; ext x; simp [S, normOneProjection_mul, normOneProjection_coe, tA_mul_eq_add, tA_normOne_eq_zero]
  have : IsFiniteMeasureOnCompacts la := ⟨fun K hK => by
    rw [ev _ hK.measurableSet]
    refine (measure_mono fun x hx => ?_).trans_lt ((((isCompact_Icc (a := -T) (b := T)).image continuous_splitCenter).mul
      (hK.image continuous_subtype_val))).measure_lt_top
    exact ⟨_, ⟨tA x, hx.2, rfl⟩, _, ⟨pj x, hx.1, rfl⟩, by simp [normOneProjection_val, ← mul_assoc, ← splitCenter_add, splitCenter_zero]⟩⟩
  have hm := (hΩ.image continuous_normOneProjection₂).measurableSet
  refine ⟨Measure.haarScalarFactor la μ1, fun f hf => ?_⟩
  have e := Measure.isMulLeftInvariant_eq_smul la μ1
  calc _ ≤ ∫⁻ x in S, (pj '' Ω).indicator f (pj x) ∂μ' := by
        refine le_trans (le_of_eq (setLIntegral_congr_fun hΩ.measurableSet fun x hx => ?_))
          (lintegral_mono_set fun x hx => abs_le.1 (hT x hx))
        exact (Set.indicator_of_mem (Set.mem_image_of_mem _ hx) f).symm
    _ = ∫⁻ y, (pj '' Ω).indicator f y ∂la := (lintegral_map (hf.indicator hm) pm).symm
    _ = _ := by
      conv_lhs => rw [e]
      rw [lintegral_smul_measure, lintegral_indicator hm]; rfl
theorem isAdelicGLTestFunction_mul_indicator {η : GL (Fin n) (RR F S0) → ℂ} (hη : Test η) {J : Subgroup (FiniteAdelicGL₅ F S0 n)}
    (Jo : IsOpen (J : Set (FiniteAdelicGL₅ F S0 n))) (Jc : IsCompact (J : Set (FiniteAdelicGL₅ F S0 n))) :
    IsAdelicGLTestFunction fun x : AdelicGL F S0 (Fin n) => η x.1 * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 x.2 := by
  obtain ⟨hc, hs, ⟨η₁, η₂, hη₁, hη⟩, J1, hJ, hJ'⟩ := hη
  have i1 : ∀ x, ‖(J : Set (FiniteAdelicGL₅ F S0 n)).indicator (1 : FiniteAdelicGL₅ F S0 n → ℂ) x‖ ≤ 1 := fun x => by
    by_cases h : x ∈ J <;> simp [h]
  refine ⟨(hc.comp continuous_fst).mul ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp
    continuous_snd), HasCompactSupport.intro (hs.prod Jc) fun x hx => not_not.1 fun h => hx
      ⟨subset_tsupport _ (left_ne_zero_of_mul h), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)⟩, ?_, ?_⟩
  · by_cases h0 : ∃ h0, η h0 ≠ 0
    · obtain ⟨h0, h0'⟩ := h0
      obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
      have h1 : η₁ (fun w i j => (h0.val i j).1 w) ≠ 0 := fun e => h0' (by rw [hη]; exact mul_eq_zero_of_left e _)
      refine ⟨η₁, fun h => (η₂ fun v a b => (h.1.val a b).2 v) * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 h.2,
        C / ‖η₁ fun w i j => (h0.val i j).1 w‖, hη₁, fun h => ?_, fun x hx h => ?_⟩
      · obtain ⟨g, g1, g2⟩ := IteratedFiniteDifferences.exists_mix h0 h.1
        have := hC g
        rw [hη, norm_mul] at this
        simp only [g1, g2] at this
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (i1 _)).trans ?_
        rw [le_div_iff₀ (norm_pos_iff.2 h1), mul_comm]; exact this
      · have e : pS (x * h).1 = pS h.1 := by simp [(mem_archimedeanSubgroupGL_iff.1 hx).1]
        have e2 : (x * h).2 = h.2 := by simp [(mem_archimedeanSubgroupGL_iff.1 hx).2]
        simp only [e2]
        rw [hη, mul_assoc]; congr 3; funext v a b
        exact congrArg (fun g : GL (Fin n) ((v : S0) → Fv F v.1) => g.val a b v) e
    · exact ⟨0, 0, 0, contDiff_const, by simp, fun x _ h => by simp [not_not.1 (not_exists.1 h0 _)]⟩
  · have h1 := (continuous_fst.tendsto (1 : AdelicGL F S0 (Fin n))).eventually (eventually_nhdsWithin_iff.1 hJ')
    have h2 := (continuous_snd.tendsto (1 : AdelicGL F S0 (Fin n))).eventually (Jo.mem_nhds J.one_mem)
    filter_upwards [h1, h2] with w hw1 hw2 hw z
    have hj : w.1 ∈ J1 := hw1 (congrArg Units.val hw)
    rw [Prod.fst_mul, Prod.fst_inv, hJ _ (inv_mem hj), Prod.snd_mul, Prod.snd_inv]
    congr 1
    by_cases hx : z.2 ∈ J
    · rw [Set.indicator_of_mem (J.mul_mem (J.inv_mem hw2) hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left (J.inv_mem hw2)).1 h)),
        Set.indicator_of_notMem hx]
theorem haar_prod_inst {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [LocallyCompactSpace G'] [MeasurableSpace G'] [BorelSpace G'] [SecondCountableTopology G']
    (μ : Measure G) (ν : Measure G') [μ.IsHaarMeasure] [ν.IsHaarMeasure] : (μ.prod ν).IsHaarMeasure := inferInstance
theorem rapid_conv (e2 : E2Siegel F S0) (l : GeneralLinearMeasureData F S0 (Fin n)) (μ : Measure (GL (Fin n) (RR F S0))) [μ.IsHaarMeasure]
    {φ : NormOneAdelicGL F S0 n → ℂ} (hφ : φ ∈ C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.μ l.D)
    (hs : FinSmooth (ex φ)) {η} (hη : Test η) (N : ℕ) : ∃ B, ∀ g : NormOneAdelicGL F S0 n, ∃ γ,
      ‖conv μ (ex φ) η g.1‖ * (1 + htA (mA (rationalToAdelicGL₃ γ * g.1))) ^ N ≤ B := by
  have := l.haar
  obtain ⟨mf, hmf, hmf'⟩ := exists_adelicCongruenceGL_subset_of_nhds_one (hs.mem_nhds (show rt (1, 1) (ex φ) = ex φ from rightTranslate_one₃ _))
  have Jo := isOpen_adelicCongruenceGL (ι := Fin n) hmf
  have Jc := isCompact_adelicCongruenceGL (ι := Fin n) mf
  set J := KfL S0 (Fin n) mf
  have tα := isAdelicGLTestFunction_mul_indicator hη Jo Jc
  let ν : Measure (FiniteAdelicGL₅ F S0 n) := Measure.haar
  have cΦ := ex_cont hφ.1
  have hp : (μ.prod ν).IsHaarMeasure := haar_prod_inst μ ν
  obtain ⟨B, hB⟩ := convolution_cuspForm_rapid_decay_GL (OrderIso.refl _) e2 (G1 F S0 (Fin n)).subtype continuous_subtype_val (j := MonoidHom.id _)
    IsClosedEmbedding.id (fun _ => rfl) (μ := μ.prod ν) cΦ
    (fun γ hγ x => by simp only [ex, Subgroup.coe_subtype, normOneProjection_mul, normOneProjection_coe, hφ.2.1 γ hγ])
    (fun U hU ρ E q x => by simpa only [ex, Subgroup.coe_subtype, normOneProjection_mul, normOneProjection_coe] using hφ.2.2.2 U hU ρ E q _)
    (fun Ω hΩ => by
      obtain ⟨c, hc⟩ := push_le (μ.prod ν) l.μ hΩ
      obtain ⟨C, r, h⟩ := l2ModL (OrderIso.refl _) l hφ (hΩ.image continuous_normOneProjection₂)
      refine ⟨c * C, r, fun g => ?_⟩
      simp only [ex, Subgroup.coe_subtype, normOneProjection_mul, normOneProjection_coe]
      refine (hc (fun y => ‖φ (g * y)‖ₑ) (hφ.1.comp (continuous_const_mul g)).measurable.enorm).trans ?_
      rw [mul_assoc, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right (h g) _) tα N
  have J0 : 0 < ν.real J := ENNReal.toReal_pos (Jo.measure_pos ν ⟨1, J.one_mem⟩).ne' Jc.measure_lt_top.ne
  refine ⟨B / ν.real J, fun g => ?_⟩
  obtain ⟨γ, h⟩ := hB g
  refine ⟨γ, ?_⟩
  have e : cv (μ.prod ν) (fun x => η x.1 * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 x.2) (ex φ) g.1 =
      ν.real J * conv μ (ex φ) η g.1 := by
    rw [cv, integral_prod (fun x : AdelicGL F S0 (Fin n) => η x.1 * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 x.2 *
      ex φ (g.1 * x)) ((tα.1.mul (cΦ.comp (continuous_const_mul _))).integrable_of_hasCompactSupport
      tα.2.1.mul_right), conv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun h => ?_)
    have : ∀ k, η h * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 k * ex φ (g.1 * (h, k)) =
        (J : Set (FiniteAdelicGL₅ F S0 n)).indicator (fun _ => ex φ (g.1 * (h, 1)) * η h) k := fun k => by
      by_cases hk : k ∈ J
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, ← congrFun (hmf' k hk) (g.1 * (h, 1))]
        simp [rt, mul_assoc, mul_comm]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]; simp
    simp only [this]
    rw [integral_indicator Jo.measurableSet, setIntegral_const, Complex.real_smul]
  have h' : ‖cv (μ.prod ν) (fun x => η x.1 * (J : Set (FiniteAdelicGL₅ F S0 n)).indicator 1 x.2) (ex φ) g.1‖ *
    (1 + htA (mA (rationalToAdelicGL₃ γ * g.1))) ^ N ≤ B := h
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg J0.le, mul_assoc] at h'
  rwa [le_div_iff₀' J0]
end
theorem bddL1 (hn : 1 ≤ n) (e2 : E2Siegel F S0) (l : LeviMeasureData F S0 n) : SquareIntegrableCuspFormBound l := by
  intro μ hμ φ hφ hs η hη
  have : NeZero n := ⟨by omega⟩
  obtain ⟨B, hB⟩ := rapid_conv e2 l.m μ hφ hs hη 0
  refine ⟨B, fun a => ?_⟩
  obtain ⟨γ, h⟩ := hB (pj a)
  simpa [conv, ex, E2.normOneProjection_mul, E2.normOneProjection_coe] using h
end LocalHarmonicAnalysis.CuspFormDecay
end
end
section
open NumberField
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem cuspForm_rapid_decay_symplectic (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : EisensteinContinuation.C.SymplecticReductionTheory (F := F) S0 n) : SymplecticCuspidalDecay m := CuspFormDecay.symplectic_cuspForm_decay m hn hs
theorem l2Mod (m : SymplecticMeasureData F S0 n) : CuspidalL2LocallyModerate m := CuspFormDecay.l2Mod m
theorem testA' {α : GA F S0 n → ℂ} (h : IsAdelicTestFunction α) : IsJointlySmoothTestFunction α := CuspFormDecay.testA' h
theorem inCuspBdd (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : EisensteinContinuation.C.SymplecticReductionTheory (F := F) S0 n) : InCuspBdd m :=
  CuspFormDecay.inCuspBdd m hn hs
theorem smG (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : EisensteinContinuation.C.SymplecticReductionTheory (F := F) S0 n) : SmG m := CuspFormDecay.smG m hn hs
theorem smL (e2 : E2Siegel F S0) : LeviSmoothingStatement F S0 := CuspFormDecay.smL e2
theorem bddL1 (hn : 1 ≤ n) (e2 : E2Siegel F S0) (l : LeviMeasureData F S0 n) : SquareIntegrableCuspFormBound l := CuspFormDecay.bddL1 hn e2 l
end LocalHarmonicAnalysis
end
