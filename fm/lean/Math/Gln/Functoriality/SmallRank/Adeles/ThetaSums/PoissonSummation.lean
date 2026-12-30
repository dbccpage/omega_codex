import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
@[reducible] def ra : AddAction (ι → K) (AdelicRowVector K ι) where
  vadd ξ x := rv ξ + x
  zero_vadd x := by show rv 0 + x = x; rw [rationalVector_zero₂, zero_add]
  add_vadd a b x := by show rv (a + b) + x = rv a + (rv b + x); rw [rationalVector_add₃, add_assoc]
attribute [local instance] ra
instance : BorelSpace (AdelicRowVector K ι) := inferInstance
instance : MeasurableAdd (AdelicRowVector K ι) := inferInstance
local instance : MeasurableConstVAdd (ι → K) (AdelicRowVector K ι) := ⟨fun ξ => measurable_const_add (rv ξ)⟩
local instance (μ : Measure (AdelicRowVector K ι)) [μ.IsAddLeftInvariant] : VAddInvariantMeasure (ι → K) (AdelicRowVector K ι) μ :=
  ⟨fun ξ s _ => measure_preimage_add μ (rv ξ) s⟩
variable (K) in
def AdeleFundamentalDomain : Set (AdeleRingProduct K) := ZSpan.fundamentalDomain (bR K) ×ˢ IntegralFiniteAdeles₃ K
variable (K ι) in
def AdelicVectorFundamentalDomain : Set (AdelicRowVector K ι) := univ.pi fun _ => AdeleFundamentalDomain K
theorem existsUnique_add_mem_DA (x : AdeleRingProduct K) : ∃! q, φK K q + x ∈ AdeleFundamentalDomain K := by
  have sp : ∀ a : 𝓞 K, (φK K a).1 ∈ Submodule.span ℤ (range (bR K)) := fun a =>
    (mixedEmbedding.mem_span_latticeBasis K).2 ⟨a, rfl⟩
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f (-x.2)
  obtain ⟨z, hz, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (bR K) (φK K q + x).1
  obtain ⟨a, ha⟩ := (mixedEmbedding.mem_span_latticeBasis K).1 z.2
  have ha : (φK K a).1 = z := ha
  refine existsUnique_of_exists_of_unique ⟨a + q, ?_, ?_⟩ fun q q' h h' => ?_
  · rw [map_add, add_assoc, Prod.fst_add, ha]; exact hz
  · rw [map_add, add_assoc, Prod.snd_add]
    exact add_mem (fun v => SymplecticTransfer.norm_toCompletion_integer_le_one a) fun v => by simpa [φK, ev_alg] using hq v
  · obtain ⟨a, ha⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (q := q - q') fun v => by simpa [φK, ev_alg] using sub_mem h.2 h'.2 v
    have := (ZSpan.exist_unique_vadd_mem_fundamentalDomain (bR K) (φK K q' + x).1).unique (y₁ := ⟨_, sp a⟩) (y₂ := 0)
      (by
        show (φK K a + (φK K q' + x)).1 ∈ _
        rw [ha, map_sub, ← add_assoc, sub_add_cancel]; exact h.1) (by simpa using h'.1)
    have : (a : K) = 0 := ((RingHom.fst _ _).comp (φK K)).injective ((congrArg Subtype.val this).trans (map_zero _).symm)
    rwa [ha, sub_eq_zero] at this
theorem existsUnique_add_mem_DV (x : AdelicRowVector K ι) : ∃! ξ, rv ξ + x ∈ AdelicVectorFundamentalDomain K ι := by
  choose q h1 h2 using fun i => existsUnique_add_mem_DA (x i)
  exact ⟨q, fun i _ => h1 i, fun ξ h => funext fun i => h2 i _ (h i trivial)⟩
theorem measurableSet_DV : MeasurableSet (AdelicVectorFundamentalDomain K ι) := MeasurableSet.univ_pi fun _ =>
  (ZSpan.fundamentalDomain_measurableSet _).prod isOpen_integralFiniteAdeles₄.measurableSet
theorem μF_one : μF K (IntegralFiniteAdeles₃ K) = 1 := Measure.addHaarMeasure_self
theorem μR_one : μR K (ZSpan.fundamentalDomain (bR K)) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _)]; exact (bR K).addHaar_self
theorem measure_DV_eq_one : μV K ι (AdelicVectorFundamentalDomain K ι) = 1 := by
  rw [μV, AdelicVectorFundamentalDomain, Measure.pi_pi, AdeleFundamentalDomain, Measure.prod_prod, μF_one, μR_one]; simp
theorem exists_isCompact_superset_DV : ∃ T, IsCompact T ∧ AdelicVectorFundamentalDomain K ι ⊆ T :=
  ⟨_, isCompact_univ_pi fun _ => (ZSpan.fundamentalDomain_isBounded (bR K)).isCompact_closure.prod isCompact_integralFiniteAdeles₄,
    fun x h i _ => ⟨subset_closure (h i trivial).1, (h i trivial).2⟩⟩
instance : IsProbabilityMeasure ((μV K ι).restrict (AdelicVectorFundamentalDomain K ι)) := ⟨by simp [measure_DV_eq_one]⟩
theorem fdT (μ : Measure (AdelicRowVector K ι)) (e : (ι → K) ≃ (ι → K)) {T : AdelicRowVector K ι → AdelicRowVector K ι} (hm : Measurable T)
    (hT : ∀ ξ x, T (rv ξ + x) = rv (e ξ) + T x) : IsAddFundamentalDomain (ι → K) (T ⁻¹' AdelicVectorFundamentalDomain K ι) μ :=
  .mk' (hm measurableSet_DV).nullMeasurableSet fun x => by
    obtain ⟨ξ, h1, h2⟩ := existsUnique_add_mem_DV (T x)
    refine ⟨e.symm ξ, show T (rv _ + x) ∈ _ by rwa [hT, e.apply_symm_apply], fun η h => ?_⟩
    rw [← h2 (e η) (by have : T (rv η + x) ∈ AdelicVectorFundamentalDomain K ι := h; rwa [hT] at this), e.symm_apply_apply]
theorem fdV : IsAddFundamentalDomain (ι → K) (AdelicVectorFundamentalDomain K ι) (μV K ι) := fdT _ (.refl _) measurable_id fun _ _ => rfl
theorem rat_vol (γ : GL ι K) : μV K ι ((fun x => act x (rationalToAdelicGL₄ K ι γ)) ⁻¹' AdelicVectorFundamentalDomain K ι) = 1 :=
  ((fdT _ ⟨(· ᵥ* γ.val), (· ᵥ* (γ⁻¹).val), fun _ => by simp, fun _ => by simp⟩
    (act_cont continuous_id continuous_const).measurable fun ξ x => by rw [id, act_add, act_rat]; rfl).measure_eq fdV).trans measure_DV_eq_one
theorem χ_cont {X : Type*} [TopologicalSpace X] {x y : X → AdelicRowVector K ι} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun p => χK K (x p ⬝ᵥ y p) := psK.cont.comp (hx.dotProduct hy)
theorem χ_per (a b : ι → K) (x : AdelicRowVector K ι) : χK K (rv a ⬝ᵥ (rv b + x)) = χK K (rv a ⬝ᵥ x) := by
  rw [dotProduct_add, AddChar.map_add_eq_mul, character_dotProduct_rationalVector, one_mul]
theorem orth (ξ : ι → K) : ∫ x in AdelicVectorFundamentalDomain K ι, χK K (rv ξ ⬝ᵥ x) ∂μV K ι = if ξ = 0 then 1 else 0 := by
  split_ifs with e
  · simp [e, rationalVector_zero₂]
  obtain ⟨y, hy⟩ : ∃ y, χK K (rv ξ ⬝ᵥ y) ≠ 1 := by
    by_contra! h
    refine e (funext fun i => (φK K).injective ((psK.nd _ fun y => ?_).trans (map_zero _).symm))
    simpa [rv, mul_comm] using h (Pi.single i y)
  have h := (fdT (μV K ι) (.refl _) (measurable_add_const y) fun _ _ => add_assoc _ _ _).setIntegral_eq fdV
    (f := fun x => χK K (rv ξ ⬝ᵥ (x + y))) fun η x => by
      show χK K (rv ξ ⬝ᵥ (rv η + x + y)) = _
      rw [add_assoc, χ_per]
  rw [(measurePreserving_add_right (μV K ι) y).setIntegral_preimage_emb (measurableEmbedding_addRight y)
    fun x => χK K (rv ξ ⬝ᵥ x)] at h
  simp only [dotProduct_add, AddChar.map_add_eq_mul, integral_mul_const] at h
  exact by_contra fun c => hy (mul_left_cancel₀ c (h.symm.trans (mul_one _).symm))
theorem four {a : (ι → K) → ℂ} (ha : Summable a) (e : (ι → K) → ι → K) {η} (he : ∀ ξ, e ξ = 0 ↔ ξ = η) :
    ∫ x in AdelicVectorFundamentalDomain K ι, ∑' ξ, a ξ * χK K (rv (e ξ) ⬝ᵥ x) ∂μV K ι = a η := by
  rw [← integral_tsum_of_summable_integral_norm]
  · simp only [integral_const_mul, orth, he, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  · exact fun ξ => .of_bound (continuous_const.mul (χ_cont continuous_const continuous_id)).aestronglyMeasurable ‖a ξ‖
      (.of_forall fun x => by simp [psK.nrm])
  · simpa [psK.nrm] using ha.norm
theorem mp_split : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K) ι) (μV K ι)
    ((μI K ι).prod (μf K ι)) := measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
instance : BorelSpace (ArchimedeanRowVector K ι) := inferInstance
variable {N N' : ℕ} {k C C' : ℝ} {Φ : AdelicRowVector K ι → ℂ}
theorem wt_int (hN : 0 < N) (hk : nd K ι < k) : Integrable (wt N k) (μV K ι) := by
  have c := isCompact_univ_pi fun _ : ι => isCompact_finiteAdele_level (K := K) hN
  have := (mp_split.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
    ((integrable_one_add_norm (μ := μI K ι) (finrank_archimedeanRowVector (K := K) (ι := ι) ▸ hk)).mul_prod
      ((integrable_indicator_iff c.measurableSet).2 (integrableOn_const (C := (1 : ℝ)) (μ := μf K ι) c.measure_lt_top.ne)))
  refine this.congr (.of_forall fun x => ?_)
  show (1 + ‖inf x‖) ^ (-k) * indicator _ _ (fin x) = wt N k x
  unfold wt; split_ifs with e
  · rw [indicator_of_mem (mem_univ_pi.2 fun i => by exact e i), mul_one]
  · rw [indicator_of_notMem (fun h => e fun i => by exact mem_univ_pi.1 h i), mul_zero]
theorem Bd.int (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (hc : AEStronglyMeasurable Φ (μV K ι)) :
    Integrable Φ (μV K ι) := ((wt_int hN hk).const_mul C).mono' hc (.of_forall h.le)
theorem Bd.chi (h : Bd N k C Φ) (a : AdelicRowVector K ι → AdeleRingProduct K) : Bd N k C fun x => Φ x * χK K (a x) := by
  simpa using h.of_le (Ψ := fun x => Φ x * χK K (a x)) zero_le_one fun x => by simp [psK.nrm]
theorem Bd.tr (h : Bd N k C Φ) (hN : 0 < N) (hk : 0 ≤ k) (x : AdelicRowVector K ι) (g : GA K ι) :
    ∃ N' C', 0 < N' ∧ Bd N' k C' fun y => Φ (x + act y g) :=
  let ⟨_, M, _, M0, e⟩ := bd_tr (isCompact_singleton (x := g)) (isCompact_singleton (x := x))
  ⟨_, _, mul_pos hN M0, e g rfl x rfl _ _ _ _ hk h⟩
theorem Bd.sum (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) : Summable fun ξ => Φ (rv ξ) :=
  .of_norm_bounded ((wt_sum hN hk).mul_left C) fun _ => h.le _
theorem maj (hN : 0 < N) (hk : nd K ι < k) (C : ℝ) {S : Set (GA K ι)} (hS : IsCompact S) {T : Set (AdelicRowVector K ι)} (hT : IsCompact T) :
    ∃ u : (ι → K) → ℝ, Summable u ∧ ∀ Φ, Bd N k C Φ → ∀ g ∈ S, ∀ x ∈ T, ∀ ξ, ‖Φ (x + act (rv ξ) g)‖ ≤ u ξ :=
  let ⟨_, M, _, M0, e⟩ := bd_tr hS hT
  ⟨_, (wt_sum (mul_pos hN M0) hk).mul_left _, fun Φ h g hg x hx _ => (e g hg x hx _ _ _ _ (zero_le_nd.trans hk.le) h).le _⟩
theorem integral_tsum_fundamentalDomain_eq_integral (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) :
    ∫ x in AdelicVectorFundamentalDomain K ι, ∑' ξ, Φ (rv ξ + x) ∂μV K ι = ∫ x, Φ x ∂μV K ι := by
  obtain ⟨T, hT, e⟩ := exists_isCompact_superset_DV (K := K) (ι := ι)
  obtain ⟨u, hu, h'⟩ := maj hN hk C (isCompact_singleton (x := 1)) hT
  have b : ∀ ξ, ∀ᵐ x ∂(μV K ι).restrict (AdelicVectorFundamentalDomain K ι), ‖Φ (rv ξ + x)‖ ≤ u ξ := fun ξ =>
    (ae_restrict_mem measurableSet_DV).mono fun x hx => by simpa [act_one, add_comm] using h' Φ h 1 rfl x (e hx) ξ
  rw [fdV.integral_eq_tsum'' _ (h.int hN hk hc.aestronglyMeasurable), ← integral_tsum_of_summable_integral_norm]
  · rfl
  · exact fun ξ => .of_bound (hc.comp (continuous_const_add _)).aestronglyMeasurable _ (b ξ)
  · refine hu.of_norm_bounded fun ξ => ?_
    exact (norm_integral_le_of_norm_le_const (f := fun x => ‖Φ (rv ξ + x)‖) (by simpa using b ξ)).trans_eq
      (by rw [probReal_univ, mul_one])
theorem per_cont (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) :
    Continuous fun x => ∑' ξ, Φ (rv ξ + x) := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨T, hT, e⟩ := exists_compact_mem_nhds x
  obtain ⟨u, hu, h'⟩ := maj hN hk C (isCompact_singleton (x := 1)) hT
  exact (continuousOn_tsum (fun ξ => (hc.comp (continuous_const_add _)).continuousOn) hu fun ξ x hx => by
    simpa [act_one, add_comm] using h' Φ h 1 rfl x hx ξ).continuousAt e
theorem continuous_adelicFourierTransform (h : Integrable Φ (μV K ι)) : Continuous (FT Φ) :=
  continuous_of_dominated (fun y => h.1.mul (χ_cont continuous_id continuous_const).aestronglyMeasurable)
    (fun y => .of_forall fun x => by simp [psK.nrm]) h.norm
    (.of_forall fun x => continuous_const.mul (χ_cont continuous_const continuous_id))
theorem poisson_x (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k)
    (hs : Summable fun η => FT Φ (rv η)) (x : AdelicRowVector K ι) :
    ∑' ξ, Φ (rv ξ + x) = ∑' η, FT Φ (rv η) * χK K (rv (-η) ⬝ᵥ x) := by
  let f := fun x => ∑' ξ, Φ (rv ξ + x) - ∑' η, FT Φ (rv η) * χK K (rv (-η) ⬝ᵥ x)
  have c1 := per_cont hc h hN hk
  have c2 : Continuous fun x => ∑' η, FT Φ (rv η) * χK K (rv (-η) ⬝ᵥ x) :=
    continuous_tsum (fun η => continuous_const.mul (χ_cont continuous_const continuous_id)) hs.norm
      fun η x => by simp [psK.nrm]
  have fc : Continuous f := c1.sub c2
  have fp : ∀ q x, f (rv q + x) = f x := fun q x => by
    simp only [f, χ_per, ← add_assoc, ← rationalVector_add₃]
    exact congrArg (· - _) ((Equiv.addRight q).tsum_eq fun ξ => Φ (rv ξ + x))
  obtain ⟨T, hT, e⟩ := exists_isCompact_superset_DV (K := K) (ι := ι)
  have ig : ∀ g : AdelicRowVector K ι → ℂ, Continuous g → IntegrableOn g (AdelicVectorFundamentalDomain K ι) (μV K ι) := fun g hg =>
    (hg.continuousOn.integrableOn_compact hT).mono_set e
  have z := psK.complete ((μV K ι).restrict (AdelicVectorFundamentalDomain K ι)) (p := id) (fun g hg => hg.aestronglyMeasurable) fc fp fun ξ => by
    have cc : Continuous fun x : AdelicRowVector K ι => χK K (rv ξ ⬝ᵥ x) := χ_cont continuous_const continuous_id
    show ∫ x in AdelicVectorFundamentalDomain K ι, (_ - _) * χK K (rv ξ ⬝ᵥ x) ∂μV K ι = 0
    simp only [sub_mul, id]
    rw [integral_sub (ig _ (c1.fun_mul cc)) (ig _ (c2.fun_mul cc)), sub_eq_zero]
    simp only [← tsum_mul_right, mul_assoc, ← AddChar.map_add_eq_mul, ← add_dotProduct, ← rationalVector_add₃]
    rw [four hs (fun η => -η + ξ) (η := ξ) fun η => neg_add_eq_zero]
    have := integral_tsum_fundamentalDomain_eq_integral (hc.fun_mul cc) (h.chi _) hN hk
    simp only [χ_per] at this
    rw [this]
    simp only [FT, dotProduct_comm]
  simp only [id, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at z
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ((fc.norm.pow 2).continuousOn.integrableOn_compact hT |>.mono_set e)] at z
  have o : IsOpen {x | f x ≠ 0} := isOpen_ne_fun fc continuous_const
  have m := fdV.measure_zero_of_invariant {x | f x ≠ 0} (fun q => by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    exact (fp (-q) y).congr_left.not) (by
      rw [← Measure.restrict_apply o.measurableSet]
      exact measure_mono_null (fun y hy (e : ‖f y‖ ^ 2 = 0) => hy (by simpa using e)) (ae_iff.1 z))
  exact sub_eq_zero.1 (not_not.1 fun c => (o.measure_eq_zero_iff _).1 m ▸ (show x ∈ {x | f x ≠ 0} from c) |> notMem_empty x)
theorem poisson0 (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k)
    (hs : Summable fun η => FT Φ (rv η)) : ∑' ξ, Φ (rv ξ) = ∑' η, FT Φ (rv η) := by
  simpa using poisson_x hc h hN hk hs 0
theorem fourier_translate_mul_char (Φ : AdelicRowVector K ι → ℂ) (x y w : AdelicRowVector K ι) :
    FT (fun z => Φ (x + z) * χK K (z ⬝ᵥ y)) w = FT Φ (w + y) * χK K ((w + y) ⬝ᵥ -x) := by
  rw [FT, FT, ← integral_mul_const, ← integral_add_left_eq_self (μ := μV K ι) (fun z => Φ z * χK K (z ⬝ᵥ (w + y)) * χK K ((w + y) ⬝ᵥ -x)) x]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [add_dotProduct, dotProduct_add, dotProduct_neg, dotProduct_comm x]; ring
theorem adelic_fourier_inversion (hc : Continuous Φ) (h : Bd N k C Φ) (h' : Bd N' k C' (FT Φ)) (hN : 0 < N) (hN' : 0 < N') (hk : nd K ι < k)
    (x : AdelicRowVector K ι) : FT (FT Φ) (-x) = Φ x := by
  have k0 := zero_le_nd.trans hk.le
  obtain ⟨M, A, M0, hM⟩ := h.tr hN k0 x 1
  simp only [act_one] at hM
  have fc := continuous_adelicFourierTransform (h.int hN hk hc.aestronglyMeasurable)
  rw [FT, ← integral_tsum_fundamentalDomain_eq_integral (fc.fun_mul (χ_cont continuous_id' continuous_const)) (h'.chi _) hN' hk]
  have := four (hM.sum M0 hk) id (η := 0) fun _ => Iff.rfl
  rw [rationalVector_zero₂, add_zero] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun y => ?_)
  obtain ⟨M', A', M0', hM'⟩ := (h'.chi fun w => w ⬝ᵥ -x).tr hN' k0 y 1
  simp only [act_one, add_comm y] at hM'
  have := poisson0 (Φ := fun z => Φ (x + z) * χK K (z ⬝ᵥ y))
    ((hc.comp (continuous_const_add x)).mul (χ_cont continuous_id (continuous_const (y := y))))
    (hM.chi _) M0 hk (by simp only [fourier_translate_mul_char]; exact hM'.sum M0' hk)
  simp only [fourier_translate_mul_char] at this
  exact this.symm
end RankinSelbergTheory
