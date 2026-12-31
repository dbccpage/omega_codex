import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PoissonSummation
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
def actContinuousAddEquiv (g : GA K ι) : AdelicRowVector K ι ≃ₜ+ AdelicRowVector K ι where
  toFun x := act x g
  invFun x := act x g⁻¹
  left_inv x := act_inv x g
  right_inv x := act_inv' x g
  map_add' x y := act_add x y g
  continuous_toFun := act_cont continuous_id continuous_const
  continuous_invFun := act_cont continuous_id continuous_const
instance : SigmaFinite (μV K ι) := by unfold μV; infer_instance
instance : (μV K ι).Regular := by
  obtain ⟨B, hB, h0⟩ := exists_compact_mem_nhds (0 : AdelicRowVector K ι)
  exact Measure.regular_of_isAddLeftInvariant hB ⟨0, mem_interior_iff_mem_nhds.2 h0⟩ hB.measure_lt_top.ne
def Δ (g : GA K ι) : ℝ := addEquivAddHaarChar (actContinuousAddEquiv g)
theorem Δ_pre (g : GA K ι) (X : Set (AdelicRowVector K ι)) : Δ g * (μV K ι).real ((fun x => act x g) ⁻¹' X) = (μV K ι).real X := by
  rw [Measure.real, Measure.real, ← addEquivAddHaarChar_smul_preimage (μV K ι) (X := X) (actContinuousAddEquiv g), ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul]; rfl
theorem Δ_mul (a b : GA K ι) : Δ (a * b) = Δ a * Δ b := by
  rw [Δ, show actContinuousAddEquiv (a * b) = (actContinuousAddEquiv a).trans (actContinuousAddEquiv b) from ContinuousAddEquiv.ext fun x => act_mul x a b,
    addEquivAddHaarChar_trans, NNReal.coe_mul]; rfl
theorem Δ_pos (a : GA K ι) : 0 < Δ a := addEquivAddHaarChar_pos _
theorem Δ_rat (γ : GL ι K) : Δ (rationalToAdelicGL₄ K ι γ) = 1 := by
  simpa [Measure.real, rat_vol, measure_DV_eq_one] using Δ_pre (rationalToAdelicGL₄ K ι γ) (AdelicVectorFundamentalDomain K ι)
theorem Δ_diag {g : GA K ι} {t : ι → ℝ} (h : adelicMatrixHom₂ g = Matrix.diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) :
    Δ g = Real.exp (dK K * ∑ i, t i) := by
  have := Δ_pre g (AdelicVectorFundamentalDomain K ι)
  have e : (fun x => act x g) ⁻¹' AdelicVectorFundamentalDomain K ι =
      univ.pi fun i => ((Real.exp (t i) • ·) ⁻¹' ZSpan.fundamentalDomain (bR K)) ×ˢ IntegralFiniteAdeles₃ K := by
    ext x
    refine forall₂_congr fun i _ => ?_
    show (x ᵥ* adelicMatrixHom₂ g) i ∈ AdeleFundamentalDomain K ↔ _
    rw [h, vecMul_diagonal, mul_comm]
    refine and_congr ?_ (by rw [LocalHarmonicAnalysis.FlathNumberField.e_snd])
    rw [Prod.fst_mul, LocalHarmonicAnalysis.FlathNumberField.eA, ← Algebra.smul_def]; rfl
  rw [e, Measure.real, Measure.real, measure_DV_eq_one, μV, Measure.pi_pi] at this
  simp only [Measure.prod_prod, μF_one, Measure.addHaar_preimage_smul _ (Real.exp_ne_zero _), μR_one, mul_one, finrank_archimedeanAlgebra,
    ENNReal.toReal_prod, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_neg, Real.abs_exp,
    ← Real.exp_sum, ENNReal.toReal_one, Finset.sum_neg_distrib, ← Finset.mul_sum] at this
  rw [Real.exp_neg, mul_inv_eq_one₀ (Real.exp_ne_zero _)] at this
  exact this
theorem Δ_bd {S : Set (GA K ι)} (hS : IsCompact S) : ∃ c, ∀ g ∈ S, Δ g ≤ c := by
  obtain ⟨B, hB, h0⟩ := exists_compact_mem_nhds (0 : AdelicRowVector K ι)
  have hX := (hB.prod hS).image (act_cont continuous_fst continuous_snd)
  have p : 0 < (μV K ι).real B := ENNReal.toReal_pos ((μV K ι).measure_pos_of_mem_nhds h0).ne' hB.measure_lt_top.ne
  refine ⟨_, fun g hg => (le_div_iff₀ p).2 (le_trans ?_ (Δ_pre g ((fun p : AdelicRowVector K ι × GA K ι => act p.1 p.2) '' B ×ˢ S)).le)⟩
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ⟨(x, g), ⟨hx, hg⟩, rfl⟩)
    ((actContinuousAddEquiv g).toHomeomorph.isCompact_preimage.2 hX).measure_lt_top.ne) (Δ_pos g).le
theorem hom_triv {G : Type*} [Group G] (φ : G → ℝ) (hm : ∀ a b, φ (a * b) = φ a * φ b) (h0 : ∀ a, 0 < φ a) {c : ℝ}
    (hc : ∀ a, φ a ≤ c) (a : G) : φ a = 1 := by
  have h1 : φ 1 = 1 := mul_left_cancel₀ (h0 1).ne' (by rw [← hm, mul_one, mul_one])
  have le : ∀ a, φ a ≤ 1 := fun a => not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c h
    have : φ (a ^ n) = φ a ^ n := map_pow (⟨⟨φ, h1⟩, hm⟩ : G →* ℝ) a n
    linarith [hc (a ^ n)]
  have := hm a a⁻¹
  rw [mul_inv_cancel, h1] at this
  nlinarith [le a, le a⁻¹, h0 a, h0 a⁻¹]
open scoped Pointwise in
theorem Δ_eq (g : GA K ι) : Δ g = ad g := by
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let r : ∀ (A : Type) [CommRing A], GL (Fin n) A ≃* GL ι A := fun A _ => Units.mapEquiv (reindexRingEquiv A e).toMulEquiv
  let j : GL (Fin n) (AdeleRingProduct K) → GA K ι := fun u => LocalHarmonicAnalysis.FlathNumberField.tG (r _ u)
  have jm : ∀ a b, j (a * b) = j a * j b := fun a b => vG_injective (by
    rw [map_mul]; exact congrArg Units.val (map_mul (r _) a b))
  have jc : Continuous j := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_reindex e e, Units.continuous_coe_inv.matrix_reindex e e⟩)
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨ω, E, c, h1, h2, -, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) ⟨_, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hS := (h1.union ((h2.image LocalHarmonicAnalysis.Red.continuous_dU).mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ))).image jc
  obtain ⟨b, hb⟩ := Δ_bd hS
  obtain ⟨b', hb'⟩ := hS.bddAbove_image (ad_cont.inv₀ fun g => (ad_pos g).ne').continuousOn
  let φ := fun u => Δ (j u) * (ad (j u))⁻¹
  have m : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by simp only [φ, jm, Δ_mul, ad_mul]; ring
  have p : ∀ a, 0 < φ a := fun a => mul_pos (Δ_pos _) (inv_pos.2 (ad_pos _))
  have bd : ∀ u ∈ ω ∪ LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n) : Set _), φ u ≤ b * b' := fun u hu =>
    mul_le_mul (hb _ ⟨u, hu, rfl⟩) (hb' ⟨_, ⟨u, hu, rfl⟩, rfl⟩) (inv_pos.2 (ad_pos _)).le ((Δ_pos _).le.trans (hb _ ⟨u, hu, rfl⟩))
  have := hom_triv φ m p (c := b * b' * (b * b')) (fun g => by
    obtain ⟨γ, u, hu, t, d, hd, k, hk, -, h⟩ := h4 g
    have a := congrArg φ h
    have a1 : φ ((LocalHarmonicAnalysis.FlathNumberField.adK χ).rat γ) = 1 := by
      have : j ((LocalHarmonicAnalysis.FlathNumberField.adK χ).rat γ) = rationalToAdelicGL₄ K ι (r _ γ) := vG_injective rfl
      simp only [φ, this, Δ_rat, ad_rat, inv_one, mul_one]
    have a2 : φ (LocalHarmonicAnalysis.FlathNumberField.aT t) = 1 := by
      have h : adelicMatrixHom₂ (j (LocalHarmonicAnalysis.FlathNumberField.aT t)) = Matrix.diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t (e.symm i)) :=
        submatrix_diagonal_equiv (fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) e.symm
      have : adelicDet (j (LocalHarmonicAnalysis.FlathNumberField.aT t)) = aI (∑ i, t (e.symm i)) := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
        rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]
        refine (congrArg det h).trans ?_
        rw [det_diagonal]
        exact Finset.induction_on Finset.univ (by simp [LocalHarmonicAnalysis.FlathNumberField.e_zero]) fun a s ha ih => by
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LocalHarmonicAnalysis.FlathNumberField.e_add])
      simp only [φ, Δ_diag h, ad, this, ideleNorm_archimedeanScalar, mul_inv_cancel₀ (Real.exp_ne_zero _)]
    rw [m, a1, one_mul, m, m, a2, mul_one] at a
    rw [a]
    exact mul_le_mul (bd _ (.inl hu)) (bd _ (.inr ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩)) (p _).le ((p _).le.trans (bd _ (.inl hu))))
    ((r _).symm (jG g))
  simp only [φ, j, MulEquiv.apply_symm_apply, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self] at this
  exact (mul_inv_eq_one₀ (ad_pos g).ne').1 this
theorem int_act (f : AdelicRowVector K ι → ℂ) (g : GA K ι) : ∫ x, f (act x g) ∂μV K ι = (ad g : ℂ)⁻¹ * ∫ x, f x ∂μV K ι := by
  have h := addEquivAddHaarChar_smul_map (μV K ι) (actContinuousAddEquiv g)
  rw [eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (ad_pos g).ne'), ← Δ_eq]
  conv_rhs => rw [← h, integral_smul_nnreal_measure]
  exact congrArg _ ((actContinuousAddEquiv g).toHomeomorph.measurableEmbedding.integral_map f).symm
theorem fourier_comp_act (Φ : AdelicRowVector K ι → ℂ) (g : GA K ι) (y : AdelicRowVector K ι) :
    FT (fun x => Φ (act x g)) y = (ad g : ℂ)⁻¹ * FT Φ (act y (iT g)) := by
  rw [FT, FT, ← int_act]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [dot_act, ← act_mul, ← adelicInvTranspose_mul, mul_inv_cancel, adelicInvTranspose_one, act_one]
variable {N N' : ℕ} {k C C' : ℝ} {Φ : AdelicRowVector K ι → ℂ}
theorem Bd.act (h : Bd N k C Φ) (hN : 0 < N) (hk : 0 ≤ k) (g : GA K ι) : ∃ N' C', 0 < N' ∧ Bd N' k C' fun y => Φ (act y g) := by
  simpa only [zero_add] using h.tr hN hk 0 g
theorem Bd.smul (h : Bd N k C Φ) (a : ℂ) : Bd N k (‖a‖ * C) fun x => a * Φ x :=
  h.of_le (norm_nonneg _) fun x => (norm_mul _ _).le
theorem Bd.sum_act (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) : Summable fun ξ => Φ (RankinSelbergTheory.act (rv ξ) g) :=
  let ⟨_, _, a, b⟩ := h.act hN (zero_le_nd.trans hk.le) g; b.sum a hk
theorem poisson (hc : Continuous Φ) (h : Bd N k C Φ) (h' : Bd N' k C' (FT Φ)) (hN : 0 < N) (hN' : 0 < N') (hk : nd K ι < k)
    (g : GA K ι) : ∑' ξ, Φ (act (rv ξ) g) = (ad g : ℂ)⁻¹ * ∑' ξ, FT Φ (act (rv ξ) (iT g)) := by
  obtain ⟨M, A, M0, hM⟩ := h.act hN (zero_le_nd.trans hk.le) g
  have := poisson0 (Φ := fun x => Φ (act x g)) (hc.comp (act_cont continuous_id continuous_const)) hM M0 hk (by
    simp only [fourier_comp_act]; exact (h'.sum_act hN' hk _).mul_left _)
  simpa only [fourier_comp_act, tsum_mul_left] using this
theorem th_eq (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) : ∑' ξ, Φ (act (rv ξ) g) = Φ 0 + th Φ g := by
  rw [← Summable.tsum_add_tsum_compl (s := {0}) ((h.sum_act hN hk g).subtype _) ((h.sum_act hN hk g).subtype _), tsum_singleton 0 fun ξ => Φ (act (rv ξ) g), rationalVector_zero₂, act_zero]
  rfl
theorem th_poisson (hc : Continuous Φ) (h : Bd N k C Φ) (h' : Bd N' k C' (FT Φ)) (hN : 0 < N) (hN' : 0 < N') (hk : nd K ι < k)
    (g : GA K ι) : th Φ g = (ad g : ℂ)⁻¹ * (th (FT Φ) (iT g) + FT Φ 0) - Φ 0 := by
  have := poisson hc h h' hN hN' hk g
  rw [th_eq h hN hk, th_eq h' hN' hk] at this
  linear_combination this
theorem th_rat (Φ : AdelicRowVector K ι → ℂ) (γ : GL ι K) (g : GA K ι) : th Φ (rationalToAdelicGL₄ K ι γ * g) = th Φ g := by
  simp only [th, act_mul, act_rat]
  exact (Equiv.subtypeEquiv (p := fun ξ : ι → K => ξ ≠ 0) (q := fun ξ : ι → K => ξ ≠ 0)
    ⟨(· ᵥ* γ.val), (· ᵥ* (γ⁻¹).val), fun _ => by simp, fun _ => by simp⟩ fun ξ => not_congr
      ⟨fun e => by simp [e], fun e => by simpa using congrArg (· ᵥ* (γ⁻¹).val) e⟩).tsum_eq fun ξ => Φ (act (rv ξ.1) g)
theorem th_act (Φ : AdelicRowVector K ι → ℂ) (g h : GA K ι) : th Φ (g * h) = th (fun x => Φ (act x h)) g := by simp only [th, act_mul]
theorem th_neg (Φ : AdelicRowVector K ι → ℂ) (g : GA K ι) : th (fun x => Φ (-x)) g = th Φ g := by
  simp only [th, ← act_neg, ← rv_map_neg]
  exact (Equiv.subtypeEquiv (p := fun ξ : ι → K => ξ ≠ 0) (q := fun ξ : ι → K => ξ ≠ 0) (Equiv.neg _)
    fun ξ => neg_ne_zero.symm).tsum_eq fun ξ => Φ (act (rv ξ.1) g)
section fam
variable {X : Type*} [TopologicalSpace X] {F : X → AdelicRowVector K ι → ℂ}
def Fam (k : ℝ) (F : X → AdelicRowVector K ι → ℂ) : Prop := Continuous (Function.uncurry F) ∧
  ∀ p, ∃ N C, 0 < N ∧ ∀ᶠ q in 𝓝 p, Bd N k C (F q)
theorem Fam.const (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) : Fam k fun _ : X => Φ :=
  ⟨hc.comp continuous_snd, fun _ => ⟨N, C, hN, .of_forall fun _ => h⟩⟩
theorem Fam.comp (h : Fam k F) {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) : Fam k fun y => F (f y) :=
  ⟨h.1.comp (hf.prodMap continuous_id), fun p => let ⟨N, C, a, b⟩ := h.2 (f p); ⟨N, C, a, hf.continuousAt.eventually b⟩⟩
theorem th_cont (h : Fam k F) (hk : nd K ι < k) {γ : X → GA K ι} (hγ : Continuous γ) : Continuous fun p => th (F p) (γ p) :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨N, C, hN, e⟩ := h.2 p
    obtain ⟨S, hS, e'⟩ := exists_compact_mem_nhds (γ p)
    obtain ⟨u, hu, h'⟩ := maj hN hk C hS (isCompact_singleton (x := 0))
    exact (continuousOn_tsum (fun ξ => (h.1.comp (continuous_id.prodMk (act_cont continuous_const hγ))).continuousOn)
      (hu.subtype _) fun ξ q hq => by have := h' _ hq.1 _ hq.2 0 rfl ξ.1; rwa [zero_add] at this).continuousAt
      (inter_mem e (hγ.continuousAt.eventually e'))
theorem continuous_fourier_family [FirstCountableTopology X] (h : Fam k F) (hk : nd K ι < k) : Continuous (Function.uncurry fun p => FT (F p)) :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨N, C, hN, e⟩ := h.2 p.1
    have c : Continuous fun z : (X × AdelicRowVector K ι) × AdelicRowVector K ι => F z.1.1 z.2 * χK K (z.2 ⬝ᵥ z.1.2) :=
      (h.1.comp (continuous_fst.fst.prodMk continuous_snd)).mul (χ_cont continuous_snd continuous_fst.snd)
    refine continuousAt_of_dominated (F := fun (q : X × AdelicRowVector K ι) x => F q.1 x * χK K (x ⬝ᵥ q.2))
      (bound := fun x => C * wt N k x) (.of_forall fun q => ?_) ?_ ((wt_int hN hk).const_mul C) (.of_forall fun x => ?_)
    · exact (c.comp (Continuous.prodMk_right q)).aestronglyMeasurable
    · exact (continuous_fst.continuousAt.eventually e).mono fun q hq => .of_forall fun x => (hq.chi (· ⬝ᵥ q.2)).le x
    · exact (c.comp (Continuous.prodMk_left x)).continuousAt
end fam
theorem Rap.act (h : Rap Φ) (g : GA K ι) : Rap fun x => Φ (act x g) := by
  obtain ⟨hc, N, hN, h⟩ := h
  obtain ⟨A, M, -, M0, e⟩ := bd_tr (isCompact_singleton (x := g)) (isCompact_singleton (x := (0 : AdelicRowVector K ι)))
  refine ⟨hc.comp (act_cont continuous_id continuous_const), N * M, mul_pos hN M0, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h |k|
  exact ⟨_, by simpa only [zero_add] using (e g rfl 0 rfl _ _ _ _ (abs_nonneg k) hC).mono' (le_abs_self k)⟩
theorem Rap.smul (h : Rap Φ) (a : ℂ) : Rap fun x => a * Φ x :=
  let ⟨hc, N, hN, h⟩ := h; ⟨continuous_const.mul hc, N, hN, fun k => let ⟨_, e⟩ := h k; ⟨_, e.smul a⟩⟩
theorem Rap.neg (h : Rap Φ) : Rap fun x => Φ (-x) :=
  let ⟨hc, N, hN, h⟩ := h; ⟨hc.comp continuous_neg, N, hN, fun k => let ⟨_, e⟩ := h k; ⟨_, e.neg⟩⟩
theorem Rap.add {Ψ} (h : Rap Φ) (h' : Rap Ψ) : Rap (Φ + Ψ) :=
  let ⟨hc, N, hN, h⟩ := h; let ⟨hc', M, hM, h'⟩ := h'
  ⟨hc.add hc', N * M, mul_pos hN hM, fun k => let ⟨_, e⟩ := h k; let ⟨_, e'⟩ := h' k
    ⟨_, (e.mono le_rfl le_rfl M).add (mul_comm M N ▸ e'.mono le_rfl le_rfl N)⟩⟩
theorem Rap.int (h : Rap Φ) : Integrable Φ (μV K ι) :=
  let ⟨hc, _, hN, h⟩ := h; let ⟨_, e⟩ := h (nd K ι + 1); e.int hN (lt_add_one _) hc.aestronglyMeasurable
theorem RapidDecayWithFourier.bd (h : RapidDecayWithFourier Φ) : ∃ N, 0 < N ∧ ∀ k, ∃ C, Bd N k C Φ ∧ Bd N k C (FT Φ) :=
  let ⟨⟨_, N, hN, h⟩, _, M, hM, h'⟩ := h
  ⟨N * M, mul_pos hN hM, fun k => let ⟨_, e⟩ := h k; let ⟨_, e'⟩ := h' k
    ⟨_, e.mono le_rfl (le_max_left _ _) M, mul_comm M N ▸ e'.mono le_rfl (le_max_right _ _) N⟩⟩
theorem RapidDecayWithFourier.inv (h : RapidDecayWithFourier Φ) : FT (FT Φ) = fun x => Φ (-x) := funext fun x => by
  obtain ⟨N, hN, e⟩ := h.bd
  obtain ⟨C, a, b⟩ := e (nd K ι + 1)
  rw [← adelic_fourier_inversion h.1.1 a b hN hN (lt_add_one _), neg_neg]
theorem RapidDecayWithFourier.ft (h : RapidDecayWithFourier Φ) : RapidDecayWithFourier (FT Φ) := ⟨h.2, h.inv ▸ h.1.neg⟩
theorem RapidDecayWithFourier.act (h : RapidDecayWithFourier Φ) (g : GA K ι) : RapidDecayWithFourier fun x => Φ (act x g) :=
  ⟨h.1.act g, by rw [funext (fourier_comp_act Φ g)]; exact (h.2.act _).smul _⟩
theorem fourier_const_mul₂ (Φ : AdelicRowVector K ι → ℂ) (a : ℂ) : FT (fun x => a * Φ x) = fun y => a * FT Φ y := funext fun y => by
  simp only [FT, mul_assoc, integral_const_mul]
theorem adelicFourierTransform_add {Ψ} (h : Integrable Φ (μV K ι)) (h' : Integrable Ψ (μV K ι)) : FT (Φ + Ψ) = FT Φ + FT Ψ := funext fun y => by
  have k : ∀ f : AdelicRowVector K ι → ℂ, Integrable f (μV K ι) → Integrable (fun x => f x * χK K (x ⬝ᵥ y)) (μV K ι) := fun f hf =>
    hf.mul_bdd (c := 1) (χ_cont continuous_id continuous_const).aestronglyMeasurable (.of_forall fun x => (psK.nrm _).le)
  simp only [FT, Pi.add_apply, add_mul, integral_add (k _ h) (k _ h')]
theorem RapidDecayWithFourier.smul (h : RapidDecayWithFourier Φ) (a : ℂ) : RapidDecayWithFourier fun x => a * Φ x := ⟨h.1.smul a, fourier_const_mul₂ Φ a ▸ h.2.smul a⟩
theorem RapidDecayWithFourier.add {Ψ} (h : RapidDecayWithFourier Φ) (h' : RapidDecayWithFourier Ψ) : RapidDecayWithFourier (Φ + Ψ) := ⟨h.1.add h'.1, adelicFourierTransform_add h.1.int h'.1.int ▸ h.2.add h'.2⟩
theorem RapidDecayWithFourier.poisson (h : RapidDecayWithFourier Φ) (g : GA K ι) :
    ∑' ξ, Φ (RankinSelbergTheory.act (rv ξ) g) = (ad g : ℂ)⁻¹ * ∑' ξ, FT Φ (RankinSelbergTheory.act (rv ξ) (iT g)) :=
  let ⟨_, hN, e⟩ := h.bd; let ⟨_, a, b⟩ := e (nd K ι + 1); RankinSelbergTheory.poisson h.1.1 a b hN hN (lt_add_one _) g
end RankinSelbergTheory
