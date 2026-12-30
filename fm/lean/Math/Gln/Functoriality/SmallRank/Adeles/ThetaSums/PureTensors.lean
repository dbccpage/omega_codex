import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.ForMathlib.Compatibility.ShortNames
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise FourierTransform InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem χ_split (x y : AdelicRowVector K ι) :
    χK K (x ⬝ᵥ y) = Circle.exp (2 * Real.pi * trI (inf x ⬝ᵥ inf y)) * finiteAdeleAddChar (fin x ⬝ᵥ fin y) := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, dotProduct, Prod.fst_sum, Prod.snd_sum]; rfl
theorem fourier_pure_tensor (a : ArchimedeanRowVector K ι → ℂ) (b : (ι → FiniteAdeles₄ K) → ℂ) : FT (pureTensor₃ a b) = pureTensor₃ (ArchimedeanFourierTransform₂ a) (Ff b) := funext fun y => by
  rw [pureTensor₃, ArchimedeanFourierTransform₂, Ff, ← integral_prod_mul, ← mp_split.integral_comp' , FT]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [χ_split, pureTensor₃, mul_mul_mul_comm]; rfl
def trL : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ where
  toFun := trI
  map_add' := LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_add
  map_smul' c x := by simp [trI, Finset.mul_sum, mul_add, mul_left_comm]
def TraceDotBilinForm : ArchimedeanRowVector K ι →ₗ[ℝ] ArchimedeanRowVector K ι →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun y x => trL (x ⬝ᵥ y)) (fun _ _ _ => by simp)
  (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp
theorem eq_zero_of_trI_dotProduct {y : ArchimedeanRowVector K ι} (h : ∀ x, trI (x ⬝ᵥ y) = 0) : y = 0 := funext fun i =>
  congrArg Prod.fst (psK.nd ((y i, 0) : AdeleRingProduct K) fun z => by
    have := h (Pi.single i z.1)
    rw [single_dotProduct] at this
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, Prod.fst_mul, this]; simp)
theorem exists_schwartz_archimedeanFourierTransform : ∃ T : SchwartzMap (ArchimedeanRowVector K ι) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K ι) ℂ, ∀ a, ⇑(T a) = ArchimedeanFourierTransform₂ a := by
  let e := toEuclidean (E := ArchimedeanRowVector K ι)
  let A : ArchimedeanRowVector K ι →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (ArchimedeanRowVector K ι))) :=
    (InnerProductSpace.toDual ℝ _).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (LinearMap.lcomp ℝ ℝ e.symm.toLinearEquiv.toLinearMap) ∘ₗ (-TraceDotBilinForm)
  have hA : ∀ y u, ⟪u, A y⟫_ℝ = -trI (e.symm u ⬝ᵥ y) := fun y u => by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  have inj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun y h => eq_zero_of_trI_dotProduct fun x => by
    simpa [h] using (hA y (e x)).symm
  let A' := (A.linearEquivOfInjective inj (by simp)).toContinuousLinearEquiv
  have := e.isAddHaarMeasure_map (μI K ι)
  have h := Measure.isAddLeftInvariant_eq_smul ((μI K ι).map e) volume
  refine ⟨(Measure.addHaarScalarFactor ((μI K ι).map e) volume : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A' ∘L
    SchwartzMap.fourierTransformCLM ℂ ∘L SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm, fun a => funext fun y => ?_⟩
  have k := e.toHomeomorph.measurableEmbedding.integral_map (μ := μI K ι)
    fun u => a (e.symm u) * Circle.exp (2 * Real.pi * trI (e.symm u ⬝ᵥ y))
  erw [h, integral_smul_nnreal_measure] at k
  refine Eq.trans ?_ (k.trans (by simp [ArchimedeanFourierTransform₂]))
  rw [NNReal.smul_def, Complex.real_smul]
  refine congrArg (HMul.hMul _) ((Real.fourier_eq (fun u => a (e.symm u)) (A y)).trans (integral_congr_ae (.of_forall fun u => ?_)))
  simp only [hA, neg_neg, Circle.smul_def, smul_eq_mul, mul_comm (a _)]; rfl
def FIs : SchwartzMap (ArchimedeanRowVector K ι) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K ι) ℂ := exists_schwartz_archimedeanFourierTransform.choose
theorem coe_schwartzFourierTransform₂ (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) : ⇑(FIs a) = ArchimedeanFourierTransform₂ a := exists_schwartz_archimedeanFourierTransform.choose_spec a
def SchwartzSeminormsBounded (m : ℕ) (B : ℝ) (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) : Prop := ∀ i ≤ m, ∀ j ≤ m, SchwartzMap.seminorm ℝ i j a ≤ B
theorem SchwartzSeminormsBounded.nonneg {m B} {a : SchwartzMap (ArchimedeanRowVector K ι) ℂ} (h : SchwartzSeminormsBounded m B a) : 0 ≤ B := (apply_nonneg _ _).trans (h 0 m.zero_le 0 m.zero_le)
theorem SchwartzSeminormsBounded.mono {m m' B} {a : SchwartzMap (ArchimedeanRowVector K ι) ℂ} (h : SchwartzSeminormsBounded m B a) (e : m' ≤ m) : SchwartzSeminormsBounded m' B a :=
  fun i hi j hj => h i (hi.trans e) j (hj.trans e)
theorem exists_schwartzSeminormsBounded (m) (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) : ∃ B, SchwartzSeminormsBounded m B a :=
  ⟨(Finset.Iic (m, m)).sup (schwartzSeminormFamily ℝ (ArchimedeanRowVector K ι) ℂ) a, fun i hi j hj =>
    Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (ArchimedeanRowVector K ι) ℂ) (i := (i, j)) (s := Finset.Iic (m, m)) (Finset.mem_Iic.2 ⟨hi, hj⟩)⟩
theorem SchwartzSeminormsBounded.le {m B} {a : SchwartzMap (ArchimedeanRowVector K ι) ℂ} (h : SchwartzSeminormsBounded m B a) (y) : ‖a y‖ ≤ 2 ^ m * B * (1 + ‖y‖) ^ (-(m : ℝ)) := by
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, m)) le_rfl m.zero_le a y
  rw [norm_iteratedFDeriv_zero] at this
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_mul_inv_iff₀' (by positivity)]
  exact this.trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le h.nonneg fun p hp =>
    h _ (Finset.mem_Iic.1 hp).1 _ (Finset.mem_Iic.1 hp).2) (by positivity))
theorem schwartzSeminormsBounded_continuousLinearMap (T : SchwartzMap (ArchimedeanRowVector K ι) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K ι) ℂ) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a B, SchwartzSeminormsBounded m B a → SchwartzSeminormsBounded k (C * B) (T a) := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (ArchimedeanRowVector K ι) ℂ)
    (((Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ (ArchimedeanRowVector K ι) ℂ)).comp (T.restrictScalars ℝ).toLinearMap)
    ((Seminorm.continuous_finsetSup fun p _ => (schwartz_withSeminorms ℝ (ArchimedeanRowVector K ι) ℂ).continuous_seminorm p).comp T.continuous)
  refine ⟨s.sup fun p => max p.1 p.2, C, C.2, fun a B hB i hi j hj => ((Seminorm.le_finset_sup_apply
    (p := schwartzSeminormFamily ℝ (ArchimedeanRowVector K ι) ℂ) (i := (i, j)) (s := Finset.Iic (k, k)) (Finset.mem_Iic.2 ⟨hi, hj⟩)).trans (h a)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB.nonneg fun p hp => ?_) C.2
  have := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact hB _ ((le_max_left _ _).trans this) _ ((le_max_right _ _).trans this)
def FiniteSchwartzBruhat (b : (ι → FiniteAdeles₄ K) → ℂ) : Prop := IsLocallyConstant b ∧ HasCompactSupport b
def HasFiniteAdelicLevel (N : ℕ) (y : ι → FiniteAdeles₄ K) : Prop := ∀ i, (N : FiniteAdeles₄ K) * y i ∈ IntegralFiniteAdeles₃ K
theorem isCompact_hasFiniteAdelicLevel {N : ℕ} (hN : 0 < N) : IsCompact {y : ι → FiniteAdeles₄ K | HasFiniteAdelicLevel N y} := by
  convert isCompact_univ_pi fun _ : ι => isCompact_finiteAdele_level (K := K) hN
  ext; simp [HasFiniteAdelicLevel]
theorem FiniteSchwartzBruhat.lev {b : (ι → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : ∃ N β, 0 < N ∧ 0 ≤ β ∧ ∀ y, ‖b y‖ ≤ β ∧ (b y ≠ 0 → HasFiniteAdelicLevel N y) := by
  obtain ⟨N, h0, hN⟩ := den_cpt (isCompact_iUnion fun i => h.2.isCompact.image (continuous_apply i))
  obtain ⟨β, hβ⟩ := h.1.continuous.bounded_above_of_compact_support h.2
  exact ⟨N, β, h0, (norm_nonneg _).trans (hβ 0), fun y => ⟨hβ y, fun e i => hN _ (mem_iUnion.2 ⟨i, y, subset_tsupport _ e, rfl⟩)⟩⟩
theorem finiteAddChar_eq_one_of_integral {x : FiniteAdeles₄ K} (h : x ∈ IntegralFiniteAdeles₃ K) : finiteAdeleAddChar x = 1 := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (q := 0) fun v => by simpa using h v]; simp
theorem exists_level_annihilator_integers : ∃ N : ℕ, 0 < N ∧ ∀ y : FiniteAdeles₄ K, (∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * y) = 1) → (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K := by
  obtain ⟨d, d0, hd⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.exists_den (F := K)
  obtain ⟨m, m1, a, ha⟩ := CellEstimates.exists_den (d : K)⁻¹
  refine ⟨m, m1, fun y h => ?_⟩
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f y
  obtain ⟨b, hb⟩ := hd q fun c => by
    have nc : ∀ v, ‖AdelicSymplecticBasics.toV v (-c : K)‖ ≤ 1 := fun v => by rw [map_neg, norm_neg]; exact SymplecticTransfer.norm_toCompletion_integer_le_one c
    have := h (algebraMap K (FiniteAdeles₄ K) (-c : K)) nc
    have k : ∀ v, ‖AdelicSymplecticBasics.toV v (-c * q : K) - ev v (algebraMap K (FiniteAdeles₄ K) (-c : K) * y)‖ ≤ 1 := fun v => by
      rw [map_mul (ev v), ev_alg, map_mul, ← mul_sub, norm_mul]
      exact mul_le_one₀ (nc v) (norm_nonneg _) (hq v)
    rwa [LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le k, neg_mul, neg_neg, mul_comm] at this
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 K, (c : K) = m * q := ⟨a * b, by
    have : (d : K) ≠ 0 := by simpa using d0
    rw [show ((a * b : 𝓞 K) : K) = a * b from map_mul (algebraMap (𝓞 K) K) a b, ha, hb, mul_assoc, inv_mul_cancel_left₀ this]⟩
  have : (m : FiniteAdeles₄ K) * y = algebraMap K _ c - m * (algebraMap K _ q - y) := by rw [hc]; simp; ring
  rw [this]
  exact sub_mem (fun v => SymplecticTransfer.norm_toCompletion_integer_le_one c) (mul_mem (natCast_mem _ _) fun v => by simpa [ev_alg] using hq v)
theorem small {U : Set (FiniteAdeles₄ K)} (hU : U ∈ 𝓝 0) : ∃ M : ℕ, 0 < M ∧ ∀ u ∈ IntegralFiniteAdeles₃ K, (M : FiniteAdeles₄ K) * u ∈ U := by
  obtain ⟨M, hM⟩ := exists_subset_nhds_of_isCompact (V := fun M : ℕ+ => (((M : ℕ) : FiniteAdeles₄ K) * ·) '' IntegralFiniteAdeles₃ K)
    (fun a b => ⟨a * b, by rintro _ ⟨u, h, rfl⟩; exact ⟨(b : ℕ) * u, mul_mem (natCast_mem _ _) h, by simp [mul_assoc]⟩,
      by rintro _ ⟨u, h, rfl⟩; exact ⟨(a : ℕ) * u, mul_mem (natCast_mem _ _) h, by simp [mul_assoc, mul_left_comm]⟩⟩)
    (fun M => isCompact_integralFiniteAdeles₄.image (continuous_const_mul _)) (U := U) <| mem_nhdsSet_iff_forall.2 fun x hx => by
      obtain rfl : x = 0 := ext_ev fun v => by_contra fun c => by
        obtain ⟨z, hz⟩ := NormedField.exists_lt_norm (AdelicSymplecticBasics.Fv K v) ‖ev v x‖⁻¹
        obtain ⟨N, N0, h⟩ := den_one (upd v 0 z)
        obtain ⟨u, hu, e⟩ := mem_iInter.1 hx ⟨N, N0⟩
        have := mul_mem h hu v
        rw [mul_right_comm, show (N : FiniteAdeles₄ K) * u = x from e, map_mul, ev_update_self, norm_mul] at this
        have p : 0 < ‖ev v x‖ := norm_pos_iff.2 (by simpa using c)
        exact this.not_gt ((inv_lt_iff_one_lt_mul₀' p).1 hz)
      exact hU
  exact ⟨M, M.2, fun u hu => hM ⟨u, hu, rfl⟩⟩
theorem FiniteSchwartzBruhat.inv {b : (ι → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) :
    ∃ M : ℕ, 0 < M ∧ ∀ u : ι → FiniteAdeles₄ K, (∀ i, u i ∈ IntegralFiniteAdeles₃ K) → ∀ x, b (x + (M : FiniteAdeles₄ K) • u) = b x := by
  obtain ⟨N, β, hN, -, hb⟩ := h.lev
  have e : ∀ᶠ u in 𝓝 (0 : ι → FiniteAdeles₄ K), ∀ x ∈ {y | HasFiniteAdelicLevel N y}, b (x + u) = b x :=
    (isCompact_hasFiniteAdelicLevel hN).eventually_forall_of_forall_eventually fun x _ => by
      have a := (h.1.comp_continuous (f := fun p : (ι → FiniteAdeles₄ K) × (ι → FiniteAdeles₄ K) => p.2 + p.1) (by fun_prop)).eventually_eq (0, x)
      have a' := (h.1.comp_continuous (f := fun p : (ι → FiniteAdeles₄ K) × (ι → FiniteAdeles₄ K) => p.2) (by fun_prop)).eventually_eq (0, x)
      filter_upwards [a, a'] with p h1 h2
      exact h1.trans ((congrArg b (add_zero x)).trans h2.symm)
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at e
  obtain ⟨I, -, t, ht, e⟩ := e
  obtain ⟨M, M0, hM⟩ := small (iInter_mem.2 ht)
  refine ⟨M, M0, fun u hu x => ?_⟩
  have l : ∀ i, (N : FiniteAdeles₄ K) * (M * u i) ∈ IntegralFiniteAdeles₃ K := fun i => mul_mem (natCast_mem _ _) (mul_mem (natCast_mem _ _) (hu i))
  by_cases c : HasFiniteAdelicLevel N x
  · exact e (fun i _ => mem_iInter.1 (hM _ (hu i)) i) x c
  · rw [not_not.1 (mt (hb x).2 c), not_not.1 (mt (hb _).2 fun c' => c fun i => ?_)]
    simpa [mul_add] using sub_mem (c' i) (l i)
theorem FiniteSchwartzBruhat.ft {b : (ι → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : FiniteSchwartzBruhat (Ff b) := by
  obtain ⟨N, β, hN, -, hb⟩ := h.lev
  obtain ⟨M, M0, hM⟩ := h.inv
  obtain ⟨P, P0, hP⟩ := exists_level_annihilator_integers (K := K)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, HasCompactSupport.intro (isCompact_hasFiniteAdelicLevel (mul_pos P0 M0)) fun y hy => ?_⟩
  · have e : algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * N = 1 := by
      rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), map_one]
    have : ∀ᶠ z in 𝓝 y, ∀ i, algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * (z i - y i) ∈ IntegralFiniteAdeles₃ K := eventually_all.2 fun i =>
      (isOpen_integralFiniteAdeles₄.preimage (f := fun z : ι → FiniteAdeles₄ K => algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * (z i - y i)) (by fun_prop)).mem_nhds
        (by simp [zero_mem])
    refine this.mono fun z hz => integral_congr_ae (.of_forall fun x => ?_)
    by_cases c : b x = 0
    · simp [c]
    beta_reduce
    rw [← add_sub_cancel y z, dotProduct_add, AddChar.map_add_eq_mul, finiteAddChar_eq_one_of_integral (x := x ⬝ᵥ (z - y)) (sum_mem fun i _ => ?_), mul_one]
    have := mul_mem ((hb x).2 c i) (hz i)
    rwa [mul_mul_mul_comm, mul_comm (N : FiniteAdeles₄ K), e, one_mul] at this
  · by_contra c
    refine hy fun i => ?_
    rw [Nat.cast_mul, mul_assoc]
    refine hP _ fun u hu => Circle.ext (mul_left_cancel₀ c ?_)
    have := integral_add_right_eq_self (μ := μf K ι) (fun x => b x * finiteAdeleAddChar (x ⬝ᵥ y)) ((M : FiniteAdeles₄ K) • Pi.single i u)
    simp only [hM (Pi.single i u) fun j => by
      by_cases e : j = i <;> simp [e, hu, zero_mem], add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc,
      integral_mul_const, smul_dotProduct, single_dotProduct, smul_eq_mul] at this
    rw [← mul_assoc, mul_comm u, Circle.coe_one, mul_one]; exact this
theorem bd_pure_tensor {a : ArchimedeanRowVector K ι → ℂ} {b : (ι → FiniteAdeles₄ K) → ℂ} {N k A β} (ha : ∀ y, ‖a y‖ ≤ A * (1 + ‖y‖) ^ (-k))
    (hb : ∀ y, ‖b y‖ ≤ β ∧ (b y ≠ 0 → HasFiniteAdelicLevel N y)) : Bd N k (β * A) (pureTensor₃ a b) := fun x =>
  ⟨by rw [pureTensor₃, norm_mul, mul_comm, mul_assoc]; exact mul_le_mul (hb _).1 (ha _) (norm_nonneg _) ((norm_nonneg _).trans (hb 0).1),
    fun e => (hb _).2 (right_ne_zero_of_mul e)⟩
theorem continuous_pureTensor {a : ArchimedeanRowVector K ι → ℂ} {b : (ι → FiniteAdeles₄ K) → ℂ} (ha : Continuous a) (hb : Continuous b) : Continuous (pureTensor₃ a b) :=
  (ha.comp inf_cont).mul (hb.comp fin_cont)
theorem rapidDecay_pure_tensor (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) {b : (ι → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : Rap (pureTensor₃ a b) := by
  obtain ⟨N, β, hN, -, hb⟩ := h.lev
  refine ⟨continuous_pureTensor a.continuous h.1.continuous, N, hN, fun k => ?_⟩
  obtain ⟨B, hB⟩ := exists_schwartzSeminormsBounded ⌈k⌉₊ a
  exact ⟨_, (bd_pure_tensor hB.le hb).mono' (Nat.le_ceil k)⟩
theorem sb_of_schwartzBruhat_tensor (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) {b : (ι → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : RapidDecayWithFourier (pureTensor₃ a b) :=
  ⟨rapidDecay_pure_tensor a h, by rw [fourier_pure_tensor, ← coe_schwartzFourierTransform₂]; exact rapidDecay_pure_tensor _ h.ft⟩
theorem pureTensor_bound_of_seminorms {b : (ι → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : ∃ L, 0 < L ∧ ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a B, SchwartzSeminormsBounded m B a →
    Bd L k (C * B) (pureTensor₃ a b) ∧ Bd L k (C * B) (FT (pureTensor₃ a b)) := by
  obtain ⟨N, β, hN, b0, hb⟩ := h.lev
  obtain ⟨N', β', hN', b0', hb'⟩ := h.ft.lev
  refine ⟨N * N', mul_pos hN hN', fun k => ?_⟩
  obtain ⟨m, C, C0, hC⟩ := schwartzSeminormsBounded_continuousLinearMap (FIs (K := K) (ι := ι)) k
  refine ⟨max k m, β * 2 ^ k + β' * 2 ^ k * C, by positivity, fun a B hB => ⟨?_, ?_⟩⟩
  · have := hB.nonneg
    exact (bd_pure_tensor (hB.mono (le_max_left _ _)).le hb).mono le_rfl (by nlinarith [show 0 ≤ β' * 2 ^ k * C * B by positivity]) _
  · have := hB.nonneg
    rw [fourier_pure_tensor, ← coe_schwartzFourierTransform₂, mul_comm N]
    exact (bd_pure_tensor (hC a B (hB.mono (le_max_right _ _))).le hb').mono le_rfl
      (by nlinarith [show 0 ≤ β * 2 ^ k * B by positivity]) _
theorem O_vol : μf K ι {y | HasFiniteAdelicLevel 1 y} = 1 := by
  have : {y : ι → FiniteAdeles₄ K | HasFiniteAdelicLevel 1 y} = univ.pi fun _ => IntegralFiniteAdeles₃ K := by ext; simp [HasFiniteAdelicLevel]
  rw [this, μf, Measure.pi_pi]; simp [μF_one]
end RankinSelbergTheory.D
