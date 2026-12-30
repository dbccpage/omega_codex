import Gln.GaussianModel.ArthurParameters.BaseChange.TestFunctions
import Gln.GaussianModel.ArthurParameters.BaseChange.ConvolutionKernel

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology Arithmetic
open Matrix (vecCons)
open scoped InnerProductSpace CompactlySupported Pointwise

section
variable {Ω H ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

theorem integrable_mul [TopologicalSpace Ω] [T2Space Ω] [OpensMeasurableSpace Ω] {w : Ω → ℝ} {f : Ω → ℂ} (i : Integrable w μ) (k : HasCompactSupport w)
    (c : Continuous f) : Integrable (fun x => w x * f x) μ :=
  (integrableOn_iff_integrable_of_support_subset fun _ ne => subset_tsupport w (by simpa using left_ne_zero_of_mul ne)).1
    (i.ofReal.integrableOn.mul_continuousOn c.continuousOn k)

open FourierTransform in
theorem tendsto_cutoff [SFinite μ] {τ : (ι → ℝ) → ℝ} (s : ContDiff ℝ (⊤ : ℕ∞) τ) (k : HasCompactSupport τ) (one : τ 0 = 1) {F : ℕ → Ω → ℂ} {u : ℕ → Ω → ι → ℝ}
    (i : ∀ N, Integrable (F N) μ) (m : ∀ N, Measurable (u N)) {c r}
    (h : ∀ e : AddChar (ι → ℝ) ℂ, Continuous e → (∀ x, ‖e x‖ = 1) →
      (∀ N, ‖∫ x, e (u N x) * F N x ∂μ‖ ≤ c) ∧ Tendsto (fun N => ∫ x, e (u N x) * F N x ∂μ) atTop (𝓝 r)) :
    Tendsto (fun N => ∫ x, τ (u N x) * F N x ∂μ) atTop (𝓝 r) := by
  let e (ξ : EuclideanSpace ℝ ι) : AddChar (ι → ℝ) ℂ := ⟨fun x => 𝐞 ⟪ξ, .toLp 2 x⟫_ℝ, by simp, by simp [inner_add_right, AddChar.map_add_eq_mul]⟩
  have norm (ξ x) : ‖e ξ x‖ = 1 := Circle.norm_coe _
  have cont : Continuous fun p : _ × _ => e p.1 p.2 := continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  obtain ⟨g, int, eq⟩ : ∃ g : EuclideanSpace ℝ ι → ℂ, Integrable g ∧ ∀ x, τ x = ∫ ξ, e ξ x * g ξ := by
    let f := ((k.comp_left Complex.ofReal_zero).comp_homeomorph (EuclideanSpace.equiv ι ℝ).toHomeomorph).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp s).comp (EuclideanSpace.equiv ι ℝ).contDiff)
    exact ⟨_, (𝓕 f).integrable, fun x => (congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) (.toLp 2 x)).symm.trans (Real.fourierInv_eq ..)⟩
  clear_value e
  replace h (ξ) := h (e ξ) (cont.comp (.prodMk_right ξ)) (norm ξ)
  have both (N) : Integrable (fun p : _ × Ω => e p.1 (u N p.2) * (g p.1 * F N p.2)) (volume.prod μ) :=
    (int.mul_prod (i N)).bdd_mul (cont.measurable.comp (measurable_id.prodMap (m N))).aestronglyMeasurable (.of_forall fun _ => (norm ..).le)
  have swap (N) : ∫ x, τ (u N x) * F N x ∂μ = ∫ ξ, ∫ x, e ξ (u N x) * (g ξ * F N x) ∂μ := by
    rw [integral_integral_swap (both N)]; simp only [eq, ← mul_assoc, integral_mul_const]
  rw [funext swap, show r = ∫ ξ, g ξ * r by rw [integral_mul_const, ← show 1 = ∫ ξ, g ξ by simpa [one] using eq 0, one_mul]]
  refine tendsto_integral_of_dominated_convergence _ (fun N => (both N).integral_prod_left.1) (int.norm.mul_const c) (fun N => .of_forall fun ξ => ?_)
    (.of_forall fun ξ => ?_) <;> simp only [mul_left_comm _ (g ξ), integral_const_mul]
  exacts [norm_mul_le_of_le le_rfl ((h ξ).1 N), (h ξ).2.const_mul _]

def fixing (u : H) : Submonoid (ℕ → H →L[ℂ] H) where
  carrier := {B | (∀ N x, ‖B N x‖ ≤ ‖x‖) ∧ Tendsto (B · u) atTop (𝓝 u)}
  one_mem' := by simp
  mul_mem' {B D} p q := ⟨fun N x => (p.1 N _).trans (q.1 N x), by
    simpa using (squeeze_zero_norm (fun N => p.1 N (D N u - u)) (tendsto_iff_norm_sub_tendsto_zero.1 q.2)).add p.2⟩

variable (μ) in
theorem exists_multiplier {g : ℕ → Ω → ℂ} (m : ∀ N, Measurable (g N)) (le : ∀ N x, ‖g N x‖ ≤ 1) (t : ∀ x, Tendsto (g · x) atTop (𝓝 1)) :
    ∃ M : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, (∀ u, M ∈ fixing u) ∧ ∀ N u, M N u =ᵐ[μ] fun x => g N x * u x := by
  have top (N) := memLp_top_of_bound (μ := μ) (m N).aestronglyMeasurable 1 (.of_forall (le N))
  obtain ⟨M, e⟩ : ∃ M : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ N u, M N u =ᵐ[μ] fun x => g N x * u x :=
    ⟨fun N => (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (top N).toLp, fun N u => (ContinuousLinearMap.coeFn_holder ..).trans ((top N).coeFn_toLp.mul .rfl)⟩
  have small (N u) : ‖M N u‖ ≤ ‖u‖ := Lp.norm_le_norm_of_ae_le ((e N u).mono fun x e => by simpa [e] using norm_mul_le_of_le (le N x) (le_refl ‖u x‖))
  refine ⟨M, fun u => ⟨small, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩, e⟩
  have : Tendsto (fun N => ⟪u, M N u⟫_ℂ) atTop (𝓝 ⟪u, u⟫_ℂ) := tendsto_integral_of_dominated_convergence _ (fun _ => (L2.integrable_inner _ _).1)
    (L2.integrable_inner (𝕜 := ℂ) u u).norm (fun N => (e N u).mono fun x e => by simpa [e, mul_assoc, sq] using mul_le_mul_of_nonneg_right (le N x) (sq_nonneg ‖u x‖))
    ((ae_all_iff.2 (e · u)).mono fun x e => tendsto_const_nhds.inner (by simpa [e] using (t x).mul_const (u x)))
  refine squeeze_zero (by simp) (fun N => Real.le_sqrt_of_sq_le ?_) (g := fun N => √(2 * (RCLike.re ⟪u, u⟫_ℂ - RCLike.re ⟪u, M N u⟫_ℂ)))
    ((Continuous.tendsto' (f := fun z : ℂ => √(2 * (RCLike.re ⟪u, u⟫_ℂ - RCLike.re z))) (by fun_prop) _ 0 (by simp)).comp this)
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_self_eq_norm_sq]
  nlinarith [small N u, norm_nonneg (M N u)]

end

variable {A R ι : Type} [Fintype ι] [Group A] [TopologicalSpace A] [Group R] {m : ℕ}

def chain (Ψ : R → ℝ) (y : R) (z : Fin m → R) : ℝ := ∏ k, Ψ (vecCons y z k.castSucc * (z k)⁻¹)

theorem mem_of_chain {Ψ : R → ℝ} {Y : Set R} (one : 1 ∈ Y) (h : ∀ r, Ψ r ≠ 0 → r⁻¹ ∈ Y) {y} {z : Fin m → R} (ne : chain Ψ y z ≠ 0) (k) : vecCons y z k * y⁻¹ ∈ Y ^ m := by
  refine Set.pow_subset_pow_right one k.is_le ?_
  induction k using Fin.induction with
  | zero => simp
  | succ k ih => simpa [pow_succ', mul_assoc] using Set.mul_mem_mul (h _ (Finset.prod_ne_zero_iff.1 ne k (by simp))) ih

variable [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]

theorem isCompact_pow {Y : Set R} (k : IsCompact Y) (m : ℕ) : IsCompact (Y ^ m) := by induction m; exacts [isCompact_singleton, pow_succ Y _ ▸ .mul ‹_› k]

@[fun_prop] theorem continuous_chain (Ψ : C_c(R, ℝ)) (y) : Continuous (chain (m := m) Ψ y) := by unfold chain; fun_prop

theorem hasCompactSupport_chain (Ψ : C_c(R, ℝ)) (y) : HasCompactSupport (chain (m := m) Ψ y) :=
  .of_support_subset_isCompact (isCompact_univ_pi fun _ => (isCompact_pow ((IsCompact.inv Ψ.2).insert 1) m).mul (isCompact_singleton (x := y))) fun _ ne k _ =>
    ⟨_, mem_of_chain (.inl rfl) (fun _ ne => .inr (Set.inv_mem_inv.2 (subset_tsupport Ψ ne))) ne k.succ, y, rfl, by simp⟩

variable [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R] (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant]

local notation "ρ'" => Measure.pi fun _ => ρ

theorem integral_chain (Ψ : C_c(R, ℝ)) {e : R → ℂ} (me : Measurable e) (one : ∀ r, ‖e r‖ = 1) {f : ℕ → R → ℂ} (c : Continuous (f 0))
    (step : ∀ j y, ∫ r, Ψ (y * r⁻¹) * e r * f j r ∂ρ = f (j + 1) y) (y) : ∫ z, (∏ k, e (z k)) * (chain Ψ y z * f 0 (vecCons y z (.last m))) ∂ρ' = f m y := by
  induction m generalizing y with
  | zero => simp [chain, Measure.real]
  | succ m ih =>
    have p := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) 0).symm
    rw [← p.integral_comp', integral_prod, ← step]
    · simp only [← ih, ← integral_const_mul]
      congr! 4 with r z
      simp [chain, Fin.prod_univ_succ, vecCons, Fin.insertNthEquiv]
      ring
    have k := hasCompactSupport_chain (m := m + 1) Ψ y
    have i := integrable_mul (μ := ρ') (f := fun z => f 0 (vecCons y z (.last _))) ((continuous_chain Ψ y).integrable_of_hasCompactSupport k) k (c.comp (continuous_apply (Fin.last m)))
    have j := i.bdd_mul (f := fun z => ∏ k, e (z k)) (c := 1) (Finset.measurable_prod _ fun k _ => me.comp (measurable_pi_apply k)).aestronglyMeasurable (by simp [one])
    exact p.integrable_comp_of_integrable j

variable [IsTopologicalGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A] [SecondCountableTopology A] {Λ : Subgroup A}
  [DiscreteTopology Λ] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] (μ : Measure (A ⧸ Λ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure A _ μ]
  [(lift μ).IsMulRightInvariant] {W : ℕ → Set (A ⧸ Λ)} {ε : ℕ → ℝ}

def Narrow (W : ℕ → Set (A ⧸ Λ)) : Prop :=
  ∃ (Z : Set A) (c : ℝ) (d : ℕ), IsCompact Z ∧ ∀ N : ℕ, ∃ s : Finset (A ⧸ Λ), s.card ≤ c * (N + 1) ^ d ∧ W N = ⋃ y ∈ s, (· • y) '' Z

theorem Narrow.isCompact (h : Narrow W) (N) : IsCompact (W N) :=
  let ⟨_, _, _, k, h⟩ := h; let ⟨s, _, e⟩ := h N; e ▸ s.isCompact_biUnion fun _ _ => k.image (by fun_prop)

open Classical in
theorem Narrow.image (h : Narrow W) {θ : A → A} {τ : A ⧸ Λ → A ⧸ Λ} (c : Continuous θ) (spin : ∀ g x, τ (g • x) = θ g • τ x) : Narrow (τ '' W ·) :=
  let ⟨_, r, d, k, h⟩ := h
  ⟨_, r, d, k.image c, fun N => let ⟨s, le, e⟩ := h N; ⟨s.image τ, le_trans (mod_cast s.card_image_le) le, by simp [e, Set.image_iUnion, Set.image_image, spin]⟩⟩

def Rapid (ε : ℕ → ℝ) : Prop := ∀ d : ℕ, Tendsto (fun N : ℕ => (N + 1) ^ d * ε N) atTop (𝓝 0)

theorem Narrow.tendsto (h : Narrow W) (f : C_c(A, ℝ)) (r : Rapid ε) (p : ∀ N, 0 ≤ ε N) : Tendsto (fun N => ε N * ∫ x in W N, ‖row f μ x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨Z, c, d, k, h⟩ := h
  obtain ⟨b, le⟩ := exists_schmidt f μ k
  refine squeeze_zero (fun N => mul_nonneg (p N) (by positivity)) (fun N => ?_) (mul_zero (b * c) ▸ (r d).const_mul (b * c))
  obtain ⟨s, card, e⟩ := h N
  have : ∫ x in W N, ‖row f μ x‖ ^ 2 ∂μ ≤ (s.card * b : NNReal) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) (Continuous.aestronglyMeasurable (by fun_prop)), e, ← Set.iUnion_subtype (· ∈ s) fun y => (· • y.1) '' Z]
    exact ENNReal.toReal_le_coe_of_le_coe ((lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum fun _ => le _).trans (by simp)))
  grw [this, NNReal.coe_mul, NNReal.coe_natCast, card] <;> first | exact p N | exact le_of_eq (by ring)

theorem tendsto_twisted (h : Narrow W) (f : C_c(A, ℝ)) {θ : A → A} {τ : A ⧸ Λ → A ⧸ Λ} (c : Continuous θ) (cτ : Continuous τ) (onto : θ.Surjective)
    (spin : ∀ g x, τ (g • x) = θ g • τ x) {w : ℕ → A ⧸ Λ → ℝ} {b} (mw : ∀ N, Measurable (w N)) (le : ∀ N x, ‖w N x‖ ≤ b) (sub : ∀ N x, w N x ≠ 0 → x ∈ W N)
    (t : ∀ x, Tendsto (w · x) atTop (𝓝 1)) {B : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {P r} (rapid : Rapid (‖B · - P‖)) (e : ∀ x y, ⟪row f μ x, P (row f μ y)⟫_ℂ = r) :
    Tendsto (fun N => ∫ x, w N x * ⟪row f μ x, B N (row f μ (τ x))⟫_ℂ ∂μ) atTop (𝓝 r) := by
  have : SMulInvariantMeasure A _ (μ.map τ) := ⟨onto.forall.2 fun g s m => by
    rw [Measure.map_apply cτ.measurable m, Measure.map_apply cτ.measurable (m.preimage (by fun_prop)), ← measure_preimage_smul μ g (τ ⁻¹' s)]
    simp only [Set.preimage_preimage, spin]⟩
  have int (N) : Integrable (w N) μ := .of_bound (mw N).aestronglyMeasurable b (.of_forall (le N))
  have main := (tendsto_integral_of_dominated_convergence _ (fun N => (int N).1) (integrable_const b) (fun N => .of_forall (le N)) (.of_forall t)).ofReal.mul_const r
  have small := ((h.tendsto μ f rapid fun _ => norm_nonneg _).add ((h.image c spin).tendsto μ f rapid fun _ => norm_nonneg _)).const_mul b
  simp only [integral_const, probReal_univ, one_smul, Complex.ofReal_one, one_mul, add_zero, mul_zero] at main small
  refine main.congr_dist (squeeze_zero (by simp) (fun N => ?_) small)
  have k := h.isCompact N
  have pos := (norm_nonneg _).trans (le 0 (1 : A))
  have i {g : A ⧸ Λ → ℝ} (c : Continuous g) : IntegrableOn g (W N) μ := c.continuousOn.integrableOn_compact k
  have : ∫ x in W N, ‖row f μ (τ x)‖ ^ 2 ∂μ ≤ ∫ x in τ '' W N, ‖row f μ x‖ ^ 2 ∂μ := by
    rw [← integral_map (f := (‖row f μ ·‖ ^ 2)) cτ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_mono_measure ?_ (.of_forall fun _ => sq_nonneg _) (ContinuousOn.integrableOn_compact (k.image cτ) (by fun_prop))
    conv_rhs => rw [measure_unique μ (μ.map τ), Measure.restrict_map cτ.measurable (k.image cτ).measurableSet]
    exact Measure.map_mono (Measure.restrict_mono (Set.subset_preimage_image ..) le_rfl) cτ.measurable
  grw [← this]
  rw [← mul_add, ← integral_add (i (by fun_prop)) (i (by fun_prop)), ← integral_const_mul, ← integral_const_mul, dist_eq_norm', ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_sub (integrable_mul (int N) (.of_support_subset_isCompact k (sub N)) (by fun_prop)) (by exact (int N).ofReal.mul_const r),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W N) fun x out => by simp [not_not.1 (mt (sub N x) out)]]
  refine norm_integral_le_of_norm_le (i (by fun_prop)) (.of_forall fun x => ?_)
  rw [← mul_sub, ← e x (τ x), ← inner_sub_right]
  refine norm_mul_le_of_le ((Complex.norm_real _).trans_le (le N x)) ((norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((B N - P).le_opNorm _) (norm_nonneg _)).trans ?_))
  rw [mul_left_comm]
  gcongr
  nlinarith [sq_nonneg (‖row f μ x‖ - ‖row f μ (τ x)‖)]

variable (S : Level A R) (ψ : C_c(R, ℝ))

abbrev Level.probe (x : A ⧸ Λ) := row (S.test (lift μ) ρ 1 ψ) μ x

open Classical in
theorem Level.testFunction_smul {k} (m : k ∈ S.K) (x) : S.probe ρ μ ψ (k • x) = S.probe ρ μ ψ x := MemLp.toLp_congr _ _ (.of_forall fun y => by
  simp only [kernel_smul]
  simp [kernel, Level.test_apply, Set.indicator_apply, S.L.mul_mem_cancel_left m.1, Level.real_eq_one m])

open Classical in
theorem Level.inner_testFunction {φ : Lp ℂ 2 μ} {F} (e : φ =ᵐ[μ] F) (mF : Measurable F) (inv : ∀ k ∈ S.K, ∀ x, F (k • x) = F x) (y x) :
    ⟪S.probe ρ μ ψ (S.inc y • x), φ⟫_ℂ = ∫ r, ψ (y * r⁻¹) * F (S.inc r • x) ∂ρ := by
  rw [← integral_mul_right_eq_self _ y, ← integral_inv_eq_self, inner_row]
  simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left, map_mul, mul_smul]
  induction S.inc y • x using QuotientGroup.induction_on with | H x
  conv_rhs => rw [← S.scale_push (lift μ) ρ]
  rw [integral_smul_nnreal_measure, integral_map (by fun_prop), NNReal.smul_def, ← integral_smul, ← integral_indicator S.isOpen.measurableSet]
  swap; exact ((Continuous.measurable (by fun_prop)).mul (mF.comp (Continuous.measurable (by fun_prop)))).aestronglyMeasurable
  refine integral_congr_ae ((((measurePreserving_mul_right _ x).comp (Measure.measurePreserving_inv (lift μ))).quasiMeasurePreserving.ae ((ae_lift μ).2 e)).mono fun g e => ?_)
  refine (congrArg (_ • ·) e).trans ?_
  by_cases m : g ∈ S.L <;> simp [Level.test_apply, m]
  obtain ⟨k, h, r, rfl⟩ := S.split m
  have := inv _ (inv_mem h) ((S.inc r)⁻¹ * x : A)
  simp_all [(S.commute h.2 r).eq, Level.real_eq_one h, mul_assoc]

set_option maxHeartbeats 800000 in
theorem tendsto_loops (narrow : Narrow W) (all : ∀ x, ∀ᶠ N in atTop, x ∈ W N) {τ : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ (⊤ : ℕ∞) τ) (compact : HasCompactSupport τ) (one : τ 0 = 1)
    {h : A ⧸ Λ → ι → ℝ} (mh : Measurable h) (inv : ∀ k ∈ S.K, ∀ x, h (k • x) = h x) {t : ℕ → ℝ} (zero : Tendsto t atTop (𝓝 0)) {T} (eT : S.smooth ρ (regular A μ) ψ = T)
    (le : ‖T‖ ≤ 1) {Ψ : ℕ → C_c(R, ℝ)} (pow : ∀ N, ∃ k, S.smooth ρ (regular A μ) (Ψ N) = T * T ^ k)
    (sub : ∀ N (z : Fin m → R) x, τ (t N • ∑ k, h (S.inc (vecCons 1 z k) • x)) * chain (Ψ N) 1 z ≠ 0 → x ∈ W N)
    {B : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {P} (rapid : Rapid (‖B · - P‖)) {d} {u v : Fin d → Lp ℂ 2 μ} (hu : ∀ i, T (u i) = u i) (hv : ∀ i, T (v i) = v i)
    (rank : ∀ x, P x = ∑ i, ⟪v i, x⟫_ℂ • u i) :
    Tendsto (fun N => ∫ p : (Fin m → R) × A ⧸ Λ, (τ (t N • ∑ k, h (S.inc (vecCons 1 p.1 k) • p.2)) * chain (Ψ N) 1 p.1 : ℝ) *
      ⟪S.probe ρ μ ψ (S.inc (vecCons 1 p.1 (.last m)) • p.2), B N (S.probe ρ μ ψ p.2)⟫_ℂ ∂(ρ').prod μ) atTop (𝓝 (∑ i, ⟪v i, u i⟫_ℂ)) := by
  choose k pow using pow
  have err := narrow.tendsto μ (S.test (lift μ) ρ 1 ψ) rapid fun _ => norm_nonneg _
  obtain ⟨c, bound⟩ := err.bddAbove_range
  have coe (φ) : T φ =ᵐ[μ] (⟪S.probe ρ μ ψ ·, φ⟫_ℂ) := by rw [← eT, ← S.conv_test_one (lift μ)]; exact coe_conv ..
  have long (N x φ) : ⟪S.probe ρ μ (Ψ N) x, φ⟫_ℂ = ⟪S.probe ρ μ ψ x, (T ^ k N) φ⟫_ℂ := row_eq (by rw [S.conv_test_one, S.conv_test_one, eT, pow]) ..
  have cont : Continuous (S.probe ρ μ ψ) := continuous_row ..
  have level (k m) := S.testFunction_smul ρ μ ψ (k := k) m
  change Tendsto (fun N => _ * ∫ x in _, ‖S.probe ρ μ ψ x‖ ^ 2 ∂μ) _ _ at err
  replace bound (N) : ‖B N - P‖ * ∫ x in W N, ‖S.probe ρ μ ψ x‖ ^ 2 ∂μ ≤ c := bound ⟨N, rfl⟩
  generalize S.probe ρ μ ψ = κ at *
  have mW (N) := (narrow.isCompact N).measurableSet
  have int (N) := integrable_mul (f := fun p => ⟪κ (S.inc (vecCons 1 p.1 (.last m)) • p.2), B N (κ p.2)⟫_ℂ)
    (((continuous_chain (Ψ N) 1).integrable_of_hasCompactSupport (μ := ρ') (hasCompactSupport_chain ..)).mul_prod ((integrable_const (μ := μ) 1).indicator (mW N)))
    (.of_support_subset_isCompact (IsCompact.prod (hasCompactSupport_chain (Ψ N) 1) (narrow.isCompact N)) fun _ ne =>
      ⟨subset_closure (left_ne_zero_of_mul ne), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul ne)⟩) (by fun_prop)
  have mu (N) : Measurable fun p : (Fin m → R) × A ⧸ Λ => t N • ∑ k, h (S.inc (vecCons 1 p.1 k) • p.2) :=
    (Finset.measurable_sum _ fun _ _ => mh.comp (Continuous.measurable (by fun_prop))).const_smul (t N)
  refine (tendsto_cutoff smooth compact one int mu (c := c + ∑ i, ‖v i‖ * ‖u i‖) fun e ce norm => ?_).congr fun N => integral_congr_ae (.of_forall fun p => ?_)
  swap
  · have := sub N p.1 p.2
    by_cases m : p.2 ∈ W N <;> simp [m, mul_assoc] at this ⊢; tauto
  have me (N) : Measurable fun x => e (t N • h x) := ce.measurable.comp (by fun_prop)
  have te (x) : Tendsto (fun N => e (t N • h x)) atTop (𝓝 1) := (ce.tendsto' _ 1 (by simp)).comp (zero.smul_const (h x))
  obtain ⟨M, fixM, eM⟩ := exists_multiplier μ me (fun _ _ => (norm _).le) te
  obtain ⟨D, fixD, eD⟩ := exists_multiplier μ (fun N => (me N).indicator (mW N)) (fun _ _ => (norm_indicator_le_norm_self ..).trans (norm _).le)
    fun x => (te x).congr' ((all x).mono (by simp +contextual))
  have fixT (k : ℕ → ℕ) {u} (e : T u = u) : (T ^ k ·) ∈ fixing u :=
    have : (fun _ => T) ∈ fixing u := ⟨fun _ x => by simpa using T.le_of_opNorm_le le x, by simp [e]⟩
    ⟨fun N => (pow_mem this (k N)).1 N, by simp [Function.iterate_fixed e]⟩
  let C (N) := T ^ k N * M N * T ^ 1
  have fixC {u} (e : T u = u) : C ^ m ∈ fixing u := pow_mem (mul_mem (mul_mem (fixT k e) (fixM u)) (fixT 1 e)) m
  have fix (i) := mul_mem (mul_mem (fixD _) (fixT 1 (hu i))) (fixC (hu i))
  suffices near : ∀ N, dist _ (∑ i, ⟪v i, (D N * T ^ 1 * C N ^ m) (u i)⟫_ℂ) ≤ ‖B N - P‖ * ∫ x in W N, ‖κ x‖ ^ 2 ∂μ from
    ⟨fun N => (norm_le_norm_sub_add _ _).trans (add_le_add ((dist_eq_norm ..).ge.trans ((near N).trans (bound N))) (norm_sum_le_of_le _ fun i _ =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((fix i).1 N _) (norm_nonneg _)))),
    (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.inner (fix i).2).congr_dist (squeeze_zero (by simp) (fun N => (dist_comm ..).trans_le (near N)) err)⟩
  intro N
  have loop (x) := integral_chain (m := m) ρ (Ψ N) (e := fun r => e (t N • h (S.inc r • x))) ((me N).comp (Continuous.measurable (by fun_prop))) (fun _ => norm _)
    (f := fun j r => ⟪κ (S.inc r • x), (C N ^ j) (B N (κ x))⟫_ℂ) (by fun_prop) (fun j y => by
      rw [pow_succ']
      refine .trans ?_ (long N _ (M N ((T ^ 1) ((C N ^ j) (B N (κ x))))))
      rw [pow_one, S.inner_testFunction ρ μ _ ((eM N _).trans (EventuallyEq.rfl.mul (coe _))) ((me N).mul (Continuous.measurable (by fun_prop))) (by simp +contextual [inv, level])]
      simp only [mul_assoc, Pi.mul_apply]) 1
  have i {f : A ⧸ Λ → ℂ} (c : Continuous f) : Integrable (fun x => e (t N • h x) * f x) (μ.restrict (W N)) :=
    .bdd_mul (c.continuousOn.integrableOn_compact (narrow.isCompact N)) (me N).aestronglyMeasurable (.of_forall fun _ => (norm _).le)
  convert_to dist (∫ x in W N, e (t N • h x) * ⟪κ x, (C N ^ m) (B N (κ x))⟫_ℂ ∂μ) (∫ x in W N, e (t N • h x) * ⟪κ x, (C N ^ m) (P (κ x))⟫_ℂ ∂μ) ≤ _ using 2
  · rw [integral_prod_symm _ ((int N).bdd_mul (f := fun p => e _) (ce.measurable.comp (mu N)).aestronglyMeasurable (.of_forall fun _ => (norm _).le)), ← integral_indicator (mW N)]
    congr with x
    by_cases mem : x ∈ W N
    swap; simp [mem]
    specialize loop x
    rw [map_one, one_smul] at loop
    simp only [Set.indicator_of_mem mem, ← loop, ← integral_const_mul]
    have sum {n} (f : Fin n → ι → ℝ) : e (∑ k, f k) = ∏ k, e (f k) := map_prod e.toMonoidHom (fun k => Multiplicative.ofAdd (f k)) .univ
    simp only [Finset.smul_sum, sum, Fin.prod_univ_succ]
    simp [mul_assoc]
  · simp only [rank, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
    rw [integral_finsetSum _ fun _ _ => i (by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => .trans (integral_congr_ae ?_) (integral_indicator (mW N))
    filter_upwards [eD N (T ((C N ^ m) (u j))), coe ((C N ^ m) (u j)), hv j ▸ coe (v j)] with x a b c
    rw [pow_one, show (D N * T * C N ^ m) (u j) x = _ from a, b, c, RCLike.inner_apply', inner_conj_symm, Set.indicator_mul_left]
    ring
  rw [dist_eq_norm, ← integral_sub (i (by fun_prop)) (i (by fun_prop)), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ContinuousOn.integrableOn_compact (narrow.isCompact N) (by fun_prop)) (.of_forall fun x => ?_)
  rw [← mul_sub, norm_mul, norm, one_mul, ← inner_sub_right, ← map_sub, sq, mul_left_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (((fixC T.map_zero).1 N _).trans ((B N - P).le_opNorm _)) (norm_nonneg _))

end ArthurParameters.Change
