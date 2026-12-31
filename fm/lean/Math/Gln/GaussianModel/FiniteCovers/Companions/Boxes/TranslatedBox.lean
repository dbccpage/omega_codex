import Gln.GaussianModel.FiniteCovers.Companions.Boxes.RandomisingGate
import Gln.GaussianModel.FiniteCovers.Companions.Boxes.MinimalWeightPrice

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {h c ε ξ : ℝ}

theorem exists_value : ∃ J : ℕ, ∀ w, ∃ σ, ‖w‖ ≤ ℓ ^ J * ‖B.val w σ‖ := by
  have one := one_lt_two.trans_le (Rigid.two_le_base (ℓ := ℓ))
  obtain ⟨J, cover⟩ := (isClosed_le continuous_const continuous_norm (f := fun _ : Fin B.s → ℤ_[ℓ] => (1 : ℝ))).isCompact.elim_directed_cover
    (fun J : ℕ => ⋃ σ, {w | 1 < (ℓ : ℝ) ^ J * ‖B.val w σ‖}) (fun J => isOpen_iUnion fun σ => isOpen_lt continuous_const (by unfold val; fun_prop))
    (fun w (m : 1 ≤ ‖w‖) => by
      obtain ⟨σ, ne⟩ := not_forall.1 (mt (B.faithful w) (norm_pos_iff.1 (by linarith)))
      obtain ⟨J, l⟩ := pow_unbounded_of_one_lt (1 / ‖B.val w σ‖) one
      exact mem_iUnion₂.2 ⟨J, σ, (div_lt_iff₀ (norm_pos_iff.2 ne)).1 l⟩)
    (Monotone.directed_le fun a b l => iUnion_mono fun σ w (m : 1 < (ℓ : ℝ) ^ a * _) => show 1 < (ℓ : ℝ) ^ b * _ from m.trans_le (by gcongr; exact one.le))
  refine ⟨J, fun w => ?_⟩
  obtain rfl | ne := eq_or_ne w 0
  · exact ⟨1, by rw [_root_.norm_zero]; positivity⟩
  obtain ⟨i, top⟩ : ∃ i, ‖w‖ ≤ ‖w i‖ := by simpa using (pi_norm_lt_iff (x := w) (norm_pos_iff.2 ne)).not.1 (lt_irrefl _)
  have z : (w i : ℚ_[ℓ]) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le top)
  let u (j) : ℤ_[ℓ] := ⟨w j / w i, by rw [norm_div]; exact div_le_one_of_le₀ ((norm_le_pi_norm w j).trans top) (_root_.norm_nonneg _)⟩
  obtain ⟨σ, l⟩ := mem_iUnion.1 (cover (a := u) (le_trans (by change _ ≤ ‖(w i / w i : ℚ_[ℓ])‖; simp [div_self z]) (norm_le_pi_norm u i)))
  have e : w i • u = w := funext fun j => Subtype.ext (mul_div_cancel₀ _ z)
  have : B.val w σ = w i * B.val u σ := (congrArg (B.val · σ) e).symm.trans (by rw [val, mulVec_smul, dotProduct_smul]; rfl)
  exact ⟨σ, top.trans (by rw [this, norm_mul, mul_left_comm]; exact le_mul_of_one_le_right (_root_.norm_nonneg _) (le_of_lt l))⟩

variable (T) in
theorem exists_weight {U : Set Z} (o : IsOpen U) (n : U.Nonempty) (s : U ⊆ unitBand Z 0) :
    ∃ e > 0, ∀ᶠ P in atTop, e < (window D 1 P).real {ω | T.θ ω * (Z.real P)⁻¹ ∈ U} := by
  obtain ⟨x, m⟩ := n
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton o.isClosed_compl (disjoint_singleton_left.2 (not_not.2 m))
  have p := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := x) c (b · |>.1) (by simp [one rfl])
  have k := Confined.of_continuous f.continuous c
  refine ⟨_, half_pos p, (((T.tendsto_total k (.of_forall fun _ => f.continuous.continuousAt)).comp
    (tendsto_comap_iff.2 (tendsto_id.congr fun t => (Z.pos_real t).symm))).eventually_const_lt (half_lt_self p)).mono fun P l => l.trans_le ?_⟩
  have := integral_unitLoads T (Z.real P) fun ω => f (T.θ ω * (Z.real P)⁻¹)
  have meas : MeasurableSet {ω | T.θ ω * (Z.real P)⁻¹ ∈ U} := o.measurableSet.preimage (by fun_prop)
  rw [Z.pos_real] at this
  rw [← integral_indicator_one meas]
  refine le_of_eq_of_le (.trans (integral_congr_ae (.of_forall fun ω => ?_)) this)
    (mean_mono (.of_forall fun ω => ?_) (k.1.comp (by fun_prop)) ((BddReal.const 1).indicator meas))
  all_goals by_cases i : T.θ ω * (Z.real P)⁻¹ ∈ U
  exacts [by simp only [indicator_of_mem (s i), one_mul], by simp only [zero i, Pi.zero_apply, mul_zero],
    (b _).2.trans (indicator_of_mem (a := ω) (by exact i) 1).ge, (zero i).trans_le (indicator_nonneg (by simp) _)]

theorem nearly_near {Q : Z → Prop} (a : Nearly (onBand Z ξ) ε Q) {x} (l : |x - ξ| ≤ c) : Nearly (onBand Z x) (ε + (c + c)) Q := by
  have p := a.nonneg
  have q := (abs_nonneg _).trans l
  rw [Nearly.iff_le (by positivity), Measure.restrict_apply' (band_measurableSet ..)] at a ⊢
  refine (measure_mono (t := {z | ¬Q z} ∩ unitBand Z ξ ∪ (Z.pos ⁻¹' Icc (ξ - c) ξ ∪ Z.pos ⁻¹' Icc (ξ + 1) (ξ + 1 + c))) fun z => ?_).trans ?_
  · simp only [unitBand, mem_union, mem_inter_iff, mem_preimage]; grind
  · grw [measure_union_le, measure_union_le, a, ENNReal.ofReal_add p (by positivity), ENNReal.ofReal_add q q]; simp [Z.volume_preimage_pos]

variable (T) in
theorem exists_reply {O : Set GalQ} (o : IsOpen O) (n : O.Nonempty) (p : 0 < c) : ∃ ε > 0, ∀ᶠ ξ in atTop, ∀ {Y y : Z → L.SubspaceFlag} {Q : Z → Prop} {i : Fin 2},
    Knows T Y y h c ε (ξ + i.1) → Nearly (onBand Z ξ) (c / 6) Q →
      ∃ x ∈ unitBand Z (-1), ∃ ω, T.galois (T.θ ω) ∈ O ∧ Q (x * T.θ ω) ∧ c ≤ reply T Y y h x ω := by
  let U (i : Fin 2) : Set Z := T.galois ⁻¹' O ∩ Z.pos ⁻¹' (Metric.ball (1 - i.1) (c / 6) ∩ Ioo 0 1)
  have op (i) : IsOpen (U i) := (o.preimage T.galois.continuous).inter ((Metric.isOpen_ball.inter isOpen_Ioo).preimage (by fun_prop))
  choose e pe heavy using fun i => exists_weight T (op i) (by
    obtain ⟨z, m⟩ := n.preimage T.surjective
    obtain ⟨t, k⟩ := mem_closure_iff_nhds.1 (show (1 - i.1 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo zero_ne_one]; fin_cases i <;> simp) _
      (Metric.ball_mem_nhds _ (show 0 < c / 6 by positivity))
    exact ⟨z * Z.real (t - Z.pos z), by simpa using m, by simpa only [mem_preimage, Z.pos_mul, Z.pos_real, add_sub_cancel] using k⟩)
    fun _ m => Ioo_subset_Ico_self (by simpa using m.2.2)
  obtain ⟨ε, pε, small⟩ := (eventually_all.2 fun i => eventually_le_nhds (half_pos (pe i))).exists_gt
  refine ⟨ε, pε, (eventually_forall_ge_atTop.2 (eventually_all.2 heavy)).mono fun ξ heavy Y y Q i k q => ?_⟩
  replace heavy := heavy (ξ + i.1) (by simp) i
  set S := {ω | T.θ ω * (Z.real (ξ + i.1))⁻¹ ∈ U i}
  have meas : MeasurableSet S := (op i).measurableSet.preimage (by fun_prop)
  have := Nearly.translates (μ := (window D 1 (ξ + i.1)).restrict S) (ξ := -1) (η := c) (fun p : Nat.Primes => log p) T.measurable_θ measurable_fst T.pos_θ
    (ae_restrict_of_forall_mem meas fun ω m => nearly_near q (c := c / 6) (le_of_eq_of_le (by rw [Real.dist_eq, T.pos_θ_mul_inv, Z.pos_real]; ring_nf) (le_of_lt m.2.1)))
    (half_pos ((pe i).trans heavy)) (by rw [measureReal_restrict_apply_univ]; linarith)
  by_contra no
  refine k (this.mono_ae le_rfl (ae_restrict_of_forall_mem (band_measurableSet ..) fun x m a b => no ⟨x, m, ?_⟩))
  have b : Nearly ((window D 1 (ξ + i.1)).restrict S) ε (c ≤ reply T Y y h x ·) :=
    (Nearly.iff_le pε.le).2 ((Measure.restrict_apply_le _ _).trans ((Nearly.iff_le pε.le).1 b))
  exact (((Nearly.of_ae (ae_restrict_mem meas) le_rfl).and (a.and b)).exists (by rw [measureReal_restrict_apply_univ]; linarith [small i])).imp
    fun ω h => ⟨by simpa using h.1.1, h.2⟩

theorem moved_le (N k : ℕ) [NeZero N] (price C : ℝ) (s : Finset ℕ) (b : ℕ → ℤ) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ σ : ℕ → Z,
    (∀ i ∈ s, Z.pos (σ i) ∈ Icc 0 C) → ∑ i ∈ s, (b i : ℝ) • B.M.ρ (σ i) *ᵥ B.x = 0 → ∀ z, Z.pos z ∈ Icc (√n) (2 * √n) → ∀ δ, IsMetric δ →
      δ (B.autOfVec k n (0, B.act (T.galois z) *ᵥ -∑ i ∈ s, b i • B.act (T.galois (σ i)) *ᵥ B.y) • B.Y price N k n z) (B.Y price N k n z) ≤
        ε + 2 * ∑ i ∈ s, δ (B.Y price N k n z) (B.Y price N k n (z * σ i)) := by
  filter_upwards [B.relation N k price 3 s.card p, tendsto_root.eventually_ge_atTop C, (eventually_all_finset s).2 fun i _ =>
    (tendsto_exp_atTop.comp (tendsto_root.const_mul_atTop three_pos)).eventually_ge_atTop |(b i : ℝ)|] with n h l big σ pos rel z m δ d
  simpa only [_root_.zero_smul, _root_.zero_add] using h s (z * σ ·) b z 0 (B.act (T.galois z) *ᵥ -∑ i ∈ s, b i • B.act (T.galois (σ i)) *ᵥ B.y) le_rfl
    (fun i k => ⟨by have := pos i k; have := sqrt_nonneg n; rw [Z.pos_mul]; clear h; grind, big i k⟩) (by simpa using exp_nonneg _)
    (by simpa [mulVec_sum, mulVec_smul] using congr(B.M.ρ z *ᵥ $rel).symm) (congrArg _ (by simp [mulVec_neg, mulVec_sum, mulVec_smul, -zsmul_eq_mul])) δ d z

theorem exists_plain [Values T] [HasLieCurves T] : ∃ c > 0, ∀ δ > 0, ∃ N > 0, ∃ h > 0, ∃ J : ℕ, ∀ k : ℕ,
    (∀ᶠ n : ℕ in atTop, ∀ ξ ≥ √n, ∀ P ≥ √n, defect T (B.Y 1 N k n) h ξ P ≤ δ) ∧ ∀ w, (ℓ : ℝ) ^ J / ℓ ^ k ≤ ‖w‖ → ∀ᶠ n : ℕ in atTop, ∀ ξ ≥ √n,
      ¬Nearly (onBand Z ξ) c fun z => d2 (B.autOfVec k n (0, B.act (T.galois z) *ᵥ w) • B.Y 1 N k n z) (B.Y 1 N k n z) ≤ c := by
  obtain ⟨c, p, thin⟩ := B.exists_thin
  refine ⟨c / 6, by positivity, fun δ pδ => ?_⟩
  obtain ⟨N, pos, h, ph, thin⟩ := thin δ pδ
  have := NeZero.of_pos pos
  have pl := Rigid.base_pos (ℓ := ℓ)
  obtain ⟨J, moved⟩ := B.le_moved N 1 (half_pos p)
  obtain ⟨J', value⟩ := B.exists_value
  refine ⟨N, pos, h, ph, J' + J + 1, fun k => ⟨(thin k 1 one_pos).mono fun _ h => h.1, fun w big => ?_⟩⟩
  obtain ⟨η, pη, moved⟩ := moved k
  obtain ⟨ε, pε, reply⟩ := exists_reply T (h := 1) (O := {σ | (ℓ : ℝ) ^ J / ℓ ^ k < ‖B.val w σ‖}) (isOpen_lt continuous_const (by fun_prop))
    ((value w).imp fun σ l => lt_of_mul_lt_mul_left (lt_of_lt_of_le (by
      rw [← mul_div_assoc, ← pow_add]; exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (one_lt_two.trans_le Rigid.two_le_base) (by simp)) (by positivity))
        (big.trans l)) (by positivity)) p
  filter_upwards [thin k ε pε, moved, tendsto_root.eventually (eventually_forall_ge_atTop.2 reply)] with n thin moved reply ξ l near
  obtain ⟨i, knows⟩ := thin.2 ξ l
  obtain ⟨x, m, ω, o, a, b⟩ := reply ξ l knows near
  have zero (w) : B.real n (0, w) = 0 := by ext; simp [real_apply]
  have := b.trans (moved (0, B.act (T.galois (x * T.θ ω)) *ᵥ w) (by rw [zero, _root_.norm_zero]; positivity) x⁻¹
    (by rw [Z.pos_inv, abs_le]; constructor <;> linarith [m.1, m.2]) _ (le_of_lt o) (by rw [effect, zero, val_act]; simpa using pη.le) ..).1
  linarith

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
