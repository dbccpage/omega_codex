import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PatchTermNearCycles
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology Matrix Metric
open Polar (pol move invar congruence)
open Newton (dom)
open FormsAsCovers.Infinity.Norm (Setup Atlas Line Same Bounds cx Fn)
open scoped ContDiff

variable {P : Type} {Y : Tests.Space P} {n m N : ℕ} {F : Setup Y} {A : Atlas n F.toFibre} {δ y₀ : ℝ} {x : Point n}

theorem unit_mem {p α : Fin n → ℂ} (one : ‖p‖ = 1) : (unit, p, α) ∈ dom n := ⟨fun (z : p = 0) => by simp [z] at one, by simp [detAt, unit]⟩

theorem exists_eta (n d) : ∃ T ≥ 0, ∀ x ∈ dom n, ‖x.2.1‖ = 1 → ‖Thom.etaPow n d x‖ ≤ T := by
  obtain ⟨T, l⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn (f := fun p => Thom.etaPow n d (unit, p, 0)) fun p m =>
    (ContinuousAt.comp (f := fun p => ((unit, p, 0) : Point n)) ((Thom.etaPow n d).smooth _ (unit_mem (by simpa using m))).continuousAt (by fun_prop)).continuousWithinAt
  refine ⟨max 0 T, le_max_left .., fun x hx one => le_max_of_le_right (le_of_eq_of_le (congrArg _ ?_) (l x.2.1 (by simpa)))⟩
  clear l
  induction d with
  | zero => exact (Thom.oneForm_apply hx).trans (Thom.oneForm_apply (unit_mem one)).symm
  | succ d h => simp only [Thom.etaPow_succ, Thom.fubiniStudyForm_apply hx, Thom.fubiniStudyForm_apply (unit_mem one), h, Thom.wedgeDelLogNormSq, show ∀ i, Newton.dualP i x = Newton.dualP i (unit, x.2.1, 0) from fun _ => by simp [Newton.dualP]]

variable [NeZero n]

theorem exists_small (crude : A.WeakAtlasBound y₀) (d) : ∃ E : ℕ, ∀ {R K Φ x} {t : ℂ}, x ∈ A.Ω → Bounds R x → ‖x.2.1‖ = 1 → IsUnitScalingInvariant Φ → Mild Φ x K → ‖t‖ ≤ 1 →
    A.Small x d (volume d t Φ) (K * R ^ E) := by
  obtain ⟨C, frame⟩ := crude.frame
  obtain ⟨T, T0, eta⟩ := exists_eta n d
  obtain ⟨E, last⟩ := pol fun R => 4 * (R * R) ^ 2 * R ^ 4 * (1 + Fintype.card (Idx n) * R ^ C) ^ 2 *
    (Fintype.card (Finset (Idx n)) * (T * R ^ Fintype.card (Idx n) * (R ^ C) ^ (2 * d)))
  refine ⟨E, fun {R K Φ x t} mem b one ph mild small => ?_⟩
  obtain ⟨p, α, det⟩ := A.ne mem
  obtain ⟨i, frame⟩ := frame R x mem b
  obtain ⟨k, e⟩ := exists_chartLog frame.ne α
  obtain ⟨f, g⟩ := exists_germ p α (mild.1.mono fun y s => ⟨s, fun c d e => ph c d e y⟩)
  have R1 : 1 ≤ R := by linarith [b.two]
  have K0 := mild.nonneg
  have shut := Norm.closed_hessProd fun _ : Fin d => k
  have closed (s) : Norm.Dif s (fun y => t • Norm.hessProd (fun _ : Fin d => k) y) = fun _ => 0 := by
    rw [shut.Dif_smul contDiff_const]; simp [← Pi.zero_def]
  have val := frame.form (w := t • Thom.etaPow n d x) (k := 2 * d) (c := T * R ^ Fintype.card (Idx n))
    (fun _ => by rw [map_smul, etaPow_eq ⟨p, det⟩ frame.ne e, Norm.radial_hessProd, smul_zero]) (fun s ne => by simp [(Thom.etaPow_leaf d).2 x s ne]) fun s =>
      mul_le_mul (by grw [norm_le_pi_norm, norm_smul, small, one_mul, eta x ⟨p, det⟩ one]) (by
        trans ∏ _ ∈ s, R
        · gcongr with a
          · exact fun _ _ => Norm.unitOf_nonneg _
          obtain (_ | _) | _ | _ := a <;> simp [Norm.unitOf, R1, (Polar.norm_point x).2.2.trans b.norm]
        rw [Finset.prod_const]; exact pow_le_pow_right₀ R1 s.card_le_univ) (Finset.prod_nonneg fun _ _ => Norm.unitOf_nonneg _) T0
  rw [etaPow_eq ⟨p, det⟩ frame.ne e] at val
  have u := (Atlas.small_iff (A := A) (u := fun y => t • Norm.hessProd (fun _ : Fin d => k) y)).2 ⟨val, fun s => by rw [closed]; exact .of_le .zero val.nonneg, by
    rw [closed, (Norm.closed_const₂ 0).closed]; exact .of_le .zero val.nonneg⟩
  let S : Point n →L[ℝ] Point n := (ContinuousLinearMap.id ..).prodMap (((1 : ℂ) • ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap ((‖x.2.2‖ : ℂ) • .id ..))
  have lin : Mild (rescale 1 ‖x.2.2‖) (rescale 1 (‖x.2.2‖ : ℂ)⁻¹ x) (R * R) := Mild.linear S R1 (by linarith) (fun y => by
      have := le_mul_of_one_le_left (norm_nonneg y) R1
      obtain ⟨a, c, d⟩ := Polar.norm_point y
      exact norm_prod_le_iff.2 ⟨a.trans this, norm_prod_le_iff.2 ⟨by simpa [S] using c.trans this, (norm_smul_le (‖x.2.2‖ : ℂ) y.2.2).trans
        (mul_le_mul (by simpa using (Polar.norm_point x).2.2.trans b.norm) d (norm_nonneg _) (by linarith))⟩⟩)
    (norm_prod_le_iff.2 ⟨(norm_fst_le x).trans b.norm, by simp [rescale, norm_smul, α, one, R1]⟩)
  obtain ⟨l₀, l₁, l₂⟩ := Norm.Two.der_le (h := f) (lin.comp (g := f.1) (a := K) (by
    convert mild.congr g; simp [rescale, smul_smul, -Complex.coe_smul, α]) (by nlinarith)).2 b
  have up (j) (l : j ≤ 4) : 2 * K * (R * R) ^ 2 * R ^ j ≤ 2 * (2 * K * (R * R) ^ 2) * R ^ 4 :=
    mul_le_mul (le_mul_of_one_le_left (by positivity) one_le_two) (pow_le_pow_right₀ R1 l) (by positivity) (by positivity)
  refine ((u.smul (shut.1.const_smul t) frame (l₀.trans (by simpa using up 0)) (fun s a => (l₁ s a).trans (up 2 (by simp))) l₂).congr
    ((volume_eq ⟨p, det⟩ frame.ne g e d t).mono fun y e => (smul_comm ..).trans e)).of_le ?_
  exact le_of_eq_of_le (by simp only [← mul_assoc]; congr 5; ring) (mul_le_mul_of_nonneg_left (last R b.two) K0)

theorem weighs_compact (crude : A.WeakAtlasBound y₀) (l : Line F) (m) : ∃ E : ℕ, ∀ R ≥ 2, ∀ K ≥ 0, ∀ {Φ D} {t : ℂ}, F.Concave D → Thom.Inside A y₀ D →
    (∀ x y, Same A.Γ x y → Φ y = Φ x) → (∀ x ∈ A.Ω, ∃ y, Same A.Γ x y ∧ (Φ =ᶠ[𝓝 y] 0 ∨ Bounds R y ∧ ‖y.2.1‖ = 1 ∧ Mild Φ y K)) → ‖t‖ ≤ 1 →
    Weighs m A l D (volume (m + 1) t Φ) (K * R ^ E) := by
  obtain ⟨C, small⟩ := exists_small crude (m + 1)
  obtain ⟨T, -, norm⟩ := A.exists_norm m l
  obtain ⟨j, cut⟩ := Norm.exists_cutoff crude.count
  obtain ⟨E, last⟩ := pol fun R => R ^ C * T
  refine ⟨E, fun R two K K0 Φ D t z ⟨M, y₁, q, lt, inside⟩ inv h le => ?_⟩
  have ph : IsUnitScalingInvariant Φ := fun c d e x => inv _ _ ⟨1, one_mem _, c, d, e, by simp [Norm.translate]⟩
  obtain ⟨χ, cut⟩ := cut R two
  obtain ⟨f, good, out, eq⟩ := crude.exists_good cut (δ := (max M 1)⁻¹) (by positivity) q lt
  have back {x y} {Q : Point n → Prop} (s : Same A.Γ x y) (e : ∀ᶠ y in 𝓝 y, Q y) : ∀ᶠ x in 𝓝 x, ∃ y, Same A.Γ x y ∧ Q y := by
    obtain ⟨γ, m, s, t, u, rfl⟩ := s
    filter_upwards [(Norm.translateRescaleCLM γ.1 s t).continuous.tendsto x e] with z k using ⟨_, ⟨γ, m, s, t, u, rfl⟩, k⟩
  obtain ⟨leaf, deg⟩ := Thom.etaPow_leaf (n := n) (m + 1)
  have piece : A.Piece (m + 1) (volume (m + 1) t fun x => f.1 x * Φ x) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, ⟨fun c d e u v x s => ?_, fun x => ?_, fun x => ?_⟩, fun x s ne => by simp [volume, deg x s ne],
      fun γ k x => ?_, good.2.imp fun K => .imp_right (.imp_right fun r x ne => r x fun z => ne (by simp [volume, z]))⟩
    · by_cases k : x ∈ A.Ω
      · obtain ⟨_, ⟨γ, g, c, d, u, rfl⟩, o⟩ := h x k
        have s : ContDiffAt ℝ ∞ Φ x := (ContDiffAt.comp (g := Φ) x (o.elim (Mild.zero · le_rfl |>.1) (·.2.2.1)).self_of_nhds
          ((Norm.translateRescaleCLM γ.1 c d).contDiff.restrict_scalars ℝ).contDiffAt).congr_of_eventuallyEq (.of_forall fun y => (inv _ _ ⟨γ, g, c, d, u, rfl⟩).symm)
        exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt x (f.2.1.contDiffAt.mul s))).smul
          ((Thom.etaPow n _).smooth x ⟨(A.ne k).1, (A.ne k).2.2⟩)
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((out x k).mono fun y e => by simp [volume, e])
    · simp only [volume, Pi.smul_apply, mul_smul_comm, leaf.1 c d e u v, f.2.2 c d (by simp [u, v]) x, ph c d (by simp [u, v]) x]
    iterate 2 simp only [volume, map_smul, smul_comm _ (t * _), ← Finset.smul_sum, leaf.2, leaf.3, smul_zero]
    have := Thom.fixedBy_of (w := Thom.etaPow n (m + 1)) (γ := γ) (fun x => by rw [← Newton.right_apply, Thom.right_etaPow]) x
    simp only [volume, map_smul, this, good.1 γ k, inv x (Norm.translate γ.1 x) ⟨γ, k, 1, 1, by simp, by simp [rescale]⟩]
  have one {x y} (m : x ∈ A.points D) (s : Same A.Γ x y) (b : Bounds R y) : f.1 =ᶠ[𝓝 y] 1 :=
    (eq y (inv_le_of_inv_le₀ (norm_pos_iff.2 b.det) (le_max_of_le_left (by
      rw [s.base.1]; linarith [(inside x m).2, norm_nonneg (detAt x), norm_nonneg (yAt x)]))) (s.base.2 ▸ (inside x m).1)).trans (cut.one _ b)
  obtain ⟨G, v, e⟩ := piece.exists_green
  have fade (a m) := (v a m).fades z.le
  obtain ⟨_, single⟩ := Atlas.exists_single l z.div z.le fade fun x _ => e x
  have bound := norm single (fun _ => v) z le_rfl (a := K * R ^ C) (by positivity) fun x mem => by
    obtain ⟨y, s, o | ⟨b, p, mild⟩⟩ := h x mem.1
    · exact Atlas.jetLE_zero.congr ((Norm.jet_congr (w := 0) ((back s o).mono fun x ⟨y, s, o⟩ => by simp [volume, ← inv x y s, o])).trans Norm.jet_zero) (by positivity)
    have k := crude.mem (norm_pos_iff.1 (p ▸ one_pos)) (norm_pos_iff.1 ((Real.exp_pos _).trans_le b.α)) b.det (s.base.2 ▸ (inside x mem).1.trans_lt lt)
    exact (((small k b p ph mild le).congr ((one mem s b).mono fun y e => by simp [volume, e])).same s piece.leaf piece.fixed ⟨_, piece.1, .rfl⟩).jetLE
  refine Weighs.congr (a := K * R ^ C * T) ⟨G, by simpa [Atlas.degree] using bound, fade, fun x _ => e x⟩ (fun x mem => ?_) (by grw [mul_assoc, last R two])
  obtain ⟨y, s, o | ⟨b, -⟩⟩ := h x mem.1
  · exact (back s o).mono fun x ⟨y, s, o⟩ => by simp [volume, ← inv x y s, o]
  · exact (back s (one mem s b)).mono fun x ⟨y, s, o⟩ => by simp [volume, ← Atlas.apply_same good.1 s, o]

theorem rho_eq (x : Point n) : Thom.rho x = len (x.2.2 ᵥ* (of x.1)⁻¹) * len x.2.1 := by simp only [Thom.rho, Newton.βC_apply]; rfl

def cutoff (x : Point n) : ℝ := Real.smoothTransition ((1 + 1) ^ 2 - Thom.rho x ^ 2)

theorem cutoff_move {γ : Matrix (Fin n) (Fin n) ℂ} (u : IsUnit γ.det) (x) : cutoff (move 1 γ x) = cutoff x := by
  simp [cutoff, rho_eq, move, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left γ _ u]

theorem smooth_rho (hx : x ∈ dom n) : ContDiffAt ℝ ∞ (fun x => Thom.rho x ^ 2) x :=
  (Complex.reCLM.contDiff.comp_contDiffAt x (Newton.Coef.smooth (Thom.sqC Newton.βC * Thom.sqC Newton.pC) x hx)).congr_of_eventuallyEq (.of_forall fun y => by
    rw [Function.comp_apply, Thom.rho_sq, Complex.reCLM_apply, Complex.ofReal_re])

theorem smooth_cutoff (hx : x ∈ dom n) : ContDiffAt ℝ ∞ cutoff x := Real.smoothTransition.contDiff.comp_contDiffAt x (contDiffAt_const.sub (smooth_rho hx))

theorem cutoff_zero (hx : x ∈ dom n) (one : ‖x.2.1‖ = 1) (l : 3 ≤ ‖x.2.2 ᵥ* (of x.1)⁻¹‖) : cutoff =ᶠ[𝓝 x] 0 := by
  have : 3 ≤ Thom.rho x := by rw [rho_eq]; nlinarith [Polar.norm_le_len' x.2.1, Polar.norm_le_len' (x.2.2 ᵥ* (of x.1)⁻¹)]
  filter_upwards [(smooth_rho hx).continuousAt.eventually_const_lt (u := 4) (by nlinarith)] with y l
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

variable (n) in
theorem mild_cutoff : ∃ E : ℕ, ∀ B ≥ 2, ∀ x : Point n, ‖x‖ ≤ B → Sized B (of x.1) → ‖x.2.1‖ = 1 → Mild cutoff x (B ^ E) := by
  have mem : {unit} ×ˢ sphere 0 1 ×ˢ closedBall 0 3 ⊆ dom n := by rintro ⟨_, p, α⟩ ⟨rfl : _ = _, m, -⟩; exact unit_mem (by simpa using m)
  obtain ⟨T, bd⟩ := (isCompact_singleton.prod ((isCompact_sphere ..).prod (isCompact_closedBall ..))).exists_bound_of_continuousOn
    (f := fun x (i : Fin 3) => ‖iteratedFDeriv ℝ i cutoff x‖) fun x m =>
      (continuousAt_pi.2 fun i => ((smooth_cutoff (mem m)).continuousAt_iteratedFDeriv (mod_cast le_top)).norm).continuousWithinAt
  obtain ⟨E, last⟩ := pol fun B => 2 * T * ((n * B) ^ 2 * B) ^ 2
  refine ⟨E, fun B two x le s one => ?_⟩
  obtain l | l := le_total 3 ‖x.2.2 ᵥ* (of x.1)⁻¹‖
  · exact .zero (cutoff_zero ⟨norm_pos_iff.1 (one ▸ one_pos), s.1.ne_zero⟩ one l) (by positivity)
  have m : move 1 (of x.1)⁻¹ x ∈ {unit} ×ˢ sphere 0 1 ×ˢ closedBall 0 3 := by simp [move, unit, mul_nonsing_inv _ s.1, one, l]
  have : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  exact (((mild_move (by linarith) (one_le two) s.3 le).comp (g := cutoff) (a := T) ⟨eventually_of_mem (Newton.isOpen_dom.mem_nhds (mem m)) fun _ => smooth_cutoff,
    fun i k => by simpa using (pi_norm_le_iff_of_nonempty _).1 (bd _ m) ⟨i, by omega⟩⟩ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith)) (by linarith))).mono (last B two)).congr
      (.of_forall fun y => (cutoff_move s.inv.1 y).symm)

theorem exists_between (pos : 0 < δ) : ∃ E : ℕ, ∀ B ≥ 2, B ≤ B ^ E ∧ ∀ {h} {x : Point n}, Sized B h → Sized B (of x.1) → ‖x.2.1‖ = 1 →
    (∀ᶠ y in 𝓝 x, cutoff y = bump pos (0 : Fin n × Fin n → Fin n × Fin n → ℂ) (invar (move h 1 y)).2) ∨ Bounds (B ^ E) x := by
  obtain ⟨c, c3, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (3 : ℝ)).and ((eventually_gt_atTop δ).and ((eventually_gt_atTop (n * n : ℝ)).and (eventually_gt_atTop (δ / 8)⁻¹)))).exists
  obtain ⟨E, last⟩ := pol fun B => B + c * (n * B)
  refine ⟨E, fun B two => ?_⟩
  replace last := last B two
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  have W : 0 < n * B := by positivity
  have up : B ≤ B ^ E := by nlinarith
  refine ⟨up, fun {h x} s g one => ?_⟩
  have hx : x ∈ dom n := ⟨norm_pos_iff.1 (one ▸ one_pos), g.1.ne_zero⟩
  have right {γ : Matrix (Fin n) (Fin n) ℂ} (s : Sized B γ) (v) : ‖v ᵥ* γ‖ ≤ n * B * ‖v‖ :=
    (pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot (norm_le_pi_norm v) (s.2 · i)).trans (by linarith)
  have left {γ : Matrix (Fin n) (Fin n) ℂ} (s : Sized B γ) (v) : ‖γ *ᵥ v‖ ≤ n * B * ‖v‖ :=
    (pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot (s.2 i) (norm_le_pi_norm v)).trans (by linarith)
  have lim : Tendsto (fun y => ‖(invar (move h 1 y)).2‖) (𝓝 x) (𝓝 ‖(invar (move h 1 x)).2‖) :=
    ((Polar.contDiff_invar (k := 0)).continuous.comp (Polar.moveContinuousLinearMap₂ h 1).continuous).snd.norm.tendsto x
  obtain l | lo := le_total (n * B * ‖x.2.2‖) c⁻¹
  · have r : Thom.rho x ≤ 1 := by
      rw [rho_eq]; refine (mul_le_mul (Polar.len_le' _) (Polar.len_le' _) (Real.sqrt_nonneg _) (by positivity)).trans ?_
      grw [right g.inv, l, one, mul_one, mul_right_comm, c₂, mul_inv_le_one]
    have u (a) : ‖Polar.outerProductEntry (move h 1 x) a‖ ≤ c⁻¹ := by
      simp only [Polar.outerProductEntry, move, vecMul_one, norm_mul]; grw [norm_le_pi_norm (h *ᵥ _), norm_le_pi_norm x.2.2, left s, one, mul_one, l]
    have u : ‖(invar (move h 1 x)).2‖ ≤ c⁻¹ * 1 := (pi_norm_le_iff_of_nonempty _).2 fun a => (pi_norm_le_iff_of_nonempty _).2 fun b =>
      norm_mul_le_of_le (u a) (by rw [Complex.norm_conj]; exact (u b).trans (inv_le_one_of_one_le₀ (by linarith)))
    have : 0 ≤ Thom.rho x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    left
    filter_upwards [(smooth_rho hx).continuousAt.eventually_lt_const (u := 2) (by nlinarith),
      lim.eventually_le_const (u := δ / 8) (by linarith [inv_lt_of_inv_lt₀ (by positivity) c₃])] with y a b
    exact (Real.smoothTransition.one_of_one_le (by linarith)).trans (ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 b)).symm
  obtain l | hi := le_total (c * (n * B)) ‖x.2.2‖
  · have a := right g (x.2.2 ᵥ* (of x.1)⁻¹)
    have b := left s.inv (h *ᵥ x.2.1)
    rw [vecMul_vecMul, nonsing_inv_mul _ g.1, vecMul_one] at a
    rw [mulVec_mulVec, nonsing_inv_mul _ s.1, one_mulVec, one] at b
    have u : c ≤ ‖(move h 1 x).2.1‖ * ‖(move h 1 x).2.2‖ := by simp only [move, vecMul_one]; grw [← l]; nlinarith
    left
    filter_upwards [cutoff_zero hx one (by nlinarith), lim.eventually_const_le (u := δ / 4) (by nlinarith [norm_sq_le (move h 1 x)])] with y a b
    exact a.trans (ContDiffBump.zero_of_le_dist _ (by rwa [dist_zero_right])).symm
  refine .inr ⟨by linarith, norm_prod_le_iff.2 ⟨norm_matrix.2 (g.mono up).2, norm_prod_le_iff.2 ⟨by linarith, by linarith⟩⟩, hx.2, (g.mono up).3,
    one ▸ inv_le_one_of_one_le₀ (by linarith), ?_⟩
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) (show c * (n * B) ≤ _ by linarith [Real.add_one_le_exp (B ^ E)])).trans (by rwa [mul_inv, mul_inv_le_iff₀' W])

theorem weighs_rest (crude : A.WeakAtlasBound y₀) (group : A.Γ = congruence n N) (tiny : Tiny n N δ) (pos : 0 < δ) (l : Line F) (m C : ℕ) : ∃ E : ℕ, ∀ B ≥ 2,
    ∀ {h K a D}, Sized B h → F.Concave D → Thom.Inside A y₀ D → 0 < K → Bit N δ h B K C a → ∀ t : ℂ, ‖t‖ ≤ 1 →
      Weighs m A l D (volume (m + 1) t fun x => a x * (cutoff x - tips pos N h x)) (K * B ^ E) := by
  let χ := bump pos (0 : Fin n × Fin n → Fin n × Fin n → ℂ)
  obtain ⟨E₁, weighs⟩ := weighs_compact crude l m
  obtain ⟨E₂, between⟩ := exists_between (n := n) pos
  obtain ⟨E₃, cut⟩ := mild_cutoff n
  obtain ⟨E₄, bum⟩ := exists_power ((χ.hasCompactSupport.hasTemperateGrowth χ.contDiff).comp temperate_invar)
  obtain ⟨E₅, big⟩ := pol fun R => 4 * (R ^ C * (R ^ E₃ + 2 * ((n * R) ^ 2 * R + 2) ^ E₄ * ((n * R) ^ 2 * R + 2) ^ 2))
  obtain ⟨E, last⟩ := pol fun B => ((B + n * (B * 2)) ^ E₂) ^ E₅ * ((B + n * (B * 2)) ^ E₂) ^ E₁
  refine ⟨E, fun B two h K a D s z ins k bit t small => ?_⟩
  have up : B ≤ B + n * (B * 2) := le_add_of_nonneg_right (by positivity)
  obtain ⟨le, between⟩ := between _ (two.trans up)
  replace last := last B two
  generalize (B + n * (B * 2)) ^ E₂ = R at le between last
  have R2 : 2 ≤ R := by linarith
  refine (weighs R R2 (K * R ^ E₅) (by positivity) z ins ?_ (fun x mem => ?_) small).congr (fun _ _ => .rfl) (by grw [mul_assoc, last])
  · rintro x _ ⟨γ, m, c, d, e, rfl⟩
    rw [group] at m
    rw [phase_invariant_tips c d e, Polar.translate_eq, bit.label (x := rescale c d (move 1 γ.1 x)) (y := move 1 γ.1 x) rfl, bit.fixed m,
      tips, spread_move m, ← cutoff_move (γ := γ.1) (by simp) x]
    simp only [cutoff, Thom.rho_rescale, e, one_mul]
  obtain ⟨p, α, det⟩ := A.ne mem
  by_cases e : ∃ γ ∈ congruence n N, dist (move h γ.1 x).1 unit < δ
  swap
  · exact ⟨x, ⟨1, one_mem _, 1, 1, by simp, by simp [Norm.translate, rescale]⟩, .inl ((eventually_ball s.1 det.isUnit (show δ / 8 < δ by linarith)).mono fun y l =>
      by_contra fun ne => e ((bit.support (left_ne_zero_of_mul ne)).imp fun γ m => ⟨m.1, l _ m.2⟩))⟩
  obtain ⟨y, same, one, d⟩ : ∃ y, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ dist (move h 1 y).1 unit < δ := by
    obtain ⟨γ, m, l⟩ := e
    refine ⟨_, ⟨γ, group ▸ m, (‖x.2.1‖ : ℂ)⁻¹, ‖x.2.1‖, by simp [p], rfl⟩, by simp [rescale, Norm.translate, norm_smul, p], ?_⟩
    rwa [Polar.move_rescale, Polar.translate_eq, Polar.move_move, mul_one, mul_one]
  have g := (s.inv.mul (tiny.sized d.le)).mono (b := B + n * (B * 2)) (by linarith)
  rw [move_fst, mul_one, nonsing_inv_mul_cancel_left _ _ s.1] at g
  have eq : (fun x => a x * (cutoff x - tips pos N h x)) =ᶠ[𝓝 y] fun x => a x * (cutoff x - χ (invar (move h 1 x)).2) := (eventually_dist d).mono fun x d => by
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
    obtain ⟨γ, m, l⟩ := bit.support ne
    obtain rfl := tiny.rigid (h * of x.1) γ m (by simpa [move] using d) (le_trans l (by linarith))
    rw [tiny.tips_eq pos m d, tip, ContDiffBump.one_of_mem_closedBall (bump pos (origin n).1) ((dist_bare (δ := δ / 8) (v := invar (move h (1 : Matrix.SpecialLinearGroup (Fin n) ℂ).1 x))).1 l), one_mul]; rfl
  refine ⟨y, same, (between (s.mono up) g one).imp (fun e => eq.trans (e.mono fun _ e => by simp [e, χ])) fun b => ⟨b, one, ?_⟩⟩
  have : 0 ≤ (n * R) ^ 2 * R := by positivity
  have mv := (mild_move (by linarith) (s.mono (up.trans le)).2 (one_le R2) b.norm).mono (b := (n * R) ^ 2 * R + 2) (by linarith)
  exact (((bit.mild R (up.trans le) y b.norm (g.mono le)).mul ((cut R R2 y b.norm (g.mono le) one).sub
    (mv.comp (bum ((n * R) ^ 2 * R + 2) (by linarith) _ (by simpa using mv.2 0 (by simp))) (by linarith)))).congr eq).mono
      (le_of_eq_of_le (by simp only [mul_assoc, mul_left_comm K]) (mul_le_mul_of_nonneg_left (big R R2) k.le))

end FormsAsCovers.Infinity.Exact
