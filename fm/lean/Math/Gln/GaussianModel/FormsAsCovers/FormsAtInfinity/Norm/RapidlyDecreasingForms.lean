import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.CompactSupportLimits
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.InvariantCutoff

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology Matrix
open scoped ContDiff

local notation "θ" => Real.smoothTransition

variable {P : Type} {Y : Space P} {n m : ℕ} {x y : Point n} {R c : ℝ}

theorem Same.base {Γ} (h : Same Γ x y) : detAt y = detAt x ∧ ‖yAt y‖ = ‖yAt x‖ := by
  obtain ⟨γ, -, c, d, e, rfl⟩ := h
  have g : of (rescale c d (translate γ.1 x)).1 = of x.1 * γ.1 := rfl
  have k : detAt (rescale c d (translate γ.1 x)) = detAt x := by simp [detAt, g]
  refine ⟨k, ?_⟩
  simp only [yAt, k, g, adjugate_mul_distrib, norm_div]
  show ‖(d • x.2.2 ᵥ* γ.1) ⬝ᵥ _ *ᵥ c • x.2.1‖ / _ = _
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, norm_smul, e, one_mul, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc,
    mul_adjugate, γ.2, one_smul, one_mul]

theorem Two.der_le {h : Fn n} (t : Two (h.1 ∘ rescale 1 ‖x.2.2‖) (rescale 1 (‖x.2.2‖ : ℂ)⁻¹ x) c) (b : Bounds R x) : ‖cx h x‖ ≤ c ∧
    (∀ s a, ‖der s a (cx h) x‖ * unitOf x a ≤ c * R ^ 2) ∧ ∀ a b, ‖hessianMatrix (cx h) x a b‖ * unitOf x a * unitOf x b ≤ 2 * c * R ^ 4 := by
  have pos : 0 < ‖x.2.2‖ := (Real.exp_pos _).trans_le b.α
  have two := b.two
  have hc := (norm_nonneg _).trans (t 0 (by simp))
  obtain ⟨T, hT⟩ : ∃ T : Point n →L[ℂ] Point n, ∀ v, T v = rescale 1 (‖x.2.2‖ : ℂ)⁻¹ v := ⟨translateRescaleCLM 1 1 (‖x.2.2‖ : ℂ)⁻¹, by simp [translateRescaleCLM_apply]⟩
  let S : Point n →L[ℝ] Point n := (translateRescaleCLM 1 1 ‖x.2.2‖).restrictScalars ℝ
  have hS : rescale 1 ‖x.2.2‖ = S := by ext1; simp [S, translateRescaleCLM_apply]
  have inv (v) : S (T v) = v := by simp [← hS, hT, rescale, smul_smul, -Complex.coe_smul, pos.ne']
  have k (i) (l : i ≤ 2) (v) : ‖iteratedFDeriv ℝ i (cx h) x v‖ ≤ c * ∏ j, ‖T (v j)‖ := by
    have := t i l
    rw [hS, ← hT, ← Complex.ofRealLI.norm_iteratedFDeriv_comp_left (h.2.1.comp S.contDiff).contDiffAt (mod_cast le_top)] at this
    have r : ‖iteratedFDeriv ℝ i (cx h ∘ S) (T x) (T ∘ v)‖ ≤ _ := ContinuousMultilinearMap.le_of_opNorm_le this _
    simpa [S.iteratedFDeriv_comp_right (smooth h) _ (i := i) (mod_cast le_top), inv] using r
  have k₁ (v) : ‖fderiv ℝ (cx h) x v‖ ≤ c * ‖T v‖ := by simpa using k 1 (by simp) ![v]
  have k₂ (v w) : ‖fderiv ℝ (fderiv ℝ (cx h)) x v w‖ ≤ c * (‖T v‖ * ‖T w‖) := by simpa [iteratedFDeriv_two_apply] using k 2 le_rfl ![v, w]
  have w₁ (e v) : ‖Newton.wirtingerDeriv e (cx h) x v‖ ≤ c * ‖T v‖ := by
    grw [Newton.wirtingerDeriv, norm_smul, norm_sub_le, norm_smul, k₁, k₁]; simp [norm_smul]; linarith
  have w₂ (e e' v w) : ‖Newton.wirtingerSecondDeriv e e' (cx h) x v w‖ ≤ c * (‖T v‖ * ‖T w‖) := by
    simp only [Newton.wirtingerSecondDeriv]
    grw [norm_smul, norm_add_le, norm_sub_le, norm_sub_le, norm_smul, norm_smul, norm_smul, k₂, k₂, k₂, k₂]; simp [norm_smul]; linarith
  have r := b.norm
  simp only [norm_prod_le_iff] at r
  have len (s a) : ‖T (vec s a x)‖ * unitOf x a ≤ R ^ 2 := by
    have u : unitOf x a ≤ R := by unfold unitOf; split <;> linarith
    have o (i j : Fin n) : ‖(Pi.single i 1 : Fin n → ℂ) j‖ ≤ 1 := by rw [Pi.single_apply]; split_ifs <;> simp
    have sl (t) : ‖T (slide x t)‖ * unitOf x a ≤ R ^ 2 := by
      refine sq R ▸ mul_le_mul ?_ u (unitOf_nonneg _) (by linarith)
      have p : 0 ≤ R := by linarith
      rcases t with t | t <;> simp [hT, rescale, slide, pi_norm_le_iff_of_nonneg p] <;> intro i j <;> grw [o, norm_le_pi_norm] <;> linarith
    have one : 1 ≤ R ^ 2 := by nlinarith
    rcases s <;> rcases a with a | a <;> simp only [vec, map_neg, norm_neg, sl] <;> rcases a with a | a <;> refine le_trans ?_ one <;>
      simp [hT, rescale, dir, unitOf, Pi.norm_single, norm_smul, pos.ne']
  have u := unitOf_nonneg (x := x)
  refine ⟨by simpa using k 0 (by simp) 0, fun s a => by have := u a; grw [der, w₁, mul_assoc, len], fun a b => ?_⟩
  have p (s t) := mul_le_mul_of_nonneg_left (mul_le_mul (len s a) (len t b) (mul_nonneg (norm_nonneg _) (u b)) (sq_nonneg R)) hc
  have := u a; have := u b
  grw [hessianMatrix, curl_eq (smooth h), norm_sub_le, w₂, w₂]
  linarith [p false true, p true false]

namespace Atlas

variable {F : Fibre Y} {A : Atlas n F} {y₀ : ℝ}

structure WeakAtlasBound (A : Atlas n F) (y₀ : ℝ) : Prop where
  count : ∃ N : ℕ, ∀ B ≥ (2 : ℝ), ∃ s : Finset A.Γ, s.card ≤ B ^ N ∧ ∀ γ : A.Γ, (∀ i k, ‖γ.1.1 i k‖ ≤ B) → γ ∈ s
  mem {x : Point n} : x.2.1 ≠ 0 → x.2.2 ≠ 0 → detAt x ≠ 0 → ‖yAt x‖ < y₀ → x ∈ A.Ω
  frame : ∃ C : ℕ, ∀ R, ∀ x ∈ A.Ω, Bounds R x → ∃ i, Frame (A.short x) x i (R ^ C)

theorem WeakAtlasBound.exists_good (h : A.WeakAtlasBound y₀) {C T χ δ y₁} (k : IsCutoff A.Γ C T χ) (p : 0 < δ) (q : 0 ≤ y₁) (lt : y₁ < y₀) :
    ∃ f, A.Good f ∧ (∀ x ∉ A.Ω, f.1 =ᶠ[𝓝 x] 0) ∧ ∀ x, δ ≤ ‖detAt x‖ → ‖yAt x‖ ≤ y₁ → f.1 =ᶠ[𝓝 x] χ := by
  obtain ⟨y₂, l₁, l₂⟩ := exists_between lt
  have gap : 0 < y₂ ^ 2 - y₁ ^ 2 := by nlinarith
  let a (x : Point n) := 3 * (‖detAt x‖ ^ 2 / δ ^ 2) - 1
  let b (x : Point n) := 2 * ((y₂ ^ 2 - ‖yAt x‖ ^ 2) / (y₂ ^ 2 - y₁ ^ 2))
  let κ (x) := θ (a x) * θ (b x)
  have sa : ContDiff ℝ ∞ a := (contDiff_const.mul ((Newton.contDiff_detAt.norm_sq ℂ).div_const _)).sub contDiff_const
  have sb {x} (ne : detAt x ≠ 0) : ContDiffAt ℝ ∞ b x := by
    refine contDiffAt_const.mul ((contDiffAt_const.sub (.norm_sq ℂ (ContDiffAt.mul (ContDiff.contDiffAt ?_) (Newton.contDiff_detAt.contDiffAt.inv ne)))).div_const _)
    simp only [mulVec, dotProduct, adjugate_apply, det_apply', updateRow_apply, of_apply]
    exact .sum fun _ _ => .mul (by fun_prop) (.sum fun _ _ => .mul (.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => by
      split_ifs <;> fun_prop)) (by fun_prop))
  have same {x y} (s : Same A.Γ x y) : κ y = κ x := by simp only [κ, a, b, s.base]
  have supp {x} (m : x ∈ tsupport κ) : detAt x ≠ 0 ∧ ‖yAt x‖ < y₀ := by
    have ne : detAt x ≠ 0 := fun z => notMem_tsupport_iff_eventuallyEq.2 (((sa.continuous.tendsto x).eventually_le_const (u := 0) (by simp [a, z])).mono
      fun y l => mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos l) _) m
    exact ⟨ne, not_le.1 fun l => notMem_tsupport_iff_eventuallyEq.2 (((sb ne).continuousAt.tendsto.eventually_le_const (u := 0)
      (mul_neg_of_pos_of_neg two_pos (div_neg_of_neg_of_pos (by nlinarith) gap))).mono fun y l => mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos l)) m⟩
  have out (x) (m : x ∉ A.Ω) : κ * χ =ᶠ[𝓝 x] 0 := by
    by_cases s : x ∈ tsupport κ
    · exact ((k.smooth x (supp s).1).2 (by by_contra! ne; exact m (h.mem ne.1 ne.2 (supp s).1 (supp s).2))).mono fun _ => mul_eq_zero_of_right _
    · exact (notMem_tsupport_iff_eventuallyEq.1 s).mono fun _ e => mul_eq_zero_of_left e _
  refine ⟨⟨κ * χ, contDiff_iff_contDiffAt.2 fun x => ?_, fun c d e x => congrArg₂ (· * ·) (same ⟨1, one_mem _, c, d, e, by simp⟩) (k.phase_invariant c d e x)⟩,
    ⟨fun γ m x => congrArg₂ (· * ·) (same ⟨γ, m, 1, 1, by simp⟩) (k.invariant γ m x), ?_⟩, out, fun x d l => ?_⟩
  · by_cases m : x ∈ A.Ω
    · exact ((temperate_step.1.comp sa).contDiffAt.mul (temperate_step.1.contDiffAt.comp x (sb (A.ne m).2.2))).mul (k.smooth x (A.ne m).2.2).1
    · exact contDiffAt_const.congr_of_eventuallyEq (out x m)
  · obtain ⟨s, t, pos, r⟩ := k.support
    obtain ⟨c, d⟩ : Continuous (sqG (n := n)) ∧ Continuous (sqU (n := n)) := by simpa using continuous_sq (n := n) 1
    refine ⟨{x | x ∈ tsupport κ ∧ ‖x.2.1‖ = 1 ∧ sqG x + sqU x ≤ s ∧ t ≤ sqU x},
      fun x ⟨m, e, _, l⟩ => h.mem (fun z => by simp [z] at e) (fun z => l.not_gt (by simpa [sqU, sqLen, z])) (supp m).1 (supp m).2,
      (isCompact_closedBall 0 (1 + s)).of_isClosed_subset ((isClosed_tsupport κ).inter ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_le (c.add d) continuous_const).inter (isClosed_le continuous_const d)))) fun x ⟨_, e, l, _⟩ => ?_, fun x ne => ?_⟩
    · have u := le_sqU x
      have g : 0 ≤ sqG x := Finset.sum_nonneg fun _ _ => sqLen_nonneg _
      rw [e] at u
      simp only [mem_closedBall_zero_iff, norm_prod_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by linarith [le_sqG x i], by linarith, by nlinarith⟩
    obtain ⟨γ, m, l⟩ := r x (right_ne_zero_of_mul ne)
    have z : x.2.1 ≠ 0 := fun z => l.2.not_gt (by simpa [sqU, sqLen, translate, z])
    have e : ‖(‖x.2.1‖ : ℂ)⁻¹ * ‖x.2.1‖‖ = 1 := by simp [z]
    have s : Same A.Γ x _ := ⟨γ, m, _, _, e, rfl⟩
    exact ⟨_, ⟨subset_tsupport κ ((same s).trans_ne (left_ne_zero_of_mul ne)), by simp [rescale, translate, norm_smul, z],
      by rw [sqU_rescale, e, one_pow, one_mul]; exact l⟩, s⟩
  filter_upwards [(sa.continuous.tendsto x).eventually_const_le (u := 1) (by simp only [a]; grw [← d]; norm_num [p.ne']),
    (sb (norm_pos_iff.1 (p.trans_le d))).continuousAt.tendsto.eventually_const_le (u := 1) (by simp only [b]; grw [l]; simp [gap.ne'])] with y u v
  simp [κ, Real.smoothTransition.one_of_one_le u, Real.smoothTransition.one_of_one_le v]

theorem WeakAtlasBound.limit' (h : A.WeakAtlasBound y₀) : ∃ a : ℕ, ∀ {m Z δ y₁} {w : Point n → ExteriorFockSpace (Idx n)}, 0 < δ → 0 ≤ y₁ → y₁ < y₀ →
    (∀ x ∈ A.points Z, δ ≤ ‖detAt x‖ ∧ ‖yAt x‖ ≤ y₁) → (∀ x ∈ A.Ω, ContDiffAt ℝ ∞ w x) → IsLeafForm w →
    (∀ x, HasDegree (2 * m) (w x)) → (∀ γ ∈ A.Γ, FixedBy γ.1 w) →
    (∃ C, ∀ x ∈ A.points Z, ∃ y R, Same A.Γ x y ∧ Bounds R y ∧ A.Small y m w (C / R ^ a)) → A.Limit Z m (jet w) := by
  obtain ⟨j, cut⟩ := exists_cutoff h.count
  obtain ⟨k, frame⟩ := h.frame
  obtain ⟨a, pow⟩ := exists_pow (f := fun R => 1 + 2 * R ^ j * R ^ 4 * (1 + Fintype.card (Idx n) * R ^ k) ^ 2) (by fun_prop)
  refine ⟨a + 1, fun {m Z δ y₁ w} p q lt inside sm leaf deg fixed rapid ε e => ?_⟩
  obtain ⟨C, rapid⟩ := rapid
  obtain ⟨T, two, big⟩ := exists_ge_ge 2 (C / ε)
  obtain ⟨χ, cut⟩ := cut T two
  obtain ⟨f, good, out, eq⟩ := h.exists_good cut p q lt
  have piece : A.Piece m fun x => cx f x • w x := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, ⟨fun c d e u v x s => ?_, fun x => ?_, fun x => ?_⟩, fun x s ne => by simp [deg x s ne],
      fun γ m x => by simp only [map_smul, fixed γ m x, cx, good.1 γ m],
      good.2.imp fun K => .imp_right (.imp_right fun r x ne => r x (Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul ne)))⟩
    · by_cases m : x ∈ A.Ω
      · exact (smooth f).contDiffAt.smul (sm x m)
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((out x m).mono fun y e => by simp [cx, e])
    · simp only [Pi.smul_apply, mul_smul_comm, leaf.1 c d e u v, phase_invariant f c d (by simp [u, v])]
    all_goals simp only [map_smul, smul_comm _ (cx f x), ← Finset.smul_sum, leaf.2, leaf.3, smul_zero]
  refine ⟨_, piece, fun x mem => ?_⟩
  obtain ⟨y, R, same, b, small⟩ := rapid x mem
  obtain ⟨d, l⟩ : δ ≤ ‖detAt y‖ ∧ ‖yAt y‖ ≤ y₁ := by simpa only [same.base] using inside x mem
  have two := b.two
  rcases le_total R T with le | le
  · refine jetLE_zero.congr (sub_eq_zero.2 (jet_congr ?_)) e.le
    obtain ⟨γ, m, s, t, u, rfl⟩ := same
    filter_upwards [(translateRescaleCLM γ.1 s t).continuous.tendsto x ((eq _ d l).trans (cut.one _ (b.mono le)))] with z (k : f.1 _ = 1)
    simp [cx, (apply_same good.1 ⟨γ, m, s, t, u, rfl⟩).symm.trans k]
  have pos : 0 < ‖y.2.2‖ := (Real.exp_pos _).trans_le b.α
  have o : y ∈ A.Ω := h.mem (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) b.p)) (norm_pos_iff.1 pos) b.det (l.trans_lt lt)
  obtain ⟨i, frame⟩ := frame R y o b
  obtain ⟨v, s, near⟩ := exists_global (A.isOpen.mem_nhds o) sm
  obtain ⟨l₀, l₁, l₂⟩ := Two.der_le (h := f) ((cut.two R le y b).congr ((eq y d l).comp_tendsto
    (Continuous.tendsto' (by unfold rescale; fun_prop) _ y (by simp [rescale, smul_smul, -Complex.coe_smul, pos.ne'])))) b
  have one : 1 ≤ R := by linarith
  have up (t) (l : t ≤ 4) : R ^ j * R ^ t ≤ 2 * R ^ j * R ^ 4 := by grw [l, ← one_le_two (α := ℝ), one_mul]
  have := ((small.congr near.symm).smul s frame (l₀.trans (by simpa using up 0)) (fun s a => (l₁ s a).trans (up 2 (by simp))) l₂).congr
    (u := fun x => cx f x • w x) (near.mono fun _ => congrArg _)
  refine ((small.same same leaf fixed ⟨v, s, near⟩).jetLE.sub (this.same same piece.leaf piece.fixed ⟨_, piece.1, .rfl⟩).jetLE).congr rfl ?_
  have := small.1.nonneg
  grw [← one_add_mul, pow R two, (div_le_iff₀ e).1 (big.trans le)]
  exact le_of_eq (by field_simp; ring)

theorem WeakAtlasBound.limit (h : A.WeakAtlasBound y₀) {Z δ y₁} {w : Point n → ExteriorFockSpace (Idx n)} (p : 0 < δ) (q : 0 ≤ y₁) (lt : y₁ < y₀)
    (inside : ∀ x ∈ A.points Z, δ ≤ ‖detAt x‖ ∧ ‖yAt x‖ ≤ y₁) (sm : ∀ x ∈ A.Ω, ContDiffAt ℝ ∞ w x) (leaf : IsLeafForm w)
    (deg : ∀ x, HasDegree (2 * m) (w x)) (fixed : ∀ γ ∈ A.Γ, FixedBy γ.1 w)
    (rapid : ∀ a : ℕ, ∃ C, ∀ x ∈ A.points Z, ∃ y R, Same A.Γ x y ∧ Bounds R y ∧ A.Small y m w (C / R ^ a)) : A.Limit Z m (jet w) :=
  h.limit'.elim fun a k => k p q lt inside sm leaf deg fixed (rapid a)

end Atlas

end FormsAsCovers.Infinity.Norm
