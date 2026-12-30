import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Set Filter Topology
open scoped ContDiff

abbrev Axial := (ℝ × ℝ) × ℝ

def sqDist (c : ℝ × ℝ) (v : Axial) : ℝ := (v.1.1 - c.1) ^ 2 + (v.1.2 - c.2) ^ 2 + v.2

structure Radial (R : ℝ) (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  zero : ∀ t ≥ R, F t = 0

def axialLaplacian (F G : ℝ → ℝ) (t s : ℝ) : ℝ := (t * deriv (deriv F) t + 2 * deriv F t) * G s +
  2 * s * deriv F t * deriv G s + F t * (s * deriv (deriv G) s + deriv G s)

variable {R : ℝ} {F : ℝ → ℝ}

theorem smooth_deriv (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 h).2

theorem deriv_scale (F : ℝ → ℝ) (l : ℝ) : deriv (fun t => F (l * t)) = fun t => l * deriv F (l * t) :=
  funext fun t => deriv_comp_mul_left l F t

theorem Radial.primitive (h : Radial R F) : ∃ G, Radial R G ∧ deriv G = F := by
  have D (t) := (h.smooth.continuous.integral_hasStrictDerivAt R t).hasDerivAt
  have e := funext fun t => (D t).deriv
  refine ⟨_, ⟨contDiff_infty_iff_deriv.2 ⟨fun t => (D t).differentiableAt, e.symm ▸ h.smooth⟩, fun t l => ?_⟩, e⟩
  rw [intervalIntegral.integral_congr (g := 0) fun x m => h.zero x (uIcc_of_le l ▸ m).1]; simp

structure AxisHarmonic (L : (Axial → ℝ) →ₗ[ℝ] ℝ) (K : Set Axial) (O : Set (ℝ × ℝ)) (R : ℝ) : Prop where
  compact : IsCompact K
  isOpen : IsOpen O
  nonneg : ∀ v ∈ K, 0 ≤ v.2
  bounded : ∃ C, ∀ φ, (∀ v ∈ K, |φ v| ≤ 1) → |L φ| ≤ C
  small : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ φ, (∀ v ∈ K, |φ v| ≤ 1 ∧ (δ ≤ v.2 → φ v = 0)) → |L φ| ≤ ε * δ
  harmonic : ∀ c ∈ O, ∀ F G, Radial R F → ContDiff ℝ ∞ G → (∃ δ > 0, ∀ s ≤ δ, G s = 0) →
    L (fun v => axialLaplacian F G (sqDist c v) v.2) = 0

namespace AxisHarmonic

variable {L : (Axial → ℝ) →ₗ[ℝ] ℝ} {K : Set Axial} {O : Set (ℝ × ℝ)} (h : AxisHarmonic L K O R) {c : ℝ × ℝ}
include h

theorem hasDerivAt {Φ : ℝ → Axial → ℝ} (s : ContDiff ℝ ∞ fun x : ℝ × Axial => Φ x.1 x.2) {φ : Axial → ℝ} {τ : ℝ}
    (d : ∀ v, HasDerivAt (Φ · v) (φ v) τ) : HasDerivAt (fun τ => L (Φ τ)) (L φ) τ := by
  obtain ⟨C, H⟩ := h.bounded
  obtain ⟨Ψ, cΨ, D⟩ : ∃ Ψ : ℝ × Axial → ℝ, Continuous Ψ ∧ ∀ t v, HasDerivAt (Φ · v) (Ψ (t, v)) t :=
    ⟨_, (s.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1, 0))), fun t v =>
      (s.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t v))⟩
  refine hasDerivAt_iff_isLittleO.2 (.of_bound fun ε pε => ?_)
  obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt pε C
  obtain ⟨r, pr, near⟩ := Metric.eventually_nhds_iff_ball.1 <| h.compact.eventually_forall_of_forall_eventually (x₀ := τ)
    (P := fun t v => |Ψ (t, v) - Ψ (τ, v)| ≤ η) fun v _ =>
      (Continuous.tendsto (f := fun x : ℝ × Axial => |Ψ x - Ψ (τ, x.2)|) (by fun_prop) _).eventually_le_const (by simpa)
  filter_upwards [Metric.ball_mem_nhds τ pr] with t m
  obtain rfl | ne := eq_or_ne t τ
  · simp
  have p := mul_pos pη (norm_sub_pos_iff.2 ne)
  have := H ((η * ‖t - τ‖)⁻¹ • (Φ t - Φ τ - (t - τ) • φ)) fun v hv => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_one₀ p]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((convex_ball τ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => ((D t v).sub (hasDerivAt_mul_const (Ψ (τ, v)))).hasDerivWithinAt) (fun t m => near t m v hv) (Metric.mem_ball_self pr) m)
    simp [(D τ v).unique (d v)]; ring
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀ p, map_sub, map_sub, map_smul] at this
  exact this.trans (by nlinarith [norm_nonneg (t - τ)])

theorem removable (m : c ∈ O) (r : Radial R F) :
    L (fun v => sqDist c v * deriv (deriv F) (sqDist c v) + 2 * deriv F (sqDist c v)) = 0 := by
  obtain ⟨g, sg, g0, g1⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ r ≤ 4⁻¹, g r = 0) ∧ EqOn g (fun _ => 1) (Ioi 2⁻¹) :=
    ⟨fun r => Real.smoothTransition (4 * r - 1), Real.smoothTransition.contDiff.comp (by fun_prop),
      fun r l => Real.smoothTransition.zero_of_nonpos (by linarith), fun r l => Real.smoothTransition.one_of_one_le (by linarith [l.out])⟩
  have g2 := g1.deriv isOpen_Ioi
  have g3 := g2.deriv isOpen_Ioi
  generalize hψ : (fun v => sqDist c v * deriv (deriv F) (sqDist c v) + 2 * deriv F (sqDist c v)) = ψ
  let Φ (x : Axial × ℝ × ℝ) := x.2.2 * (ψ x.1 * (1 - g x.2.1) - 2 * x.2.1 * deriv F (sqDist c x.1) * deriv g x.2.1) -
    F (sqDist c x.1) * (x.2.1 * deriv (deriv g) x.2.1 + deriv g x.2.1)
  obtain ⟨B, pB, bd⟩ := ((h.compact.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).image (f := Φ) (by
    have := sg.continuous; have := (smooth_deriv sg).continuous; have := (smooth_deriv (smooth_deriv sg)).continuous
    have := r.1.continuous; have := (smooth_deriv r.1).continuous; have := (smooth_deriv (smooth_deriv r.1)).continuous
    simp only [Φ, ← hψ, sqDist]; fun_prop)).isBounded.exists_pos_norm_le
  refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pε => ?_)
  obtain ⟨δ, H, pδ, o⟩ := ((h.small (ε / B) (by positivity)).and (Ioo_mem_nhdsGT one_pos)).exists
  have z := h.harmonic c m F (fun s => g (δ⁻¹ * s)) r (by fun_prop) ⟨δ * 4⁻¹, by positivity, fun s l => g0 _ ((inv_mul_le_iff₀ pδ).2 l)⟩
  have := H ((δ / B) • (ψ - fun v => axialLaplacian F (fun s => g (δ⁻¹ * s)) (sqDist c v) v.2)) fun v hv => by
    have e : ((δ / B) • (ψ - fun v => axialLaplacian F (fun s => g (δ⁻¹ * s)) (sqDist c v) v.2)) v = Φ (v, δ⁻¹ * v.2, δ) / B := by
      simp only [Φ, ← hψ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, axialLaplacian, deriv_scale, deriv_const_mul_field']
      field_simp; ring
    have far (l : δ ≤ v.2) : Φ (v, δ⁻¹ * v.2, δ) / B = 0 := by
      have : δ⁻¹ * v.2 ∈ Ioi 2⁻¹ := lt_of_lt_of_le (by norm_num) ((one_le_inv_mul₀ pδ).2 l)
      simp [Φ, g1 this, g2 this, g3 this]
    refine e ▸ ⟨?_, far⟩
    obtain l | l := le_total δ v.2
    · simp [far l]
    have := h.nonneg v hv
    rw [abs_div, abs_of_pos pB, div_le_one pB]
    exact bd _ ⟨_, ⟨hv, ⟨by positivity, (inv_mul_le_one₀ pδ).2 l⟩, pδ.le, o.le⟩, rfl⟩
  rw [map_smul, map_sub, z, sub_zero, smul_eq_mul, abs_mul, abs_of_pos (by positivity)] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (by positivity : 0 < δ / B)

theorem mean (m : c ∈ O) (pR : 0 ≤ R) (r : Radial R F) {l : ℝ} (o : 1 ≤ l) :
    L (fun v => l ^ 2 * F (l * sqDist c v)) = L fun v => F (sqDist c v) := by
  have s := r.smooth
  have D (l : ℝ) (o : 1 ≤ l) : HasDerivAt (fun l => L fun v => l ^ 2 * F (l * sqDist c v)) 0 l := by
    obtain ⟨G, rG, e⟩ := r.primitive
    rw [← h.removable m (F := fun t => G (l * t)) ⟨rG.1.comp (by fun_prop), fun t l => rG.2 _ (by nlinarith)⟩]
    refine h.hasDerivAt (by unfold sqDist; fun_prop) fun v => ((hasDerivAt_pow 2 l).mul
      ((s.differentiable (by simp) _).hasDerivAt.comp l (hasDerivAt_mul_const _))).congr_deriv ?_
    simp [deriv_scale, e]; ring
  simpa using constant_of_has_deriv_right_zero (a := 1) (b := l) (fun t m => (D t m.1).continuousAt.continuousWithinAt)
    (fun t m => (D t m.1).hasDerivWithinAt) l ⟨o, le_rfl⟩

theorem radial (m : c ∈ O) (pR : 0 < R) (r : Radial R F) : L (fun v => F (sqDist c v)) = 0 := by
  suffices ∀ F, Radial R F → L (fun v => F (sqDist c v)) ≤ 0 from (this F r).antisymm
    (neg_nonpos.1 ((map_neg L _).ge.trans (this (-F) ⟨r.1.neg, by simpa using r.2⟩)))
  intro F r
  by_contra! pos
  obtain ⟨ε, pε, e⟩ : ∃ ε > 0, L (fun v => F (sqDist c v)) = 2 * ε := ⟨_, half_pos pos, by ring⟩
  have cF := r.1.continuous
  have big : ∀ᶠ c' in 𝓝 c, ε ≤ L fun v => F (sqDist c' v) := by
    obtain ⟨C, H⟩ := h.bounded
    obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt pε C
    filter_upwards [h.compact.eventually_forall_of_forall_eventually (x₀ := c)
      (P := fun c' v => |η⁻¹ * (F (sqDist c v) - F (sqDist c' v))| ≤ 1) fun v _ =>
      (Continuous.tendsto (f := fun x : (ℝ × ℝ) × Axial => |η⁻¹ * (F (sqDist c x.2) - F (sqDist x.1 x.2))|)
        (by unfold sqDist; fun_prop) _).eventually_le_const (by simp)] with c' near
    have := le_of_abs_le (H (η⁻¹ • ((fun v => F (sqDist c v)) - fun v => F (sqDist c' v))) near)
    rw [map_smul, map_sub, smul_eq_mul, inv_mul_le_iff₀ pη] at this
    linarith
  obtain ⟨ρ, pρ, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (big.and (h.isOpen.mem_nhds m))
  obtain ⟨B, pB, bd⟩ := ((isCompact_Icc (a := 0) (b := R)).image cF).isBounded.exists_pos_norm_le
  have T : Tendsto (fun N : ℕ => (ρ / 2 / N) ^ 2) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_const_div_atTop_nhds_zero_nat (ρ / 2)).pow 2, (eventually_gt_atTop 0).mono fun N _ => mem_Ioi.2 (by positivity)⟩
  obtain ⟨N, pN, H, pδ, lδ⟩ := ((eventually_gt_atTop 0).and (T.eventually
    ((h.small (ε * ρ ^ 2 / (8 * R ^ 2 * B)) (by positivity)).and (Ioo_mem_nhdsGT pR)))).exists
  obtain ⟨a, pa, rfl⟩ : ∃ a > 0, ρ = 2 * a * N := ⟨ρ / 2 / N, by positivity, by field_simp⟩
  rw [show 2 * a * N / 2 / N = a by field_simp] at H pδ lδ
  let pt (i : Fin N × Fin N) : ℝ × ℝ := (c.1 + 2 * a * i.1, c.2 + 2 * a * i.2)
  have mem (i) : pt i ∈ Metric.closedBall c (2 * a * N) := by
    simp [pt, Prod.dist_eq, abs_of_pos pa, pa, i.1.2.le, i.2.2.le]
  let φ (i) (v : Axial) := F (R / a ^ 2 * sqDist (pt i) v)
  have supp {i v} (ne : φ i v ≠ 0) : sqDist (pt i) v < a ^ 2 := not_le.1 fun l =>
    ne (r.zero _ (by grw [ge_iff_le, ← l, div_mul_cancel₀ _ pδ.ne']))
  have upper := H (B⁻¹ • ∑ i, φ i) fun v hv => by
    have s := h.nonneg v hv
    rw [Pi.smul_apply, Finset.sum_apply]
    by_cases! z : ∀ i, φ i v = 0
    · simp [z]
    obtain ⟨i, ne⟩ := z
    have same {x : ℝ} {i j : Fin N} (h : (x - 2 * a * i) ^ 2 < a ^ 2) (k : (x - 2 * a * j) ^ 2 < a ^ 2) : j = i := by
      have h := abs_lt_of_sq_lt_sq' h pa.le
      have k := abs_lt_of_sq_lt_sq' k pa.le
      have h₁ : (i : ℝ) < j + 1 := by nlinarith
      have h₂ : (j : ℝ) < i + 1 := by nlinarith
      norm_cast at h₁ h₂; omega
    have parts {i} (ne : φ i v ≠ 0) : (v.1.1 - c.1 - 2 * a * i.1) ^ 2 < a ^ 2 ∧ (v.1.2 - c.2 - 2 * a * i.2) ^ 2 < a ^ 2 ∧ v.2 < a ^ 2 := by
      have := supp ne
      simp only [sqDist, pt, ← sub_sub] at this
      refine ⟨?_, ?_, ?_⟩ <;> linarith [sq_nonneg (v.1.1 - c.1 - 2 * a * i.1), sq_nonneg (v.1.2 - c.2 - 2 * a * i.2)]
    refine ⟨?_, fun l => ((parts ne).2.2.not_ge l).elim⟩
    rw [Fintype.sum_eq_single i fun j d => by_contra fun k => d (Prod.ext (same (parts ne).1 (parts k).1) (same (parts ne).2.1 (parts k).2.1)),
      smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 pB), inv_mul_le_one₀ pB]
    exact bd _ ⟨_, ⟨by unfold sqDist; positivity, le_of_not_ge (mt (r.zero _) ne)⟩, rfl⟩
  have lower (i) : ε / (R / a ^ 2) ^ 2 ≤ L (φ i) := (div_le_iff₀' (by positivity)).2 <| (near (mem i)).1.trans_eq <|
    (h.mean (near (mem i)).2 pR.le r ((one_le_div pδ).2 lδ.le)).symm.trans (L.map_smul _ (φ i))
  have := Finset.card_nsmul_le_sum .univ _ _ fun i _ => lower i
  grw [← le_abs_self, map_smul, map_sum, smul_eq_mul, ← this] at upper
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at upper
  field_simp at upper
  norm_num at upper

theorem eq_zero (pR : 0 < R) {Q : Axial → ℝ} (hQ : Q ∈ Algebra.adjoin ℝ {(·.1.1), (·.1.2), (·.2)}) (m : c ∈ O) (r : Radial R F) :
    L (fun v => Q v * F (sqDist c v)) = 0 := by
  let Z (e : Axial → ℝ) := ContDiff ℝ ∞ e ∧ ∀ c ∈ O, ∀ F, Radial R F → L (fun v => e v * F (sqDist c v)) = 0
  have lin {f g k : Axial → ℝ} (a b : ℝ) (hf : L f = 0) (hg : L g = 0) (e : ∀ v, k v = a * f v + b * g v) : L k = 0 := by
    rw [show k = a • f + b • g from funext e]; simp [hf, hg]
  have step (a b : ℝ) {e} (z : Z e) : Z fun v => (a * v.1.1 + b * v.1.2) * e v := by
    have s := z.1
    refine ⟨by fun_prop, fun c m F r => ?_⟩
    obtain ⟨G, rG, rfl⟩ := r.primitive
    have sG := rG.1
    have D := h.hasDerivAt (τ := 0) (Φ := fun τ v => e v * G (sqDist (c.1 + τ * a, c.2 + τ * b) v)) (by unfold sqDist; fun_prop)
      fun v => ((sG.differentiable (by simp) _).hasDerivAt.comp 0 ((((((hasDerivAt_mul_const a).const_add c.1).const_sub v.1.1).pow 2).add
        ((((hasDerivAt_mul_const b).const_add c.2).const_sub v.1.2).pow 2)).add_const v.2)).const_mul (e v)
    refine lin (-2⁻¹) (a * c.1 + b * c.2) (D.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)) (z.2 c m _ r)
      fun v => by simp [sqDist]; ring
    filter_upwards [(h.isOpen.preimage (f := fun τ : ℝ => (c.1 + τ * a, c.2 + τ * b)) (by fun_prop)).mem_nhds (x := 0) (by simpa)]
      with τ m using z.2 _ m G rG
  have first {e} (z : Z e) : Z fun v => v.1.1 * e v := by simpa using step 1 0 z
  have second {e} (z : Z e) : Z fun v => v.1.2 * e v := by simpa using step 0 1 z
  have comb (a b : ℝ) {f g k : Axial → ℝ} (hf : Z f) (hg : Z g) (e : ∀ v, k v = a * f v + b * g v) : Z k :=
    ⟨funext e ▸ (contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), fun c m F r =>
      lin a b (hf.2 c m F r) (hg.2 c m F r) fun v => by rw [e]; ring⟩
  suffices ∀ e, Z e → Z fun v => Q v * e v by
    simpa using (this (fun _ => 1) ⟨contDiff_const, fun c m F r => by simpa using h.radial m pR r⟩).2 c m F r
  induction hQ using Algebra.adjoin_induction with
  | algebraMap a => exact fun e z => comb a 0 z z (by simp)
  | add _ _ _ _ a b => exact fun e z => comb 1 1 (a e z) (b e z) (by simp [add_mul])
  | mul _ _ _ _ a b => exact fun e z => by simpa only [Pi.mul_apply, mul_assoc] using a _ (b e z)
  | mem Q hQ =>
    obtain rfl | rfl | rfl := hQ
    exacts [fun _ => first, fun _ => second, fun e z => ⟨contDiff_snd.mul z.1, fun c m F r => by
      have z₁ := comb 1 (-2 * c.1) (first (first z)) (first z) fun _ => rfl
      have z₂ := comb 1 (-2 * c.2) (second (second z)) (second z) fun _ => rfl
      exact lin 1 (-1) (z.2 c m (fun t => t * F t) ⟨contDiff_id.mul r.1, fun t l => by simp [r.2 t l]⟩)
        ((comb 1 (c.1 ^ 2 + c.2 ^ 2) (comb 1 1 z₁ z₂ fun _ => rfl) z fun _ => rfl).2 c m F r) fun v => by simp only [sqDist]; ring⟩]

end AxisHarmonic

end FormsAsCovers.Infinity.Patch
