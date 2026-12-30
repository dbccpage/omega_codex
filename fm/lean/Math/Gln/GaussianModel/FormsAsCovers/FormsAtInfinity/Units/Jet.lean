import Mathlib

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology
open scoped Pointwise

variable {Y Y' W W' Ω E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}

theorem near_integral [FiniteDimensional ℝ W] (A : Y → W →L[ℝ] ℝ) {r : Y → ℝ} (hr : ∀ y, 0 ≤ r y) {f : Ω → Y → ℝ}
    {C : Ω → ℝ} (hC : Integrable C μ) (hf : ∀ y, Integrable (f · y) μ) {I : ℝ} (hI : 0 < I) (le : ∫ w, C w ∂μ ≤ I)
    (h : ∀ w, ∃ θ, ‖θ‖ ≤ C w ∧ ∀ y, |f w y - A y θ| ≤ C w * r y) :
    ∃ θ, ‖θ‖ ≤ I ∧ ∀ y, |(∫ w, f w y ∂μ) - A y θ| ≤ I * r y := by
  suffices (Metric.closedBall (0 : W) I ∩ ⋂ y, {θ | |(∫ w, f w y ∂μ) - A y θ| ≤ I * r y}).Nonempty by
    simpa [Set.Nonempty] using this
  refine (isCompact_closedBall _ _).inter_iInter_nonempty _ (fun y => isClosed_le (by fun_prop) (by fun_prop)) fun F => ?_
  let L : W →L[ℝ] F → ℝ := .pi fun y => A y
  let K := L '' Metric.closedBall 0 I + Set.Icc (fun y : F => -(I * r y)) fun y => I * r y
  have mem (v : F → ℝ) : v ∈ K ↔ ∃ θ, ‖θ‖ ≤ I ∧ ∀ y : F, |v y - A y θ| ≤ I * r y := by
    constructor
    · rintro ⟨_, ⟨θ, a, rfl⟩, u, b, rfl⟩
      exact ⟨θ, by simpa using a, fun y => by simpa [L] using abs_le.2 ⟨b.1 y, b.2 y⟩⟩
    · rintro ⟨θ, a, b⟩
      exact ⟨_, ⟨θ, by simpa using a, rfl⟩, v - L θ, ⟨fun y => (abs_le.1 (b y)).1, fun y => (abs_le.1 (b y)).2⟩, by simp⟩
  have int : Integrable (fun w (y : F) => f w y) μ := .of_eval fun y => hf y
  suffices (∫ w, (fun y : F => f w y) ∂μ) ∈ K by
    obtain ⟨θ, a, b⟩ := (mem _).1 this
    refine ⟨θ, by simpa using a, mem_iInter₂.2 fun y hy => ?_⟩
    have := b ⟨y, hy⟩
    rwa [eval_integral fun y : F => hf y] at this
  by_contra no
  obtain ⟨u, s, a, b⟩ := geometric_hahn_banach_closed_point (s := K)
    (((convex_closedBall _ _).linear_image L.toLinearMap).add (convex_Icc _ _))
    (((isCompact_closedBall _ _).image L.continuous).add isCompact_Icc).isClosed no
  have s0 : 0 < s := by simpa using a 0 ((mem _).2 ⟨0, by simpa using hI.le, fun y => by simpa using mul_nonneg hI.le (hr y)⟩)
  have key (w) : I * u (fun y : F => f w y) ≤ s * C w := by
    obtain ⟨θ, p, q⟩ := h w
    obtain z | z := ((norm_nonneg _).trans p).eq_or_lt
    · obtain rfl : θ = 0 := by simpa [← z] using p
      have : (fun y : F => f w y) = 0 := funext fun y => by simpa [← z] using q y
      simp [this, ← z]
    have k : 0 < I / C w := by positivity
    have := a ((I / C w) • fun y : F => f w y) ((mem _).2 ⟨(I / C w) • θ, by
      rw [norm_smul, Real.norm_of_nonneg k.le]; exact (mul_le_mul_of_nonneg_left p k.le).trans_eq (by field_simp), fun y => by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos k]
      exact (mul_le_mul_of_nonneg_left (q y) k.le).trans_eq (by field_simp)⟩)
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_lt_iff₀ z] at this
    exact this.le
  have := integral_mono ((u.integrable_comp int).const_mul I) (hC.const_mul s) key
  rw [integral_const_mul, integral_const_mul, u.integral_comp_comm int] at this
  nlinarith

def Jet (δ : Y → W) (f : Y → ℝ) (C : ℝ) : Prop :=
  ∃ (c : ℝ) (ℓ : W →L[ℝ] ℝ), |c| ≤ C ∧ ‖ℓ‖ ≤ C ∧ ∀ y, |f y| ≤ C ∧ |f y - c - ℓ (δ y)| ≤ C * ‖δ y‖ ^ 2

theorem abs_apply_le {ℓ : W →L[ℝ] ℝ} {C : ℝ} (h : ‖ℓ‖ ≤ C) (v) : |ℓ v| ≤ C * ‖v‖ := ℓ.le_of_opNorm_le h v

namespace Jet

variable {δ : Y → W} {f g : Y → ℝ} {C D : ℝ}

theorem nonneg : Jet δ f C → 0 ≤ C | ⟨_, _, a, _⟩ => (abs_nonneg _).trans a

theorem abs_le : Jet δ f C → ∀ y, |f y| ≤ C | ⟨_, _, _, _, a⟩, y => (a y).1

theorem mono : Jet δ f C → C ≤ D → Jet δ f D
  | ⟨c, ℓ, a, b, e⟩, l => ⟨c, ℓ, a.trans l, b.trans l, fun y => ⟨(e y).1.trans l, (e y).2.trans (by gcongr)⟩⟩

theorem congr (h : Jet δ f C) (e : ∀ y, f y = g y) : Jet δ g C := funext e ▸ h

theorem const (δ : Y → W) (c : ℝ) : Jet δ (fun _ => c) |c| := ⟨c, 0, le_rfl, by simp, fun y => ⟨le_rfl, by simp; positivity⟩⟩

theorem add : Jet δ f C → Jet δ g D → Jet δ (fun y => f y + g y) (C + D)
  | ⟨c, ℓ, a, b, e⟩, ⟨c', ℓ', a', b', e'⟩ => ⟨c + c', ℓ + ℓ', (abs_add_le _ _).trans (add_le_add a a'), norm_add_le_of_le b b', fun y =>
    ⟨(abs_add_le _ _).trans (add_le_add (e y).1 (e' y).1), by
      have := (abs_add_le _ _).trans (add_le_add (e y).2 (e' y).2)
      rw [add_mul]; refine le_of_eq_of_le ?_ this; congr 1; simp; ring⟩⟩

theorem const_mul (k : ℝ) : Jet δ f C → Jet δ (fun y => k * f y) (|k| * C)
  | ⟨c, ℓ, a, b, e⟩ => ⟨k * c, k • ℓ, by rw [abs_mul]; gcongr, by rw [norm_smul, Real.norm_eq_abs]; gcongr, fun y =>
    ⟨by rw [abs_mul]; gcongr; exact (e y).1, by
      change |k * f y - k * c - k * ℓ (δ y)| ≤ _
      rw [← mul_sub, ← mul_sub, abs_mul, mul_assoc]; gcongr; exact (e y).2⟩⟩

theorem neg (h : Jet δ f C) : Jet δ (fun y => -f y) C := by simpa using h.const_mul (-1)

theorem sub (h : Jet δ f C) (k : Jet δ g D) : Jet δ (fun y => f y - g y) (C + D) := h.add k.neg

theorem restrict (i : Y' → Y) : Jet δ f C → Jet (fun y => δ (i y)) (fun y => f (i y)) C
  | ⟨c, ℓ, a, b, e⟩ => ⟨c, ℓ, a, b, fun _ => e _⟩

theorem lip {x c l d : ℝ} (hd : 0 ≤ d) (a : |c| ≤ C) (b : |l| ≤ C * d) (e : |x| ≤ C ∧ |x - c - l| ≤ C * d ^ 2) : |x - c| ≤ 2 * C * d := by
  have z := (abs_nonneg _).trans a
  obtain h | h := le_total d 1
  · have := abs_add_le (x - c - l) l
    rw [sub_add_cancel] at this
    nlinarith [mul_nonneg (mul_nonneg z hd) (sub_nonneg.2 h), e.2]
  · nlinarith [abs_sub x c, e.1]

theorem mul (h : Jet δ f C) (k : Jet δ g D) : Jet δ (fun y => f y * g y) (6 * (C * D)) := by
  have z := h.nonneg; have z' := k.nonneg; have zz := mul_nonneg z z'
  obtain ⟨c, ℓ, a, b, e⟩ := h; obtain ⟨c', ℓ', a', b', e'⟩ := k
  have m {u v A B : ℝ} (p : |u| ≤ A) (q : |v| ≤ B) : |u * v| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul p q (abs_nonneg _) ((abs_nonneg _).trans p)
  refine ⟨c * c', c • ℓ' + c' • ℓ, by linarith [m a a'], ?_, fun y => ⟨by linarith [m (e y).1 (e' y).1], ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul a b' (norm_nonneg _) z, mul_le_mul a' b (norm_nonneg _) z']
  · have := (abs_add_three _ _ _).trans (add_le_add_three
      (m (lip (norm_nonneg _) a (abs_apply_le b _) (e y)) (lip (norm_nonneg _) a' (abs_apply_le b' _) (e' y))) (m a (e' y).2) (m a' (e y).2))
    refine (le_of_eq_of_le ?_ this).trans_eq (by ring); congr 1; simp; ring

theorem comp {δ' : Y → W'} (h : Jet δ' f C) (L : W →ₗ[ℝ] W') {K : ℝ} (k : 1 ≤ K) (hL : ∀ v, ‖L v‖ ≤ K * ‖v‖)
    (eq : ∀ y, δ' y = L (δ y)) : Jet δ f (C * K ^ 2) := by
  have z := h.nonneg
  obtain ⟨c, ℓ, a, b, e⟩ := h
  have l : C ≤ C * K ^ 2 := le_mul_of_one_le_right z (one_le_pow₀ k)
  refine ⟨c, ℓ.comp (L.mkContinuous K hL), a.trans l, ?_, fun y => ⟨(e y).1.trans l, ?_⟩⟩
  · refine (ℓ.opNorm_comp_le _).trans (mul_le_mul b ((L.mkContinuous_norm_le (by linarith) hL).trans (by nlinarith)) (norm_nonneg _) z)
  · have := (e y).2
    rw [eq] at this
    refine this.trans ?_
    rw [mul_assoc, ← mul_pow]; gcongr; exact hL _

theorem integral [FiniteDimensional ℝ W] {f : Ω → Y → ℝ} {C : Ω → ℝ} (h : ∀ w, Jet δ (f w) (C w)) (hC : Integrable C μ)
    (hf : ∀ y, AEStronglyMeasurable (f · y) μ) (hD : 0 < D) (le : ∫ w, C w ∂μ ≤ D) : Jet δ (fun y => ∫ w, f w y ∂μ) D := by
  obtain ⟨θ, a, b⟩ := near_integral (W := ℝ × (W →L[ℝ] ℝ)) (f := f) (r := fun y => ‖δ y‖ ^ 2)
    (fun y => ContinuousLinearMap.fst ℝ _ _ + (ContinuousLinearMap.apply ℝ ℝ (δ y)).comp (ContinuousLinearMap.snd ℝ _ _))
    (fun _ => sq_nonneg _) hC (fun y => hC.mono' (hf y) (.of_forall fun w => (h w).abs_le y)) hD le fun w => by
    obtain ⟨c, ℓ, a, b, e⟩ := h w
    exact ⟨(c, ℓ), max_le a b, fun y => by simpa [sub_sub] using (e y).2⟩
  exact ⟨θ.1, θ.2, (norm_fst_le θ).trans a, (norm_snd_le θ).trans a, fun y =>
    ⟨(norm_integral_le_of_norm_le (f := (f · y)) hC (.of_forall fun w => (h w).abs_le y)).trans le, by simpa [sub_sub] using b y⟩⟩

theorem tsum [FiniteDimensional ℝ W] {ι : Type*} [Countable ι] {f : ι → Y → ℝ} {C : ι → ℝ} (h : ∀ w, Jet δ (f w) (C w)) (hC : Summable C)
    (hD : 0 < D) (le : ∑' w, C w ≤ D) : Jet δ (fun y => ∑' w, f w y) D := by
  let _ : MeasurableSpace ι := ⊤
  have i {u : ι → ℝ} (s : Summable u) : Integrable u .count := integrable_count_iff.2 s.norm
  have e {u : ι → ℝ} (s : Summable u) : ∫ w, u w ∂.count = ∑' w, u w := by rw [integral_countable (i s)]; simp
  exact (integral (μ := .count) h (i hC) (fun _ => .of_discrete) hD (by rwa [e hC])).congr fun y =>
    e (hC.of_norm_bounded fun w => (h w).abs_le y)

end Jet

theorem taylor_two {f : W → E} {S : Set W} (c : Convex ℝ S) (s : ∀ x ∈ S, ContDiffAt ℝ 2 f x) {C : ℝ}
    (b : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have z : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (b x hx)
  rw [sq, ← mul_assoc]
  refine (c.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun u hu => (s u hu.1).differentiableAt (by simp)) (fun u hu => ?_) ⟨hx, by simp⟩ ⟨hy, by simp [dist_eq_norm]⟩
  refine (c.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
    (fun u hu => ((s u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) b hx hu.1).trans ?_
  gcongr; simpa [dist_eq_norm] using hu.2

theorem jet_of_le {f : W → ℝ} {S : Set W} (c : Convex ℝ S) (s : ∀ x ∈ S, ContDiffAt ℝ 2 f x) {C : ℝ}
    (b : ∀ x ∈ S, |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) {x} (hx : x ∈ S) {u : Y → W} (hu : ∀ y, u y ∈ S) :
    Jet (fun y => u y - x) (fun y => f (u y)) C :=
  ⟨f x, fderiv ℝ f x, (b x hx).1, (b x hx).2.1, fun y => ⟨(b _ (hu y)).1, taylor_two c s (fun x h => (b x h).2.2) hx (hu y)⟩⟩

theorem exists_jet {f : W → ℝ} {S : Set W} (c : Convex ℝ S) (k : IsCompact S) (s : ∀ x ∈ S, ContDiffAt ℝ 2 f x) :
    ∃ C > 0, ∀ x ∈ S, ∀ {Y : Type} {u : Y → W}, (∀ y, u y ∈ S) → Jet (fun y => u y - x) (fun y => f (u y)) C := by
  obtain ⟨A, a⟩ := k.exists_bound_of_continuousOn fun x h => (s x h).continuousAt.continuousWithinAt
  obtain ⟨B, b⟩ := k.exists_bound_of_continuousOn fun x h => ((s x h).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨D, d⟩ := k.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) fun x h =>
    (((s x h).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  exact ⟨max (max A B) (max D 1), by simp, fun x hx _ _ hu => jet_of_le c s (fun x h =>
    ⟨(a x h).trans (by simp), (b x h).trans (by simp), (d x h).trans (by simp)⟩) hx hu⟩

def Cubic (f : W → ℝ) (C : ℝ) : Prop := ∀ x, ∃ (ℓ : W →ₗ[ℝ] ℝ) (Q : W → ℝ), (∀ (c : ℝ) h, Q (c • h) = c ^ 2 * Q h) ∧
  ∀ h, |f (x + h) - f x - ℓ h - Q h| ≤ C * ‖h‖ ^ 3

namespace Cubic

variable {f g : W → ℝ} {C D : ℝ}

theorem mono (h : Cubic f C) (l : C ≤ D) : Cubic f D := fun x =>
  have ⟨ℓ, Q, a, b⟩ := h x
  ⟨ℓ, Q, a, fun v => (b v).trans (by gcongr)⟩

theorem sub (h : Cubic f C) (k : Cubic g D) : Cubic (fun x => f x - g x) (C + D) := fun x => by
  obtain ⟨ℓ, Q, a, b⟩ := h x; obtain ⟨ℓ', Q', a', b'⟩ := k x
  refine ⟨ℓ - ℓ', Q - Q', fun c v => by simp [a, a', mul_sub], fun v => ?_⟩
  rw [add_mul]; refine le_of_eq_of_le ?_ ((abs_sub _ _).trans (add_le_add (b v) (b' v))); congr 1; simp; ring

theorem comp (h : Cubic f C) (z : 0 ≤ C) (L : W' →ₗ[ℝ] W) {K : ℝ} (hL : ∀ v, ‖L v‖ ≤ K * ‖v‖) : Cubic (fun x => f (L x)) (C * K ^ 3) := fun x => by
  obtain ⟨ℓ, Q, a, b⟩ := h (L x)
  refine ⟨ℓ ∘ₗ L, Q ∘ L, fun c v => by simp [a], fun v => ?_⟩
  simp only [map_add]
  refine (b (L v)).trans ?_
  rw [mul_assoc, ← mul_pow]; gcongr; exact hL v

theorem jet (h : Cubic f C) (z : 0 ≤ C) (x : W) {η : ℝ} (p : 0 < η) (l : η ≤ 1) (small : ∀ v, ‖v‖ ≤ η → |f (x + v)| ≤ C * η ^ 3)
    {δ : Y → W} {F : Y → ℝ} (near : ∀ y, ‖δ y‖ ≤ η → F y = f (x + δ y))
    (far : ∀ y, η < ‖δ y‖ → |F y| ≤ C * η ∧ |F y| ≤ C * η * ‖δ y‖ ^ 2) : Jet δ F (4 * (C * η)) := by
  obtain ⟨ℓ, Q, a, b⟩ := h x
  have s0 : |f x| ≤ C * η ^ 3 := by simpa using small 0 (by simpa using p.le)
  have ball (v) (hv : ‖v‖ = η) : |ℓ v| ≤ 2 * (C * η ^ 3) ∧ |Q v| ≤ 3 * (C * η ^ 3) := by
    have b1 := b v; have b2 := b (-v); have s1 := small v hv.le; have s2 := small (-v) (by simpa using hv.le)
    have : Q (-v) = Q v := by simpa using a (-1) v
    rw [norm_neg, this, map_neg] at b2
    rw [hv] at b1 b2
    simp only [abs_le] at b1 b2 s1 s2 s0 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2, s1.1, s1.2, s2.1, s2.2, s0.1, s0.2]
  have all (v) : |ℓ v| ≤ 2 * (C * η ^ 2) * ‖v‖ ∧ |Q v| ≤ 3 * (C * η) * ‖v‖ ^ 2 := by
    obtain rfl | n := eq_or_ne v 0
    · simpa using a 0 0
    have n := norm_pos_iff.2 n
    have k : 0 < η / ‖v‖ := by positivity
    obtain ⟨u, w⟩ := ball ((η / ‖v‖) • v) (by rw [norm_smul, Real.norm_of_nonneg k.le]; field_simp)
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos k] at u
    rw [a, abs_mul, abs_of_pos (pow_pos k 2)] at w
    exact ⟨le_of_mul_le_mul_left (u.trans_eq (by field_simp)) k, le_of_mul_le_mul_left (w.trans_eq (by field_simp)) (pow_pos k 2)⟩
  have zz := mul_nonneg z p.le
  have e3 : C * η ^ 3 ≤ C * η := by gcongr; exact pow_le_of_le_one p.le l (by simp)
  have e2 : C * η ^ 2 ≤ C * η := by gcongr; exact pow_le_of_le_one p.le l (by simp)
  refine ⟨f x, ℓ.mkContinuous _ fun v => (all v).1, by linarith, (ℓ.mkContinuous_norm_le (by positivity) _).trans (by linarith), fun y => ?_⟩
  rw [LinearMap.mkContinuous_apply]
  obtain c | c := le_or_gt ‖δ y‖ η
  · rw [near y c]
    refine ⟨by linarith [small _ c], ?_⟩
    have := abs_add_le (f (x + δ y) - f x - ℓ (δ y) - Q (δ y)) (Q (δ y))
    rw [sub_add_cancel] at this
    nlinarith [b (δ y), (all (δ y)).2, mul_nonneg (mul_nonneg z (sq_nonneg ‖δ y‖)) (sub_nonneg.2 c)]
  · refine ⟨by linarith [(far y c).1], ?_⟩
    have h1 : C * η * η ^ 2 ≤ C * η * ‖δ y‖ ^ 2 := by gcongr
    have h2 : C * η * (η * ‖δ y‖) ≤ C * η * (‖δ y‖ * ‖δ y‖) := by gcongr
    nlinarith [abs_sub (F y - f x) (ℓ (δ y)), abs_sub (F y) (f x), (far y c).2, (all (δ y)).1]

end Cubic

end FormsAsCovers.Infinity.Unit
