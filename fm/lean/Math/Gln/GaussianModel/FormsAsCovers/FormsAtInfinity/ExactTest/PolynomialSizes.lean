import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.NearlyConstantFunctions

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Grand.Limit hiding Tame
open Polar Filter Topology Metric
open FormsAsCovers.Infinity.Norm (Two)
open scoped Matrix ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {c : ℝ} {s : Set V}

def IsBetweenParabolas (s : Set V) (f : V → ℝ) (c : ℝ) : Prop :=
  ∀ v ∈ s, |f v| ≤ c ∧ ∃ l : V →L[ℝ] ℝ, ‖l‖ ≤ c ∧ ∀ w ∈ s, |f w - f v - l (w - v)| ≤ c * ‖w - v‖ ^ 2

theorem IsBetweenParabolas.neg (h : IsBetweenParabolas s f c) : IsBetweenParabolas s (fun v => -f v) c := fun v m => let ⟨a, l, b, t⟩ := h v m
  ⟨by simpa, -l, by simpa, fun w m => le_of_eq_of_le (by rw [← abs_neg]; congr 1; simp; ring) (t w m)⟩

theorem pinched_of_two (d : ContDiff ℝ 2 f) (h : ∀ v, Two f v c) : IsBetweenParabolas s f c := fun v _ => by
  refine ⟨by simpa using h v 0 (by simp), fderiv ℝ f v, by simpa using h v 1 (by simp), fun w _ => ?_⟩
  have p : 0 ≤ c := (norm_nonneg _).trans (h v 0 (by simp))
  have l (u) : ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ c * ‖u - v‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (d.fderiv_right (m := 1) le_rfl).differentiable (by simp) u)
    (fun u _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h u 2 le_rfl) trivial trivial
  simpa only [sq, mul_assoc] using! (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le' (fun u _ => d.differentiable (by simp) u)
    (fun u m => (l u).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 m) p)) (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)

variable (V) in
theorem exists_parabolas [FiniteDimensional ℝ V] (o : V) (B : ℝ) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → V → ℝ), (∀ i, ContDiff ℝ 2 (e i)) ∧ ∃ K > 0,
    ∀ {s f c}, 0 < c → s ⊆ closedBall o B → IsBetweenParabolas s f c → ∀ v ∈ s, ∃ a : ι → ℝ, (∀ i, |a i| ≤ c * K) ∧ ∑ i, a i * e i v = f v ∧
      ∀ w ∈ s, ∑ i, a i * e i w ≤ f w := by
  obtain ⟨d, ⟨E⟩⟩ : ∃ d, Nonempty (V ≃L[ℝ] Fin d → ℝ) := ⟨_, ⟨(Module.finBasis ℝ V).equivFunL⟩⟩
  obtain ⟨k, -, bd⟩ := E.symm.toContinuousLinearMap.bound
  have sq (v) : ‖v‖ ^ 2 ≤ k ^ 2 * ∑ t, E v t ^ 2 := by
    have a : ‖v‖ ≤ k * ‖E v‖ := by simpa using bd (E v)
    have b : ‖E v‖ ≤ √(∑ t, E v t ^ 2) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := (E v · ^ 2)) (fun _ _ => sq_nonneg _) (Finset.mem_univ t))
    grw [a, mul_pow, b, Real.sq_sqrt (by positivity)]
  let A (y : ℝ × (V →L[ℝ] ℝ) × V) : Unit ⊕ Fin d ⊕ Fin d → ℝ := Sum.elim (fun _ => y.1 - y.2.1 y.2.2 - k ^ 2 * ∑ t, E y.2.2 t ^ 2)
    (Sum.elim (fun t => y.2.1 (E.symm (Pi.single t 1)) + k ^ 2 * (2 * E y.2.2 t)) fun _ => -k ^ 2)
  have : Continuous A := continuous_pi (by rintro (_ | _ | _) <;> simp only [A, Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
  obtain ⟨K, pos, le⟩ := (((isCompact_closedBall 0 1).prod ((isCompact_closedBall 0 1).prod (isCompact_closedBall o B))).image this).isBounded.exists_pos_norm_le
  let e : Unit ⊕ Fin d ⊕ Fin d → V → ℝ := Sum.elim (fun _ _ => 1) (Sum.elim (fun t v => E v t) fun t v => E v t ^ 2)
  have val (y w) : ∑ i, A y i * e i w = y.1 + y.2.1 (w - y.2.2) - k ^ 2 * ∑ t, E (w - y.2.2) t ^ 2 := by
    have a : y.2.1 w = ∑ t, y.2.1 (E.symm (Pi.single t 1)) * E w t := by
      conv_lhs => rw [← E.symm_apply_apply w, pi_eq_sum_univ' (E w)]
      simp [mul_comm]
    have b : ∑ t, E (w - y.2.2) t ^ 2 = ∑ t, (E w t ^ 2 - 2 * E y.2.2 t * E w t + E y.2.2 t ^ 2) := Finset.sum_congr rfl fun _ _ => by simp; ring
    rw [b, map_sub, a]
    simp [A, e, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  have sm (t) : ContDiff ℝ 2 fun v => E v t := contDiff_pi.1 E.contDiff t
  refine ⟨_, inferInstance, e, Sum.rec (fun _ => contDiff_const) (Sum.rec sm fun t => (sm t).pow 2), K, pos, fun {s f c} p sub h v m => ?_⟩
  obtain ⟨a, l, b, t⟩ := h v m
  refine ⟨fun i => c * A (c⁻¹ * f v, c⁻¹ • l, v) i, fun i => ?_, ?_, fun w m => ?_⟩
  · rw [abs_mul, abs_of_pos p]; gcongr
    exact (norm_le_pi_norm (A _) i).trans (le _ ⟨_, ⟨by simpa [abs_of_pos p, inv_mul_le_iff₀ p], by simpa [norm_smul, abs_of_pos p, inv_mul_le_iff₀ p], sub m⟩, rfl⟩)
  all_goals simp only [mul_assoc, ← Finset.mul_sum, val]
  · simp [p.ne']
  rw [mul_sub, mul_add, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ p.ne', mul_inv_cancel_left₀ p.ne']
  linarith [(abs_le.1 (t w m)).1, mul_le_mul_of_nonneg_left (sq (w - v)) p.le]

variable {P : Type} [Divisors P] {n N : ℕ} (L : Labels n P)

theorem exists_touch {ι : Type} [Fintype ι] {u : ι → P → ℝ} {M} (h : ∀ i, DominatedSizeLE (u i) M) : ∃ H : P → ℝ, IsConvex H ∧ SizeLE H (Fintype.card ι * M) ∧
    ∀ (S : Set P) (w : P → ℝ), ∀ c ≥ 0, (∀ p ∈ S, ∃ a : ι → ℝ, (∀ i, |a i| ≤ c) ∧ ∑ i, a i * u i p = w p ∧ ∀ q ∈ S, ∑ i, a i * u i q ≤ w q) →
      ∃ v : P → ℝ, IsConvex v ∧ SizeLE v (2 * c * (Fintype.card ι * M)) ∧ ∀ p ∈ S, v p = c * H p + w p := by
  choose su H sH d using h
  have size : SizeLE (fun p => ∑ i, H i p) (Fintype.card ι * M) := by simpa using SizeLE.sum (s := .univ) fun i _ => sH i
  refine ⟨_, convex_sum fun i _ => (((d i).1.add (d i).2).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by ring, size, fun S w c pos t => ?_⟩
  obtain e | _ := isEmpty_or_nonempty S
  · exact ⟨_, .zero, .zero (by have := size.nonneg; positivity), fun p m => e.elim ⟨p, m⟩⟩
  choose a le eq below using fun p : S => t p p.2
  obtain ⟨v, cv, sv, lub⟩ := (Family.sum .univ fun i => Family.of_dominates (d i) (sH i) (su i) (le · i)).exists_sup
  refine ⟨v, cv, sv.mono (le_of_eq (by simp; ring)), fun p m => (lub p).unique (IsGreatest.isLUB ⟨⟨⟨p, m⟩, ?_⟩, Set.forall_mem_range.2 fun q => ?_⟩)⟩
  all_goals simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exacts [congrArg _ (eq ⟨p, m⟩), add_le_add le_rfl (below q p m)]

def Governs (N : ℕ) (κ : L.Cell) (R : Frame n) (δ : ℝ) (H : P → ℝ) : Prop := ∀ {f c φ}, 0 < c → ContDiff ℝ 2 f → (∀ v, Two f v c) →
  f.support ⊆ closedBall (origin n) (δ / 4) → Lifted L N κ R δ f φ → Dominates (fun p => c * H p) fun p => L.z p * φ p

theorem exists_governs [NeZero n] : ∃ M₀ ≠ 0, ∀ᶠ δ in 𝓝 0, 0 < δ → ∀ N ≠ 0, ∃ C : ℕ, ∀ B ≥ 2, ∀ (R : Frame n) κ, R.EntriesBoundedBy₄ B → M₀ * R.d ∣ N →
    ∃ H, IsConvex H ∧ SizeLE H (B ^ C) ∧ Governs L N κ R δ H := by
  obtain ⟨ε, δ₀, pos, le, M, z, h⟩ := L.exists_cutoff
  refine ⟨M, z, (eventually_le_nhds pos).mono fun δ l pos N z => ?_⟩
  obtain ⟨ι, _, e, sm, K, k, touch⟩ := exists_parabolas _ (origin n) δ
  let χ : ContDiffBump (origin n) := ⟨δ / 4, δ, by linarith, by linarith⟩
  have supp {x} (ne : χ (invar x) ≠ 0) : Close δ x := close_iff.2 (not_lt.1 fun lt => ne (χ.zero_of_le_dist lt.le))
  choose C h using fun i => h (fun v => χ v * e i v) (χ.contDiff.mul (sm i)) χ.hasCompactSupport.mul_right fun x ne => le_trans (supp (left_ne_zero_of_mul ne)) l
  obtain ⟨D, top⟩ := Finite.exists_le C
  obtain ⟨E, big⟩ := pol fun B => K * (Fintype.card ι * (B + N) ^ D)
  refine ⟨E, fun B two R κ b dvd => ?_⟩
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  choose u dom eq zero using fun i => h i (B + N) (by linarith) R N κ (b.mono (by linarith)) z (by linarith) dvd
  obtain ⟨H, cv, size, t⟩ := exists_touch fun i => (dom i).mono (pow_le_pow_right₀ (by linarith) (top i))
  refine ⟨_, cv.const_mul k.le, (size.const_mul k.le).mono (big B two), fun {f c φ} p s bd sub lift => ?_⟩
  have keep (v) : χ v * f v = f v := by
    by_cases z : f v = 0
    · simp [z]
    rw [χ.one_of_mem_closedBall (sub z), one_mul]
  have pt (p) : ∃ v ∈ closedBall (origin n) δ, ∃ r ≥ 0, L.z p * φ p = r * f v ∧ ∀ i, u i p = r * e i v := by
    by_cases on : ∃ x, L.HasLabelModulo N κ p x ∧ Close δ (R.map x)
    · obtain ⟨x, on, c⟩ := on
      exact ⟨_, close_iff.1 c, L.z p * χ (invar (R.map x)), mul_nonneg on.pos.le χ.nonneg, by rw [lift.eq on c, mul_assoc, keep],
        fun i => by rw [eq i p x on (le_trans c (l.trans le)), mul_assoc]⟩
    refine ⟨_, mem_closedBall_self pos.le, 0, le_rfl, by simp [not_imp_comm.1 lift.zero on], fun i => ?_⟩
    rw [zero_mul]; by_contra ne
    obtain ⟨x, o, c⟩ := not_imp_comm.1 (zero i p) ne
    exact on ⟨x, o, supp fun z => ne (by simp [eq i p x o c, z])⟩
  choose v mem r r0 val each using pt
  have key {g} (h : IsBetweenParabolas (closedBall (origin n) δ) g c) : IsConvex fun p => c * K * H p + r p * g (v p) := by
    obtain ⟨w, cw, -, e⟩ := t .univ (fun p => r p * g (v p)) (c * K) (by positivity) fun q _ => (touch p le_rfl h _ (mem q)).imp fun a h => by
      simp only [each, mul_left_comm (a _), ← Finset.mul_sum]
      exact ⟨h.1, congrArg _ h.2.1, fun q _ => mul_le_mul_of_nonneg_left (h.2.2 _ (mem q)) (r0 q)⟩
    exact cw.congr (e · trivial)
  exact ⟨(key (pinched_of_two s bd)).congr fun p => by simp only [val]; ring, (key (pinched_of_two s bd).neg).congr fun p => by simp only [val]; ring⟩

theorem pinched_log (l : V →L[ℝ] ℝ) {B : ℝ} (one : 1 ≤ B) (le : ‖l‖ ≤ B) (h : ∀ v ∈ s, B⁻¹ ≤ l v ∧ ‖v‖ ≤ 1) : IsBetweenParabolas s (fun v => Real.log (l v)) (B ^ 4) := by
  have pos (v m) : 0 < l v := lt_of_lt_of_le (by positivity) (h v m).1
  have inv (v m) : (l v)⁻¹ ≤ B := inv_le_of_inv_le₀ (by positivity) (h v m).1
  intro v m
  have p := pos v m
  have up : l v ≤ B := (le_abs_self _).trans ((l.unit_le_opNorm v (h v m).2).trans le)
  have four : B ≤ B ^ 4 := le_self_pow₀ one (by simp)
  refine ⟨abs_le.2 ⟨by linarith [Real.one_sub_inv_le_log_of_pos p, inv v m], by linarith [Real.log_le_sub_one_of_pos p]⟩, (l v)⁻¹ • l, ?_, fun w k => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; grw [inv v m, le, ← sq]; exact pow_le_pow_right₀ one (by simp)
  have q := pos w k
  have a := Real.log_le_sub_one_of_pos (div_pos q p)
  have b := Real.one_sub_inv_le_log_of_pos (div_pos q p)
  rw [Real.log_div q.ne' p.ne'] at a b
  have e : ((l v)⁻¹ • l) (w - v) = l w / l v - 1 := by simp only [ContinuousLinearMap.smul_apply, map_sub, smul_eq_mul]; field_simp
  have d : l w / l v - 2 + (l w / l v)⁻¹ = (l v)⁻¹ * (l w)⁻¹ * ‖l (w - v)‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs, map_sub]; field_simp; ring
  have : (l v)⁻¹ * (l w)⁻¹ * ‖l (w - v)‖ ^ 2 ≤ B * B * (B * ‖w - v‖) ^ 2 := by gcongr; exacts [inv v m, inv w k, l.le_of_opNorm_le le _]
  dsimp only; rw [e, abs_of_nonpos (by linarith)]; linarith

def metric (h : Matrix (Fin n) (Fin n) ℂ) : (Fin n → Fin n → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM ∘L ∑ i, ∑ j, ∑ k, (h i j * star (h i k)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) k ∘L .proj j)

theorem metric_coords (h) (x : Point n) : metric h (coords x).2.1 = len (h *ᵥ x.2.1) ^ 2 / len x.2.1 ^ 2 := by
  refine (congrArg Complex.re ?_).trans (Complex.ofReal_re _)
  rw [len_sq' (h *ᵥ _)]
  push_cast
  simp [← Complex.mul_conj', Matrix.mulVec, dotProduct, Finset.sum_mul_sum, Finset.sum_div, coords]
  congr! 3; ring

theorem exists_size [NeZero n] : ∃ M₀ ≠ 0, ∃ C : ℕ, ∀ᶠ δ in 𝓝 0, ∀ B ≥ 2, ∀ (R : Frame n) N κ, R.EntriesBoundedBy₄ B → N ≠ 0 → M₀ * R.d ∣ N →
    ∃ σ, DominatedSizeLE σ (B ^ C) ∧ ∀ p x, L.HasLabelModulo N κ p x → Close δ (R.map x) → σ p = period L p := by
  obtain ⟨ρ, K₀, M, h⟩ := exists_polarises n 2
  obtain ⟨ε, pos, inside⟩ := exists_close n h.pos
  obtain ⟨ι, _, e, sm, K, k, touch⟩ := exists_parabolas (Fin n → Fin n → ℂ) 0 1
  choose A _ d using fun i => h.smooth (fun c => e i c.2.1) ((sm i).comp (by fun_prop))
  obtain ⟨C₀, a⟩ := L.exists_divisor (w' := 1) M.succ_ne_zero (h.sigma _ M.le_succ) (weight_polar K₀) fun c d e x ne => by
    simp only [rescale, Polar.len_mul]
    rw [Real.log_mul (fun z => by simp [z] at e) (len_pos' ne).ne']; ring
  choose C b using fun i => L.exists_divisor (w := A i * K₀) M.succ_ne_zero (d i _ M.le_succ)
    (fun c d e x ne => by simp only [weight_polar K₀ c d e x ne]; ring) (weight_zero fun c d e x => by simp only [coords_rescale e])
  obtain ⟨D, top⟩ := Finite.exists_le C
  obtain ⟨Q, big⟩ := pol fun B => n * (n * (n * (B * B))) + (n * (n * B)) ^ 2
  obtain ⟨E, last⟩ := pol fun B => B ^ C₀ + B ^ C₀ + (2 * ((B ^ Q) ^ 4 * K) * (Fintype.card ι * B ^ D) + (B ^ Q) ^ 4 * K * (Fintype.card ι * B ^ D))
  refine ⟨M + 1, M.succ_ne_zero, E, (eventually_le_nhds pos).mono fun δ l B two R N κ le z dvd => ?_⟩
  have one : 1 ≤ B := by linarith
  obtain ⟨u₀, du, eu⟩ := a B two R κ le
  choose u dom eq using fun i => b i B two R κ le
  obtain ⟨H, cv, size, t⟩ := exists_touch fun i => (dom i).mono (pow_le_pow_right₀ one (top i))
  have back (x) : R.h' *ᵥ (R.map x).2.1 = x.2.1 := by simp [Frame.map, move, R.left]
  have q {x : Point n} (ne : x.2.1 ≠ 0) : 0 < len (R.map x).2.1 := len_pos' fun z => ne (by simp [← back x, z])
  let s := (fun x => (coords (R.map x)).2.1) '' {x | x.2.1 ≠ 0}
  have small : ∀ v ∈ s, (B ^ Q)⁻¹ ≤ metric R.h' v ∧ ‖v‖ ≤ 1 := by
    rintro _ ⟨x, ne, rfl⟩
    have := q ne
    refine ⟨?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_⟩
    · have : ‖(R.map x).2.1‖ ≤ n * (B * len x.2.1) := (pi_norm_le_iff_of_nonempty _).2 fun i =>
        Norm.norm_dot (le.h i) fun j => (norm_le_pi_norm _ j).trans (norm_le_len' _)
      dsimp only; rw [metric_coords, back, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      grw [len_le' (R.map x).2.1, this, ← big B two, ← mul_assoc (n : ℝ) B, ← mul_assoc, mul_pow]
      gcongr; exact le_add_of_nonneg_left (by positivity)
    simp only [coords, norm_div, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg this.le]
    rw [div_le_one (by positivity), sq]; gcongr <;> exact (norm_le_pi_norm ..).trans (norm_le_len' _)
  have pin := pinched_log (metric R.h') (one_le_pow₀ one) (le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply]
    refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le (n := fun _ => B * B * ‖v‖) _ fun k _ => ?_).trans (by simp [mul_assoc])
    change ‖R.h' i j * star (R.h' i k) * v j k‖ ≤ _
    rw [norm_mul, norm_mul, norm_star]; gcongr
    exacts [le.h' i j, le.h' i k, (norm_le_pi_norm ..).trans (norm_le_pi_norm v j)]) ((le_add_of_nonneg_right (by positivity)).trans (big B two))) small
  obtain ⟨v, cw, sv, ev⟩ := t {p | ∃ x, L.HasLabelModulo N κ p x ∧ Close ε (R.map x)} (fun p => period L p - 2 * u₀ p) ((B ^ Q) ^ 4 * K) (by positivity) fun p ⟨x, on, c⟩ => by
    obtain ⟨a, h⟩ := touch (by positivity) (fun v m => mem_closedBall_zero_iff.2 (small v m).2) pin _ ⟨x, on.ne, rfl⟩
    have val {p x} (on : L.HasLabelModulo N κ p x) (c : Close ε (R.map x)) : ∑ i, a i * u i p = L.z p * ∑ i, a i * e i (coords (R.map x)).2.1 ∧
        period L p - 2 * u₀ p = L.z p * Real.log (metric R.h' (coords (R.map x)).2.1) := by
      have := q on.ne; have := len_pos' on.ne
      simp only [eq _ p x (on.mono dvd z) (inside _ c), eu p x (on.mono dvd z) (inside _ c), mul_left_comm (a _), Finset.mul_sum, true_and]
      rw [metric_coords, back, period_eq on.choose_spec.1, Real.log_div (by positivity) (by positivity)]; simp; ring
    refine ⟨a, h.1, by rw [(val on c).1, (val on c).2, h.2.1], fun p ⟨x, on, c⟩ => ?_⟩
    rw [(val on c).1, (val on c).2]; exact mul_le_mul_of_nonneg_left (h.2.2 _ ⟨x, on.ne, rfl⟩) on.pos.le
  have self {v : P → ℝ} {S} (c : IsConvex v) (s : SizeLE v S) : DominatedSizeLE v S := ⟨s, v, s, c.dominates⟩
  have p : 0 ≤ (B ^ Q) ^ 4 * K := by positivity
  exact ⟨_, ((du.add du).add ((self cw sv).sub (self (cv.const_mul p) (size.const_mul p)))).mono (last B two),
    fun p x on c => by simp only [ev p ⟨x, on, le_trans c l⟩]; ring⟩

end FormsAsCovers.Infinity.Exact
