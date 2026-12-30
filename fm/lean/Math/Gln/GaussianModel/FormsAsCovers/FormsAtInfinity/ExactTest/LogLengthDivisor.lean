import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Grand.Limit hiding Tame
open Polar Filter Topology Real
open FormsAsCovers.Infinity.Norm (Fibre Fn)
open scoped Matrix ContDiff

variable {P : Type} [Divisors P] {Y : Tests.Space P} {n N : ℕ} (L : Labels n P) {x : Point n}

open Classical in
def period (p : P) : ℝ := if h : ∃ x κ, L.At κ p x then L.z p * log (len h.choose.2.1 ^ 2) else 0

variable {L} in
theorem period_eq {κ p} (a : L.At κ p x) : period L p = L.z p * log (len x.2.1 ^ 2) := by
  have h : ∃ x κ, L.At κ p x := ⟨x, κ, a⟩
  obtain ⟨ν, b⟩ := h.choose_spec
  obtain ⟨C, lt⟩ := L.key_lt
  have key (κ) : L.key 1 κ = 0 := by simpa using lt 1 one_ne_zero κ
  obtain ⟨γ, -, c, d, one, -, e⟩ := L.unique a b one_ne_zero (by rw [key, key])
  rw [period, dif_pos h, e]
  simp [rescale, move, Polar.len_mul, one]

theorem exists_le (F : Frame n) : ∃ R ≥ 2, F.EntriesBoundedBy₄ R := by
  have h (A : Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ R in atTop, ∀ i j, ‖A i j‖ ≤ R :=
    eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_ge_atTop _
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 2, h F.h, h F.h', h (complex F.γ), h (complex F.γ'), eventually_ge_atTop (F.d : ℝ)] with R r a b c d e
  exact ⟨r, a, b, c, d, e⟩

theorem exists_ratio (F : Frame n) : ∃ h, ContDiff ℝ 2 h ∧ ∀ x : Point n, x.2.1 ≠ 0 →
    h (coords (F.map x)) = log (len x.2.1 ^ 2) - 2 * log (len (F.map x).2.1) := by
  obtain ⟨C, pos, le⟩ := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin F.h)).bound
  obtain ⟨a, e⟩ : ∃ a, a = (((n + 1) * C) ^ 2)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [e]; positivity
  have s : ContDiff ℝ 2 fun t => log (t ^ 2 + smoothTransition (a - t)) / 2 := by
    refine (ContDiff.log (by fun_prop) fun t => ne_of_gt ?_).div_const 2
    obtain l | l := lt_or_ge t a
    · have := smoothTransition.pos_of_pos (sub_pos.2 l); positivity
    · have := smoothTransition.nonneg (a - t); have := a0.trans_le l; positivity
  refine ⟨_, s.comp (Complex.reCLM.contDiff.comp (f := fun c => ∑ i, ∑ j, ∑ k, F.h' i j * star (F.h' i k) * c.2.1 j k) (by fun_prop)), fun x ne => ?_⟩
  have back : F.h' *ᵥ (F.map x).2.1 = x.2.1 := by simp [Frame.map, move, F.left]
  have p := len_pos' ne
  have q : 0 < len (F.map x).2.1 := len_pos' fun z => ne (by simp [← back, z])
  have l : len (F.map x).2.1 ≤ (n + 1) * C * len x.2.1 := by
    have : ‖(F.map x).2.1‖ ≤ C * ‖x.2.1‖ := le x.2.1
    grw [len_le' (F.map x).2.1, this, norm_le_len']; nlinarith [mul_pos pos p]
  have v : ∑ i, ∑ j, ∑ k, F.h' i j * star (F.h' i k) * (coords (F.map x)).2.1 j k = (len x.2.1 ^ 2 / len (F.map x).2.1 ^ 2 : ℝ) := by
    rw [len_sq' x.2.1, ← back]
    push_cast
    simp only [← Complex.mul_conj', Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul_sum, Finset.sum_div, coords, map_mul, Complex.star_def]
    congr! 3; ring
  have g : a ≤ len x.2.1 ^ 2 / len (F.map x).2.1 ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; grw [l]; exact le_of_eq (by rw [e]; field_simp)
  simp only [Function.comp, v, Complex.reCLM_apply, Complex.ofReal_re, smoothTransition.zero_of_nonpos (sub_nonpos.2 g), add_zero]
  rw [log_pow, log_div (by positivity) (by positivity)]; simp [log_pow]

theorem coords_rescale {c d : ℂ} (e : ‖c * d‖ = 1) (x : Point n) : coords (rescale c d x) = coords x := by
  have ne : c ≠ 0 := fun z => by simp [z] at e
  have one : (‖c‖ : ℂ) ^ 2 * (d * (starRingEnd ℂ) d) = 1 := by rw [Complex.mul_conj']; norm_cast; rw [← mul_pow, ← norm_mul, e, one_pow]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext i k <;> simp only [coords, rescale, Polar.len_mul, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul] <;> push_cast
  · rw [mul_pow, ← Complex.mul_conj', mul_mul_mul_comm, mul_div_mul_left _ _ (by simpa)]
  · linear_combination x.2.2 i * (starRingEnd ℂ) (x.2.2 k) * (len x.2.1 : ℂ) ^ 2 * one

theorem exists_period [NeZero n] : ∃ ε > 0, ∃ M₀ ≠ 0, ∀ (F : Frame n) (N : ℕ) κ, N ≠ 0 → M₀ * F.d ∣ N →
    ∃ σ S, DominatedSizeLE σ S ∧ ∀ p x, L.HasLabelModulo N κ p x → Close ε (F.map x) → σ p = period L p := by
  obtain ⟨ρ, K, M, h⟩ := exists_polarises n 2
  obtain ⟨ε, pos, inside⟩ := exists_close n h.pos
  refine ⟨ε, pos, M + 1, M.succ_ne_zero, fun F N κ z dvd => ?_⟩
  obtain ⟨R, two, le⟩ := exists_le F
  obtain ⟨f, s, e⟩ := exists_ratio F
  obtain ⟨C, -, d⟩ := h.smooth f s
  obtain ⟨_, a⟩ := L.exists_divisor (w' := 1) M.succ_ne_zero (h.sigma _ M.le_succ) (weight_polar K) fun c d e x ne => by
    simp only [rescale, Polar.len_mul]
    rw [log_mul (fun z => by simp [z] at e) (len_pos' ne).ne']; ring
  obtain ⟨_, b⟩ := L.exists_divisor (w := C * K) M.succ_ne_zero (d _ M.le_succ) (fun c d e x ne => by simp only [weight_polar K c d e x ne]; ring)
    (weight_zero fun c d e x => by simp only [coords_rescale e])
  obtain ⟨u, du, eu⟩ := a R two F κ le
  obtain ⟨v, dv, ev⟩ := b R two F κ le
  refine ⟨_, _, (du.add du).add dv, fun p x on c => ?_⟩
  simp only [eu p x (on.mono dvd z) (inside _ c), ev p x (on.mono dvd z) (inside _ c), e x on.ne, period_eq on.choose_spec.1]; ring

def chartLog (i : Fin n) (x : Point n) : ℝ := log (len x.2.1 ^ 2) - 2 * log ‖x.2.1 i‖

def entry (i : Fin n) : Point n →L[ℝ] ℂ := .proj i ∘L .fst ℝ (Fin n → ℂ) (Fin n → ℂ) ∘L .snd ..

variable {L} in
theorem over_period {F : Fibre Y} (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (ez : F.z = L.z) (lifts : L.Lifts F x) (flat : L.Flat F.H x) {i}
    (ne : x.2.1 i ≠ 0) (hα : x.2.2 ≠ 0) (det : detAt x ≠ 0) {k : Fn n} (e : k.1 =ᶠ[𝓝 x] chartLog i) (s : ℝ) {ε κ} (pos : 0 < ε) :
    F.Over (L.Lies N κ) x ε fun p y => s * (period L p - F.z p * k.1 y) := by
  have eq : (fun y => s * (log (len y.2.1 ^ 2) - k.1 y)) =ᶠ[𝓝 x] fun y => 2 * s * log ‖entry i y‖ := e.mono fun y e => by
    simp [e, chartLog, entry]; ring
  have sm : ContDiffAt ℝ 2 (fun y => log ‖entry i y‖) x := ((entry i).contDiff.contDiffAt.norm ℝ ne).log (norm_ne_zero_iff.2 ne)
  have f := Unit.flat_log (x := x) (entry i) ne (fun _ => rfl) (fun _ => rfl) fun c d => ⟨c, .inl rfl, fun _ => rfl⟩
  obtain ⟨M, z, O, o, h⟩ := flat (2 * s) _ (fun c d e y ne => by
      simp only [k.2.2 c d e y]
      simp only [rescale, Polar.len_mul, log_pow]
      rw [log_mul (fun z => by simp [z] at e) (len_pos' ne).ne']; push_cast; ring) ((contDiffAt_const.mul sm).congr_of_eventuallyEq eq) (by
    rw [Unit.jet_congr eq, Unit.jet_const_mul]
    · exact (Unit.flatJets x).smul_mem _ f
    all_goals exact sm) ε pos
  refine Labels.Loc.cover hY lifts (fun z => ne (by simp [z])) hα det (fun p c d e y => by simp only [k.2.2 c d e y]) ⟨M, z, O, o, fun κ => ?_⟩
  obtain ⟨v, c, e⟩ := h κ
  exact ⟨v, c, fun p y on m => by simp only [e p y on m, period_eq on.choose_spec.1, ez]; ring⟩

end FormsAsCovers.Infinity.Exact
