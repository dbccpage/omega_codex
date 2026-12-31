import Gln.GaussianModel.AllRanks.EntryTimes.AdelicBumps

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Matrix Set Real Filter
open BallForms (gauss)
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {N : Window} {r r' τ w k : ℝ} {M : ℕ} {f : 𝓢(Euc (Fin n), ℝ)} {u : Fin n → 𝔸} {φ : Test (Fin n) ℝ}

variable (c) in
def smear (r : ℝ) (φ : Test (Fin n) ℝ) (x : Fin n → 𝔸) : ℝ := ∫ v, φ (x + vec v 0) ∂gauss (blur c r)

theorem smear_nonneg (pos : ∀ x, 0 ≤ φ x) (x) : 0 ≤ smear c r φ x := integral_nonneg fun _ => pos _

theorem integral_blur {g : Euc (Fin n) → ℝ} (hg : Continuous g) (r τ) :
    ∫ v, g v ∂gauss (blur c r) = ∫ v, g (exp ((r - τ) / c.z) • v) ∂gauss (blur c τ) := by
  rw [blur_eq_sq c r τ, integral_gauss_smul (blur_nonneg c τ) hg]

theorem smear_le (p : 0 < c.z) (pos : ∀ x, 0 ≤ φ x) (l : r ≤ r') (l' : r' ≤ r + c.z * log 2) (x) : smear c r φ x ≤ 2 ^ n * smear c r' φ x := by
  have : exp ((r' - r) / c.z) ≤ 2 := by rw [← le_log_iff_exp_le two_pos, div_le_iff₀ p]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) this n) (smear_nonneg pos x))
  rw [smear, smear, integral_blur (by fun_prop) r' r]
  exact integral_gauss_le (blur_nonneg c r) (by fun_prop) (fun _ => pos _) (fun _ => (le_abs_self _).trans (φ.norm_le_seminorm 0 _))
    (one_le_exp (div_nonneg (sub_nonneg.2 l) p.le))

@[simp] theorem smear_bump [NeZero M] : smear c r (bump f M 0) 0 = ∫ v, f v ∂gauss (blur c r) := by simp [smear]

theorem smear_translate (x) : smear c r (Test.translate u φ) (u + x) = smear c r φ x := by simp [smear, add_assoc]

theorem mass_of_pos (p : 0 < c.z) (M r φ) : c.mass M r φ = c.mass 1 r φ := by
  obtain ⟨j, b, h⟩ := c.exists_isBlurred p
  simp only [c.mass_apply, h.measure_eq]

variable (c) in
structure Blurred where
  j : ℕ
  le : j ≤ n
  z_pos : 0 < c.z
  atom : (Fin j → ℚ) →ₗ[ℚ] Fin n → 𝔸
  root : (Fin j → ℚ) →ₗ[ℚ] Euc (Fin j)
  mem_lattice {t d} : finite (atom t) ∈ lattice (Fin n) d ↔ ∃ m : Fin j → ℤ, t = fun i => d * m i
  mem_core (t) : atom t ∈ c.core
  hasSum' : ∀ r φ, HasSum (fun t => exp (-π * (exp (-r / c.z) * ‖root t‖) ^ 2) * smear c r φ (atom t)) (c.mass 1 r φ)

structure Atoms.Lift (A : Atoms c N) extends Blurred c where
  emb : A →+ Fin j → ℚ
  real_eq (a) : real (atom (emb a)) = (A.addr a).1
  inCell (a) : N.InCell (finite (atom (emb a))) (A.addr a).2
  surj {t} : finite (atom t) ∈ lattice (Fin n) (N.den : ℚ)⁻¹ → ∃ a, emb a = t
  norm_root {a} : a ≠ 0 → ‖root (emb a)‖ = exp (A.time a / c.z)

theorem Atoms.nonempty_lift (A : Atoms c N) (p : 0 < c.z) : Nonempty A.Lift := by
  obtain ⟨j, b, e, hb, H, H'⟩ := A.blurred p
  obtain ⟨ρ, hρ⟩ := Entry.exists_root b.toBallForms
  let ι : (Fin j → ℚ) →ₗ[ℚ] Fin j → ℝ := (Algebra.linearMap ℚ ℝ).compLeft _
  have hι (m : Fin j → ℤ) : ι (fun i => m i / N.den) = fun i => (m i / N.den : ℝ) := by ext; simp [ι]
  obtain ⟨α, hα⟩ : ∃ α : (Fin j → ℚ) →ₗ[ℚ] Fin n → 𝔸, ∀ t, α t = 𝔸.vec (b.pos (ι t)) (b.fin t) :=
    ⟨(AddMonoidHom.mk' (fun t => 𝔸.vec (b.pos (ι t)) (b.fin t)) (by simp [𝔸.vec_add])).toRatLinearMap, fun _ => rfl⟩
  refine ⟨⟨j, b.rank_le, p, α, ρ.restrictScalars ℚ ∘ₗ ι, by simp [hα, b.fin_mem_lattice], fun t => hα t ▸ hb.atom_mem_core t, fun r φ => ?_⟩,
    .mk' (fun a i => e a i / N.den) fun _ _ => by ext; simp [add_div], fun a => ?_, fun a => ?_, fun {t} m => ?_, fun {a} ne => ?_⟩
  · rw [c.mass_apply, hb.measure_eq]
    refine ((b.flow (r / c.z)).hasSum_integral φ).congr_fun fun t => ?_
    rw [hα]
    change exp (-π * (exp (-r / c.z) * ‖ρ (ι t)‖) ^ 2) * ∫ v, φ (vec (b.pos (ι t)) (b.fin t) + vec v 0) ∂gauss (blur c r) =
      exp (-π * (ι t ⬝ᵥ (exp (-2 * (r / c.z)) • b.q) *ᵥ ι t)) * ∫ v, φ (vec (b.pos (ι t) + v) (b.fin t)) ∂gauss (exp (2 * (r / c.z)) • b.q')
    simp only [← 𝔸.vec_add, add_zero, blur_of_blurred hb, mul_pow, ← hρ, BallForms.quad, smul_mulVec, dotProduct_smul, ← exp_nat_mul, smul_eq_mul]
    ring_nf
  · simp only [hα, real_vec, H, AddMonoidHom.mk'_apply, hι]; rfl
  · simpa only [hα, finite_vec, H, AddMonoidHom.mk'_apply] using inCell_frame b N (e a)
  · simp only [hα, finite_vec, b.fin_mem_lattice] at m
    obtain ⟨m, rfl⟩ := m
    exact ⟨e.symm m, by ext; simp [div_eq_inv_mul]⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (exp_nonneg _)]
    simp only [← exp_nat_mul, ← mul_div_assoc, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AddMonoidHom.mk'_apply, hι, ← hρ, H' a ne, Nat.cast_ofNat]

namespace Blurred

variable (B : Blurred c) {t : Fin B.j → ℚ}

def size (r : ℝ) (t : Fin B.j → ℚ) : ℝ := exp (-r / c.z) * ‖B.root t‖

def share (r : ℝ) (φ : Test (Fin n) ℝ) (t : Fin B.j → ℚ) : ℝ := exp (-π * B.size r t ^ 2) * smear c r φ (B.atom t)

theorem hasSum (r φ) : HasSum (B.share r φ) (c.mass 1 r φ) := B.hasSum' r φ

theorem size_nonneg (r t) : 0 ≤ B.size r t := by unfold size; positivity
@[simp] theorem size_zero (r) : B.size r 0 = 0 := by simp [size]
@[simp] theorem share_zero (r φ) : B.share r φ 0 = smear c r φ 0 := by simp [share]
theorem size_eq (r τ t) : B.size r t = exp ((τ - r) / c.z) * B.size τ t := by simp only [size, ← mul_assoc, ← exp_add]; ring_nf
theorem size_sub_le (r t t') : B.size r (t - t') ≤ B.size r t + B.size r t' := by unfold size; grw [map_sub, norm_sub_le, mul_add]
theorem size_nsmul (r t) (k : ℕ) : B.size r (k • t) = k * B.size r t := by rw [size, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul, mul_left_comm, size]

theorem share_nonneg (pos : ∀ x, 0 ≤ φ x) (t) : 0 ≤ B.share r φ t := mul_nonneg (exp_nonneg _) (smear_nonneg pos _)

include B in
theorem zero_le_mass [NeZero M] (h : IsBump w f) (r) : ∫ v, f v ∂gauss (blur c r) ≤ c.mass 1 r (bump f M 0) := by
  simpa using le_hasSum (B.hasSum r (bump f M 0)) 0 fun t _ => B.share_nonneg (h.bump_nonneg 0) t

theorem hasSum_translate (r φ t) :
    HasSum (fun t' => exp (-π * B.size r (t + t') ^ 2) * smear c r φ (B.atom t')) (c.mass 1 r (Test.translate (B.atom t) φ)) := by
  simpa [Function.comp_def, share, smear_translate] using (Equiv.addLeft t).hasSum_iff.2 (B.hasSum r (Test.translate (B.atom t) φ))

def Far (τ : ℝ) (M : ℕ) (w k : ℝ) (u : Fin n → 𝔸) (t : Fin B.j → ℚ) : Prop :=
  finite (B.atom t) - finite u ∈ lattice (Fin n) M → k ≤ B.size τ t ∨ k * (2 * w) ≤ ‖real (B.atom t) - real u‖

def Apart (τ : ℝ) (M : ℕ) (w k : ℝ) : Prop := ∀ t ≠ 0, B.Far τ M w k 0 t

variable {B} in
theorem Apart.one (h : B.Apart τ M w k) (hw : 0 < w) (l : 1 ≤ k) : B.Apart τ M w 1 := fun t ne m => (h t ne m).imp l.trans (le_trans (by gcongr))

end Blurred

variable (n) in
theorem exists_share_le (m : ℕ) : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M w u φ τ} (r t), 0 < w → Lives M w u φ → spread c τ ≤ w →
    ∀ l ≥ 1, l = max (B.size τ t) (‖real (B.atom t) - real u‖ / (2 * w)) → |B.share r φ t| ≤ C * (exp ((r - τ) / c.z) / l) ^ m := by
  obtain ⟨C, hC, H⟩ := exists_abs_integral_le n m
  refine ⟨max (m.factorial * exp 1) C, by positivity, fun {c} B M w u φ τ r t hw sm sp l hl e => ?_⟩
  rw [Blurred.share, abs_mul, abs_exp]
  obtain ⟨e, -⟩ | ⟨e, -⟩ := max_eq_iff.1 e.symm
  · have h₁ : |smear c r φ (B.atom t)| ≤ 1 := (norm_integral_le_of_norm_le_const (f := fun v => φ (B.atom t + vec v 0))
      (.of_forall fun _ => sm.abs_le _)).trans (by simp)
    rw [B.size_eq τ r] at e
    have p : 0 < B.size r t := pos_of_mul_pos_right (e ▸ one_pos.trans_le hl) (exp_nonneg _)
    have h₂ := pow_div_factorial_le_exp _ p.le m
    rw [div_le_iff₀' (by positivity)] at h₂
    grw [h₁, ← le_max_left, ← e, div_mul_cancel_left₀ (exp_ne_zero _), inv_pow, le_mul_inv_iff₀ (by positivity), h₂, mul_one, mul_left_comm, ← exp_add]
    gcongr
    nlinarith [pi_gt_three, sq_nonneg (B.size r t - 1), sq_nonneg (B.size r t)]
  · grw [exp_le_one_iff.2 (by simp; positivity), one_mul, ← le_max_right, smear,
      H (K := ((l * w) ^ m)⁻¹) (blur_nonneg c r) (by positivity), ← spread, spread_eq c r τ]
    · have := spread_nonneg c τ
      grw [sp]
      exact le_of_eq (by simp only [mul_pow, div_pow]; field_simp)
    intro v
    by_cases z : φ (B.atom t + vec v 0) = 0
    · rw [z, abs_zero]; positivity
    grw [sm.abs_le, one_le_inv_mul₀ (by positivity)]
    gcongr
    have := sm.near z
    rw [map_add, real_vec, add_sub_right_comm] at this
    rw [div_eq_iff (by positivity)] at e
    nlinarith [norm_le_add_norm_add (real (B.atom t) - real u) v]

variable (n) in
theorem exists_tail : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M w u φ τ k r} (s : Finset _), 0 < w → Lives M w u φ → spread c τ ≤ w →
    B.Apart τ M w 1 → 1 ≤ k → (∀ t ∉ s, B.Far τ M w k u t) → r ≤ τ → |c.mass 1 r φ - ∑ t ∈ s, B.share r φ t| ≤ C / k * exp ((r - τ) / c.z) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_share_le n (n + n + 2 + 1)
  refine ⟨C * 2 ^ (n + n + 2) * (2 * (2 / 1 + 1) ^ (n + n)), by positivity, fun {c} B M w u φ τ k r s hw sm sp ap hk far hr => ?_⟩
  refine le_of_tendsto (Tendsto.sub_const (B.hasSum r φ) _).abs ((eventually_ge_atTop s).mono fun s' sub => ?_)
  let p (t) := (exp (-τ / c.z) • B.root t, (2 * w)⁻¹ • real (B.atom t))
  have norm (t u) : ‖p t - (0, (2 * w)⁻¹ • real u)‖ = max (B.size τ t) (‖real (B.atom t) - real u‖ / (2 * w)) := by
    simp [p, ← smul_sub, norm_smul, Blurred.size, abs_of_pos hw, div_eq_inv_mul]
  have le {t u k} (h : B.Far τ M w k u t) (m : finite (B.atom t) - finite u ∈ lattice (Fin n) M) : k ≤ ‖p t - (0, (2 * w)⁻¹ • real u)‖ := by
    rw [norm, le_max_iff, le_div_iff₀ (by positivity)]
    exact h m
  have := sum_le_of_apart (s := {t ∈ s' \ s | finite (B.atom t) - finite u ∈ lattice (Fin n) M}) (p := p) (d := n + n) (0, (2 * w)⁻¹ • real u)
    (by simp [B.le]) one_pos fun t h t' h' ne => by
      simpa [p, smul_sub] using le (ap _ (sub_ne_zero.2 ne)) (by simpa using sub_mem (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2)
  rw [← Finset.sum_sdiff_eq_sub sub, ← Finset.sum_filter_of_ne (p := fun t => finite (B.atom t) - finite u ∈ lattice (Fin n) M)]
  · grw [← this, Finset.abs_sum_le_sum_abs, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun t h => ?_
    rw [Finset.mem_filter, Finset.mem_sdiff] at h
    have hl := le (far t h.1.2) h.2
    grw [H B r t hw sm sp _ (hk.trans hl) (norm t u)]
    generalize ‖p t - (0, (2 * w)⁻¹ • real u)‖ = l at hl
    have : exp ((r - τ) / c.z) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) c.z_nonneg)
    have pl : 0 < l := by linarith
    calc _ ≤ C * ((2 / (1 + l)) ^ (n + n + 2) * (exp ((r - τ) / c.z) / k)) := by
          rw [pow_succ]
          gcongr C * (?_ ^ _ * (_ / ?_))
          rw [div_le_div_iff₀ pl (by linarith)]
          nlinarith
      _ = _ := by rw [div_pow]; ring
  · intro t _
    contrapose
    exact fun m => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => by_contra fun z => m (by simpa using sm.mem z)))

variable (c) in
structure Steady (τ : ℝ) (u : Fin n → 𝔸) : Prop where
  mem_core : u ∈ c.core
  le : ∀ {w f} (M) [NeZero M] (r), IsBump w f → c.mass 1 r (gap f M u) ≤ π * n * exp ((τ - r) / c.z) ^ 2 * c.mass 1 r (bump f M 0)

theorem mass_gap_le [NeZero M] (h : IsBump w f) {P : ℝ} (l : P ≤ n * exp ((τ - r) / c.z) ^ 2)
    (H : 2 * exp (-π * P) * c.mass 1 r (bump f M 0) ≤ c.mass 1 r (bump f M (-u)) + c.mass 1 r (bump f M u)) :
    c.mass 1 r (gap f M u) ≤ π * n * exp ((τ - r) / c.z) ^ 2 * c.mass 1 r (bump f M 0) := by
  have := mass_bump_nonneg (c := c) (M := M) h 1 r 0
  rw [mass_bump_neg h] at H
  grw [gap_eq, map_sub, mul_assoc π, ← l]
  nlinarith [add_one_le_exp (-π * P)]

theorem Blurred.steady_atom (B : Blurred c) {t} (l : B.size τ t ≤ 1) : Steady c τ (B.atom t) := by
  refine ⟨B.mem_core t, fun {w f} M _ r h => mass_gap_le h (P := B.size r t ^ 2) ?_ ?_⟩
  · have := B.size_nonneg τ t
    grw [B.size_eq r τ, l, ← Nat.one_le_iff_ne_zero.2 c.dim_ne_zero]
    simp
  have S (t) := B.hasSum_translate r (bump f M 0) t
  simp only [← bump_add, add_zero] at S
  rw [← map_neg]
  refine hasSum_le (fun t' => ?_) ((B.hasSum r _).mul_left _) ((S _).add (S _))
  rw [Blurred.share, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (smear_nonneg (h.bump_nonneg 0) _)
  have e : B.size r (-t + t') ^ 2 + B.size r (t + t') ^ 2 = 2 * (B.size r t ^ 2 + B.size r t' ^ 2) := by
    simp only [Blurred.size, map_add, map_neg, mul_pow, norm_add_sq_real, norm_neg, inner_neg_left]
    ring
  have := convexOn_exp.2 (mem_univ (-π * B.size r (-t + t') ^ 2)) (mem_univ (-π * B.size r (t + t') ^ 2)) one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * (-π * B.size r (-t + t') ^ 2) + 1 / 2 * (-π * B.size r (t + t') ^ 2) = -π * B.size r t ^ 2 + -π * B.size r t' ^ 2 by
    linear_combination -π / 2 * e, exp_add] at this
  linarith

theorem Blurred.steady_axis (B : Blurred c) {v} (l : v ⬝ᵥ blur c τ *ᵥ v ≤ n) : Steady c τ (vec (.toLp 2 (blur c τ *ᵥ v)) 0) := by
  refine ⟨?_, fun {w f} M _ r h => ?_⟩
  · obtain ⟨j, b, h⟩ := c.exists_isBlurred B.z_pos
    rw [blur_of_blurred h, smul_mulVec, ← mulVec_smul]
    exact h.blur_mem_core _
  obtain ⟨ξ, e, l⟩ : ∃ ξ, blur c τ *ᵥ v = blur c r *ᵥ ξ ∧ ξ ⬝ᵥ blur c τ *ᵥ v ≤ n * exp ((τ - r) / c.z) ^ 2 :=
    ⟨exp ((τ - r) / c.z) ^ 2 • v, by rw [blur_eq_sq c τ r, smul_mulVec, mulVec_smul], by grw [smul_dotProduct, smul_eq_mul, l, mul_comm]⟩
  rw [e] at l ⊢
  refine mass_gap_le h l (hasSum_le (fun t => ?_) ((B.hasSum r _).mul_left _) ((B.hasSum r _).add (B.hasSum r _)))
  simp only [Blurred.share]
  rw [← mul_add, mul_left_comm]
  gcongr
  refine (gauss_parallelogram (blur_nonneg c r) (f := fun v => bump f M 0 (B.atom t + vec v 0)) (by fun_prop)
    (.intro (isCompact_closedBall (-real (B.atom t)) w) fun v m => by_contra fun z => m ?_) (fun _ => h.bump_nonneg ..) ξ).trans_eq ?_
  · simpa [dist_eq_norm, add_comm] using (h.lives M 0).near z
  · simp [smear, bump_apply, mulVec_neg, add_assoc, sub_eq_add_neg]

end Grand.Entry
