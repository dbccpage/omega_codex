import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.TopLevel
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.TopBox
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.WindowWeight
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Main

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Plane.Band Entropy Real Cost Cost.Tests

theorem eventually_log_le (K : ℝ) (A : ℕ) : ∀ᶠ m : ℕ in atTop, K * log m ^ A ≤ m :=
  (tendsto_natCast_atTop_atTop.eventually (((isLittleO_pow_log_id_atTop (n := A)).const_mul_left K).bound one_pos)).mono fun _ h =>
    (le_abs_self _).trans (h.trans_eq (by simp))

theorem eventually_le_log (K : ℝ) : ∀ᶠ m : ℕ in atTop, K ≤ log m := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

section
variable {X α : Type} [Fintype X] {a t : ℕ} {hi : X → α} {v m : ℝ} (p : 0 ≤ m)
include p

theorem unitOf_le' (h : v ≤ (Fintype.card (Coord a) * t + given id hi) * m ^ 2) : unitOf a t hi * √v ≤ m :=
  inv_mul_le_of_le_mul₀ (sqrt_nonneg _) p (by grw [h, sqrt_mul' _ (sq_nonneg m), sqrt_sq p])

theorem unitOf_le (h : v ≤ t * m ^ 2) : unitOf a t hi * √v ≤ m := unitOf_le' p (by grw [← le_entropy, h])

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (G : Gauss P.c.C) (T : Target P) (a : ℕ)

theorem eventually_sized : ∀ᶠ ξ in atTop, (window ξ).Nonempty ∧ Sized T a (window ξ) (2 * ξ) (exp (ξ / 2)) (50 * exp (1 / 2) ^ (2 * a)) := by
  filter_upwards [Generic.eventually_weight T, Generic.eventually_large T, eventually_ge_atTop 2] with ξ w large two
  refine ⟨Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (by simp) w.1).ne', fun q m => ?_⟩
  have ⟨one, near⟩ := mem_window.1 m
  filter_upwards [(large q (mem_around.2 ⟨one, by linarith⟩)).ae] with v ⟨h, g, e⟩
  have h := h.2 one; have near := abs_lt.1 near
  have n : ‖(g : ℂ)‖ ^ 2 = exp (log q) := by rw [← e, T.norm h, Flow.exp, P.pos_θ]
  have r : ‖(g / exp (ξ / 2) : ℂ)‖ = exp (log q / 2 - ξ / 2) := by
    rw [norm_div, Complex.norm_of_nonneg (exp_pos _).le, exp_sub, exp_half (log q), ← n, sqrt_sq (_root_.norm_nonneg _)]
  have le {ζ : ℂ} (l : ‖ζ‖ ≤ exp (1 / 2)) : ‖(monom ζ : Arr a)‖ ≤ 50 * exp (1 / 2) ^ (2 * a) / 50 := (norm_monom_le l (by simp)).trans_eq (by ring)
  refine ⟨g, ⟨norm_pos_iff.1 (r ▸ exp_pos _), le (r.trans_le (exp_le_exp.2 (by linarith))), le (by rw [norm_inv, r, ← exp_neg, exp_le_exp]; linarith)⟩,
    by rw [← Complex.sq_norm, n, exp_log (Nat.cast_pos.2 q.2.pos)], fun z p => ?_⟩
  have p := Cost.Tests.mem_zone p le_rfl
  have mem := mul_mem p.1 (inv_mem h)
  refine ⟨⟨mem, by rw [Z.pos_mul, Z.pos_inv, P.pos_θ, abs_le]; constructor <;> linarith [abs_le.1 p.2]⟩, ?_⟩
  have := T.mul (P.θ (q, v)) mem
  rw [inv_mul_cancel_right] at this
  rw [this, ← e, mul_inv, inv_mul_cancel_right₀ (chi_ne h)]

variable [Linear Z] [P.HasInfinity] [Fact (G.sites ⊆ P.sitesᶜ)]

variable {G} in
theorem cellwiseNegFlag_mul {Ω α : Type} (B : P.Band) (M : Model G Ω) {σ ν : ℝ} (p : 0 ≤ σ) (q : 0 ≤ ν) {k : Z → Ω → α} (h : Stepwise k) :
    cellwiseNegFlag B M (σ * ν) k = σ • cellwiseNegFlag B M ν k := by
  simp only [cellwiseNegFlag, ← GaussianFoundations.Flag.smul_smul _ p q]; exact B.fibred.cellFlag_smul (cellIn_neg M ν h) σ

theorem exists_lower {δ : ℝ} (p : δ ∈ Ioc 0 (1 / 2)) : ∃ c, ∀ᶠ t : ℕ in atTop, ∀ (N) [NeZero N] {ν : ℝ}, 0 ≤ ν → ν * √(2 * t) ≤ 2 →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (l : Lens Ω (Fin (2 ^ t) × Reg a (2 ^ (100 * t)))), ∀ M : Model G Ω, ∃ Y : T.B.BandFlag,
      Ladder N word M l ν c (2 * (100 * t : ℕ) ^ 2) (2 * δ) (2 * (2 ^ t)⁻¹) Y ∧ ‖Y‖ ≤ 8 := by
  obtain ⟨C, top⟩ := (climbs G T a).choose_spec.top
  use 2 * δ⁻¹ ^ C
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_log_le (100 * δ⁻¹ ^ C) 1), eventually_ge_atTop 1] with t l t1 N _ ν ν0 νt
  obtain ⟨s, s1, s2, h⟩ := top δ p (100 * t) (2 * t) (by omega) (by have := l (100 * t) (by omega); push_cast at this ⊢; linarith [t.cast_nonneg (α := ℝ)])
    (by omega)
  have ts : t ≤ s := (Nat.cast_le (α := ℝ)).1 (by grw [← s2, p.2]; push_cast; linarith)
  obtain ⟨σ, σ0, σ2, rfl⟩ : ∃ σ, 0 ≤ σ ∧ σ ≤ 2 ∧ σ * unit Unit s = ν :=
    ⟨ν * √s, by positivity, by grw [s1]; exact_mod_cast νt, by
      rw [Cost.Tests.unit, Fintype.card_unit, Nat.cast_one, one_mul, mul_inv_cancel_right₀ (sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne']⟩
  have card : logb 2 (Fintype.card (Fin (2 ^ t))) ≤ Fintype.card Unit * s := by simpa [logb_pow]
  obtain ⟨Ω, _, _, l, h⟩ := h N (u := word) (fun x _ => x.2.trans_le (Nat.pow_le_pow_right two_pos ts)) card
  refine ⟨Ω, ‹_›, ‹_›, l, fun M => ?_⟩
  obtain ⟨Y, u, ch, sz, ⟨d, sd, shift, near⟩, v, sv, kn, er⟩ := h M
  have := p.1
  refine ⟨σ • Y, ⟨u.smul σ, (ch.smul σ0).mono (by gcongr), (sz.smul σ0).mono (by gcongr), ⟨d, sd, shift, ?_⟩, v, sv, (kn.smul σ0).mono (by gcongr; simp), er⟩, ?_⟩
  · rw [cellwiseNegFlag_mul _ _ σ0 (unit_nonneg _) (sd.comp goal), d2_smul _ _ σ0]; exact mul_le_mul σ2 near (d2_nonneg ..) two_pos.le
  have := (d2_triangle _ _ 0).trans (add_le_add near le_rfl)
  rw [cellwiseNegFlag_goal _ _ _ sd] at this
  simp only [d2_zero, norm_gate_smul] at this
  grw [GaussianFoundations.Flag.norm_smul _ σ0, this, (size_words T.B (M.restrict l) card).norm_le, p.2]; linarith

variable {a} in
set_option maxHeartbeats 800000 in
theorem crown (a1 : 1 ≤ a) : ∃ κ : ℕ, ∀ A : ℕ, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∃ c ≥ 1, ∀ᶠ m : ℕ in atTop, ∀ {ξ : ℝ} {t e : ℕ}, κ * log m ≤ ξ → exp ξ ^ a = e →
    e ≤ 2 ^ t → t ≤ log m ^ A → ∀ (N) [NeZero N] {X α : Type} [Fintype X] [Nonempty X] (hi : X → α), (window ξ).Nonempty ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (l : Lens Ω (Core X a (2 ^ t) (2 ^ (2 * m)) (2 ^ (100 * t)))) (d : _), ∀ M : Model G Ω, ∃ (Y : T.B.BandFlag) (d₀ : _),
        TopRungConclusion N (window ξ) d₀ d hi M l (unitOf a t hi) c (515 * (2 * δ)) ((m : ℝ) ^ 5)⁻¹ (((m : ℝ) ^ 36) ^ 3) (50 * exp (1 / 2) ^ (2 * a)) Y := by
  obtain ⟨κ, top⟩ := exists_top G T a
  obtain ⟨C, rounds⟩ := exists_rounds T a 1
  obtain ⟨J, hJ⟩ : ∃ J, J = κ + T.reach + 2000 := ⟨_, rfl⟩
  refine ⟨36 * J, fun A δ p => ?_⟩
  have δp := p.1
  obtain ⟨c, top⟩ := top A (2 * δ) (by positivity)
  obtain ⟨c₀, lower⟩ := exists_lower G T a p
  obtain ⟨c₁, l₁, l₂, l₃⟩ : ∃ c₁, c ≤ c₁ ∧ c₀ ≤ c₁ ∧ 8 ≤ c₁ := ⟨max c (max c₀ 8), by simp⟩
  have sized := eventually_sized T a
  set K := 50 * exp (1 / 2) ^ (2 * a)
  have lim (k : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) ^ (k + 1)) atTop atTop := (tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop
  obtain ⟨ξ₀, sized⟩ := eventually_atTop.1 sized
  obtain ⟨t₀, lower⟩ := eventually_atTop.1 lower
  refine ⟨2 * c₁ + 6, by linarith, ?_⟩
  filter_upwards [(lim 1).eventually (Tests.step G T), (lim 35).eventually (top.and (T.eventually_scale.and T.eventually_primes)), eventually_log_le 200 A,
    eventually_le_log ξ₀, eventually_le_log t₀, eventually_le_log K, eventually_le_log C, eventually_le_log c₁,
    eventually_le_log (50000000 * Fintype.card (Coord a)), eventually_le_log (9 * cr a (K ^ 2) / (2 * δ) ^ 2)]
    with m step ⟨top, sc, pr⟩ tm h₁ h₂ h₃ h₄ h₅ h₆ h₇ ξ t e mξ ξe et tA N _ X α _ _ hi
  have l0 := log_natCast_nonneg m
  have below (k : ℕ) (l : k ≤ J) : k * log (m ^ 36) ≤ ξ := by grw [log_pow, l, ← mξ]; push_cast; linarith
  have lξ : log m ≤ ξ := by have := below 1 (by omega); rw [log_pow] at this; push_cast at this; linarith
  have ξW : exp ξ ^ a ≤ 2 ^ t := by rw [ξe]; exact_mod_cast et
  have ξW' := (le_self_pow₀ (one_le_exp (l0.trans lξ)) (by omega)).trans ξW
  have ξt : ξ ≤ t := exp_le_exp.1 (ξW'.trans (by rw [← exp_one_pow]; gcongr; linarith [add_one_le_exp 1]))
  have tm : 200 * (t : ℝ) ≤ m := by linarith
  have tm' : 200 * t ≤ m := by exact_mod_cast tm
  have m1 : (1 : ℝ) ≤ m := by linarith
  have tW : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast t.lt_two_pow_self.le
  have W8 : (8 : ℝ) ≤ 2 ^ t := by linarith
  have pow (k : ℕ) (l : k ≤ J) : ((m : ℝ) ^ 36) ^ k ≤ exp ξ := by rw [← log_le_iff_le_exp (by positivity), log_pow]; exact below k l
  have two {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have QE {K} (l : K ≤ (2 : ℝ) ^ t) : 4 * (50 * (2 ^ t) ^ 8 : ℕ) * K ≤ (2 ^ (100 * t) : ℕ) := by
    grw [l]; push_cast; rw [pow_mul']; field_simp; grw [← W8]; norm_num
  obtain ⟨B, fine, rounds⟩ := rounds (2 * m) (by exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * m))
  have Rn : 2 * ξ ≤ (2 * m : ℕ) := by push_cast; linarith
  have g : Grid T a (2 ^ (2 * m)) (50 * (2 ^ t) ^ 8) (2 * ξ) (m ^ 2) := ⟨B, fine.mono Rn (by grw [(by linarith : (C : ℝ) ≤ m / 2)]; push_cast; linarith),
    fun z h => by simpa using rounds z ⟨h.1, h.2.trans Rn⟩, by linarith, by push_cast; grw [← ξW, two_mul ξ, exp_add]; exact le_of_eq (by ring),
    le_trans (by have := QE (K := 1) (by linarith); rw [mul_one] at this; exact_mod_cast this) (two (by omega : 100 * t ≤ 2 * m))⟩
  obtain ⟨d, -, shift⟩ := (exists_shift T a).choose_spec (2 * m) (by exact_mod_cast (by linarith : (2 : ℝ) ≤ 2 * m)) (u := word (W := 2 ^ t))
    fun s _ => s.2.trans_le (two (by omega))
  have ν0 : 0 ≤ unitOf a t hi := inv_nonneg.2 (sqrt_nonneg _)
  obtain ⟨Ω, _, _, l₀, lower⟩ := lower t (by exact_mod_cast (by linarith : (t₀ : ℝ) ≤ t)) N ν0 (unitOf_le two_pos.le (by linarith))
  obtain ⟨ne, sized⟩ := sized ξ (by linarith)
  have lW : logb 2 (2 ^ t : ℕ) = t := by simp [logb_pow]
  obtain ⟨Ω, _, _, l, h⟩ := step (m ^ 36) (le_of_eq (by ring)) sc ((m : ℝ) ^ 5)⁻¹ (by positivity) g (c := c₁) (hi := hi)
    (fun M => (lower M).imp fun _ h => ⟨h.1.mono l₂ le_rfl le_rfl (by
      have x2 : 2 ≤ (m : ℝ) ^ 36 := sc.two_le
      grw [← ξW', ← pow 112 (by omega)]; generalize (m : ℝ) ^ 36 = x at x2; field_simp; exact x2), h.2.trans l₃⟩)
    (fun M => (top (below κ (by omega)) ξt ξW (tA.trans (by gcongr; exact le_self_pow₀ m1 (by simp))) (by omega : 100 * t ≤ 2 * m)
      (by push_cast; field_simp; grw [← (by linarith : (2 : ℝ) ≤ m)]; norm_num) hi M).imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1.mono l₁, h.2.2.1.mono l₁, h.2.2.2⟩)
    (fun z n => ⟨shift z n, mild_target T a n⟩) ne sized (one_le_exp (by linarith)) (by rwa [sq, ← exp_add, add_halves])
    (fun p h => (pr p h).trans ((pow _ (by omega)).trans (exp_le_exp.2 (by linarith)))) et (two (by omega)) (two (by omega)) (QE (by linarith))
    (by grw [← tm]; push_cast; nlinarith only [l₃, h₅, lξ, ξt]) ⟨ν0, by simpa using unitOf_le (v := 1) zero_le_one (by linarith : 1 ≤ t * (1 : ℝ) ^ 2)⟩
    (unitOf_le (by positivity) ((div_le_iff₀ (by positivity)).1 (by linarith)))
    (unitOf_le' two_pos.le (by
      have := logb_le_logb_of_le one_lt_two (ξe ▸ by positivity) ((Nat.cast_le (α := ℝ)).2 et)
      rw [lW] at this ⊢; linarith [le_entropy a t hi, given_nonneg id hi]))
    (by
      have x := (pow (1000 * 2) (by omega)).trans ξW'
      rw [pow_mul] at x; rw [inv_pow]
      have p : 0 < ((m : ℝ) ^ 36) ^ 1000 := by positivity
      generalize ((m : ℝ) ^ 36) ^ 1000 = y at x p
      rw [← le_div_iff₀' two_pos]; refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : ((2 : ℝ) ^ t) ^ 26 ≤ √(2 ^ (2 * m) : ℕ) := le_sqrt_of_sq_le (by rw [← pow_mul, ← pow_mul]; exact_mod_cast two (by omega))
      grw [← this, div_pow, inv_pow, x, (by linarith : (Fintype.card (Coord a) : ℝ) ≤ 2 ^ t / 50000000)]
      push_cast; field_simp; norm_num)
  exact ⟨ne, Ω, ‹_›, ‹_›, l, d, h⟩

end FiniteCoverTheory.Generic.Tests
