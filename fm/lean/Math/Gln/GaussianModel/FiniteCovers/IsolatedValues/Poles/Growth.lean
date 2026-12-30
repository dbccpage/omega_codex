import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Main
import Gln.GaussianModel.FiniteCovers.Rigidity.IsolationHypotheses
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter
variable {Z : Flow} {S : Setting Z} {C : ℝ}

theorem Setting.growth (one : 1 ≤ C) (h : ∀ᶠ p in cofinite, ∀ z, S.Λ.IsPower p z → ∀ χ : ℝ →ₗ[ℚ] ℝ, χ (S.f z) ≠ 0 → S.Matched C χ z) :
    ∀ᶠ p in cofinite, ∀ χ : ℝ →ₗ[ℚ] ℝ, ∃ K ≥ 0, ∀ z, S.Λ.IsPower p z → |χ (S.f z)| ≤ K * exp (2 * log C * Z.pos z) := by
  refine h.mono fun p k χ => ?_
  have l := log_nonneg one
  obtain ⟨K, K0, small⟩ := ((Set.Finite.biUnion (eventually_cofinite.1 h) fun q _ => (S.values q).finite_toSet).image (|χ ·|)).bddAbove.exists_ge 0
  have step (z) (m : χ (S.f z) ≠ 0 → S.Matched C χ z) (ih : ∀ q : Nat.Primes, log q ≤ Z.pos z - 1 / 2 → ∀ g ∈ S.values q, |χ g| ≤ K * exp (2 * log C * log q)) :
      |χ (S.f z)| ≤ K * exp (2 * log C * Z.pos z) := by
    by_cases e : χ (S.f z) = 0
    · rw [e, abs_zero]; positivity
    obtain ⟨T, w, m⟩ := m e
    obtain ⟨q, mem⟩ : T.Nonempty := Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) w).ne'
    obtain ⟨r, g, v, b⟩ := m q mem
    calc _ ≤ C * (K * exp (2 * log C * log q)) := b.trans (by gcongr; exact ih q (by linarith [r.1]) g v)
      _ = K * exp (2 * log C * (log q + 1 / 2)) := by
        rw [show 2 * log C * (log q + 1 / 2) = 2 * log C * log q + log C by ring, exp_add, exp_log (by positivity)]; ring
      _ ≤ _ := by gcongr; linarith [r.1]
  have all (n : ℕ) : ∀ q : Nat.Primes, log q ≤ n / 2 → ∀ g ∈ S.values q, |χ g| ≤ K * exp (2 * log C * log q) := by
    induction n with
    | zero => intro q b; exact absurd (log_prime_pos q) (by simpa using b)
    | succ n ih =>
      intro q b g v
      by_cases c : ∀ z, S.Λ.IsPower q z → ∀ χ : ℝ →ₗ[ℚ] ℝ, χ (S.f z) ≠ 0 → S.Matched C χ z
      · obtain ⟨-, y, e, rfl⟩ := S.mem_values.1 v
        rw [← pos_of_isConj e] at b ⊢
        exact step y (c y (Local.isPower_of_isConj e) χ) fun q' b' => ih q' (by push_cast at b; linarith)
      · have := log_prime_pos q
        exact (small _ ⟨g, mem_biUnion c v, rfl⟩).trans (le_mul_of_one_le_right K0 (one_le_exp (by positivity)))
  exact ⟨K, K0, fun z w => step z (k z w χ) fun q _ => all ⌈2 * log q⌉₊ q (by linarith [Nat.le_ceil (2 * log q)])⟩

theorem exists_typical_zero : ∃ C > 0, ∀ t : Nat.Primes → ℝ, 0 ≤ t → ∀ ξ ≥ 0, Typical C t ξ 0 := by
  obtain ⟨C, h⟩ := Zeros.mertens_primes
  have C0 : 0 ≤ C := (abs_nonneg _).trans (h 1 le_rfl)
  refine ⟨2 * C + 1, by positivity, fun t t0 ξ pos => ?_⟩
  have le : ⌊exp ξ⌋₊ ≤ ⌊exp (ξ + (2 * C + 1))⌋₊ := by gcongr; linarith
  refine ⟨(Finset.Ioc ⌊exp ξ⌋₊ ⌊exp (ξ + (2 * C + 1))⌋₊).subtype Nat.Prime, fun q m => ⟨?_, t0 q⟩, ?_⟩
  · have m := Finset.mem_Ioc.1 (Finset.mem_subtype.1 m)
    have q0 : (0 : ℝ) < q := mod_cast q.2.pos
    rw [Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le] at m
    have a := (lt_log_iff_exp_lt q0).2 m.1
    have b := (log_le_iff_le_exp q0).2 m.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (inv_le_one_of_one_le₀ (by linarith)).trans (le_of_le_of_eq ?_ (Finset.sum_subtype_eq_sum_filter fun n : ℕ => log n / n).symm)
    have a := (abs_le.1 (h (exp ξ) (one_le_exp pos))).2
    have b := (abs_le.1 (h (exp (ξ + (2 * C + 1))) (one_le_exp (by positivity)))).1
    rw [log_exp, Finset.sum_filter] at *
    linarith [Finset.sum_Ioc_consecutive (fun n : ℕ => if n.Prime then log n / n else 0) (Nat.zero_le _) le]

def Poles.conjForm (σ : ℂ →+* ℂ) (c : ℂ) : ℝ →ₗ[ℚ] ℝ :=
  AddMonoidHom.toRatLinearMap (.mk' (fun x : ℝ => (c * σ x).re) fun x y => by simp only [Complex.ofReal_add, map_add, mul_add, Complex.add_re])

theorem Poles.conjForm_apply (σ c) (x : ℝ) : conjForm σ c x = (c * σ x).re := rfl

theorem Setting.Matched.typical {σ : ℂ →+* ℂ} {z} (h : S.Matched C (Poles.conjForm σ (σ (S.f z))⁻¹) z) (pos : 0 < C)
    (cls : ∀ x y, IsConj x y → S.f x = S.f y) : Typical C (fun q => ‖σ (S.f (S.Λ.cls q))‖) (Z.pos z) (‖σ (S.f z)‖ / C) := by
  obtain ⟨T, w, h⟩ := h
  refine ⟨T, fun q m => ?_, w⟩
  obtain ⟨r, g, v, b⟩ := h q m
  refine ⟨abs_le.2 ⟨by linarith [r.2], by linarith [r.1]⟩, ?_⟩
  obtain ⟨-, y, c, rfl⟩ := S.mem_values.1 v
  by_cases e : σ (S.f z) = 0
  · simp only [e, norm_zero, zero_div, norm_nonneg]
  rw [Poles.conjForm_apply, Poles.conjForm_apply, inv_mul_cancel₀ e, Complex.one_re, abs_one] at b
  have := b.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) pos.le)
  rw [norm_mul, norm_inv, mul_left_comm, one_le_inv_mul₀ (norm_pos_iff.2 e), ← cls _ _ c] at this
  exact (div_le_iff₀' pos).2 this

theorem _root_.FiniteCoverTheory.NotIsolated.of_typical {t : Nat.Primes → ℕ → ℝ} (pos : 0 < C) (t0 : ∀ p r, 0 ≤ t p r)
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ r : ℕ, 0 < r → Typical C (t · 1) (r * log p) (t p r / C)) : NotIsolated C t := by
  refine ⟨pos, fun ε e => ?_, h.mono fun p k ε e => ?_⟩
  · filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (log p + 1)] with ξ k s m
    rw [Finset.eq_empty_of_forall_notMem (s := s) fun p mem => ?_]; exact e.le
    have := k p fun a => (m p mem).2 (by simpa using a 1 one_pos)
    linarith [(abs_le.1 (m p mem).1).1]
  · filter_upwards [eventually_gt_atTop 0, (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop e)).eventually_ge_atTop C] with r a b
    exact (k r a).mono pos le_rfl (div_le_div_of_nonneg_left (t0 p r) pos b)

end FiniteCoverTheory.Isolation
