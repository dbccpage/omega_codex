import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem padicAlgCl_norm_prime_lt_one₂ : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h]; exact Padic.norm_p_lt_one

theorem padicAlgCl_norm_natCast_eq_one {n : ℕ} (hn : ¬ p ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  have h := PadicAlgCl.norm_extends p (n : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hn

theorem exists_add_one_pow_prime_eq_of_norm_le_one {u : PadicAlgCl p} (hu : ‖u‖ ≤ 1) :
    ∃ r : PadicAlgCl p, ‖r‖ ≤ 1 ∧ (u + 1) ^ p = u ^ p + 1 + p * u * r := by
  let O := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer
  have hO : ∀ x : PadicAlgCl p, x ∈ O ↔ ‖x‖ ≤ 1 := fun x => by
    rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def]; rfl
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (⟨u, (hO u).2 hu⟩ : O) 1
  refine ⟨r, (hO r).1 r.2, ?_⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem norm_eq_one_of_norm_sub_one_lt_one₆ {w : PadicAlgCl p} (h : ‖w - 1‖ < 1) : ‖w‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := w - 1) (y := 1)
    (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
  exact this

theorem padicAlgCl_norm_sub_le_max {x y : PadicAlgCl p} : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_sub_one_lt_one_of_pow_prime₂ {w : PadicAlgCl p} (h : ‖w ^ p - 1‖ < 1) : ‖w - 1‖ < 1 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 : ‖w‖ = 1 := by
    have := norm_eq_one_of_norm_sub_one_lt_one₆ h
    rw [norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp).1 this
  have hu : ‖w - 1‖ ≤ 1 := by simpa [h1] using padicAlgCl_norm_sub_le_max (x := w) (y := 1)
  obtain ⟨r, hr, e⟩ := exists_add_one_pow_prime_eq_of_norm_le_one hu
  rw [sub_add_cancel] at e
  have e2 : (w - 1) ^ p = (w ^ p - 1) - p * (w - 1) * r := by rw [e]; ring
  have h3 : ‖(p : PadicAlgCl p) * (w - 1) * r‖ < 1 := by
    rw [norm_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
      (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) padicAlgCl_norm_prime_lt_one₂ hu) hr
  have h4 : ‖w - 1‖ ^ p < 1 := by
    rw [← norm_pow, e2]; exact padicAlgCl_norm_sub_le_max.trans_lt (max_lt h h3)
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp).1 h4

theorem norm_sub_one_lt_one_of_pow_prime_pow₅ (m : ℕ) : ∀ {w : PadicAlgCl p}, ‖w ^ p ^ m - 1‖ < 1 → ‖w - 1‖ < 1 := by
  induction m with
  | zero => intro w h; simpa using h
  | succ m ih => intro w h; rw [pow_succ, pow_mul] at h; exact ih (norm_sub_one_lt_one_of_pow_prime₂ h)

theorem norm_pow_prime_sub_one_le_mul {w : PadicAlgCl p} {ρ : ℝ} (hρ : ρ ≤ 1) (hp : ‖(p : PadicAlgCl p)‖ ≤ ρ)
    (h : ‖w - 1‖ ≤ ρ) : ‖w ^ p - 1‖ ≤ ρ * ‖w - 1‖ := by
  obtain ⟨r, hr, e⟩ := exists_add_one_pow_prime_eq_of_norm_le_one (h.trans hρ)
  rw [sub_add_cancel] at e
  have e2 : w ^ p - 1 = (w - 1) ^ p + p * (w - 1) * r := by rw [e]; ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_pow]
    calc ‖w - 1‖ ^ p ≤ ‖w - 1‖ ^ 2 :=
          pow_le_pow_of_le_one (norm_nonneg _) (h.trans hρ) (Fact.out : p.Prime).two_le
      _ ≤ ρ * ‖w - 1‖ := by rw [sq]; gcongr
  · rw [norm_mul, norm_mul]
    calc _ ≤ ρ * ‖w - 1‖ * 1 := by
          gcongr
          exact mul_nonneg ((norm_nonneg _).trans hp) (norm_nonneg _)
      _ = _ := mul_one _

theorem norm_pow_prime_pow_sub_one_le_pow {w : PadicAlgCl p} {ρ : ℝ} (hρ : ρ ≤ 1) (hp : ‖(p : PadicAlgCl p)‖ ≤ ρ)
    (h : ‖w - 1‖ ≤ ρ) (m : ℕ) : ‖w ^ p ^ m - 1‖ ≤ ρ ^ (m + 1) := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans hp
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ p, pow_mul]
    refine (norm_pow_prime_sub_one_le_mul hρ hp (ih.trans (pow_le_of_le_one h0 hρ m.succ_ne_zero))).trans ?_
    rw [pow_succ' ρ (m + 1)]; gcongr

theorem isCompact_unitBall_finite_extension (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsCompact {x : PadicAlgCl p | x ∈ L ∧ ‖x‖ ≤ 1} := by
  have : FiniteDimensional ℚ_[p] L.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[p] L)
  have : ProperSpace L.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have := (isCompact_closedBall (0 : L.toSubmodule) 1).image continuous_subtype_val
  convert this using 1
  ext x
  simp [and_comm]

theorem disc_base (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ρ := by
  have hc := (isCompact_unitBall_finite_extension L).inter_right (IsUltrametricDist.isClosed_ball (0 : PadicAlgCl p) 1)
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  refine ⟨‖x‖, by simpa using hx.2, fun y hy h1 => hm (a := y) ⟨⟨hy, h1.le⟩, by simpa using h1⟩⟩

theorem exists_norm_pow_sub_one_lt_one₃ {x : PadicAlgCl p} (hx : ‖x‖ = 1) : ∃ N : ℕ, N ≠ 0 ∧ ‖x ^ N - 1‖ < 1 := by
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  obtain ⟨y, -, φ, hφ, ht⟩ := (isCompact_unitBall_finite_extension ℚ_[p]⟮x⟯).tendsto_subseq (x := fun n => x ^ n)
    (fun n => ⟨pow_mem (mem_adjoin_simple_self _ x) n, by simp [hx]⟩)
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 ht.cauchySeq 1 one_pos
  have h := hn (n + 1) (Nat.le_succ n)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self n))
  refine ⟨k + 1, k.succ_ne_zero, ?_⟩
  simp only [Function.comp, dist_eq_norm] at h
  rw [show φ (n + 1) = φ n + (k + 1) from hk, pow_add, ← mul_sub_one, norm_mul, norm_pow, hx] at h
  simpa using h

theorem exists_teichmuller_rootOfUnity_near {x : PadicAlgCl p} (hx : ‖x‖ = 1) :
    ∃ (N : ℕ) (ω : PadicAlgCl p), ¬ p ∣ N ∧ ω ^ N = 1 ∧ ‖x - ω‖ < 1 := by
  obtain ⟨M, hM, h⟩ := exists_norm_pow_sub_one_lt_one₃ hx
  obtain ⟨k, N, hN, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM p (Fact.out : p.Prime).ne_one
  rw [mul_comm, pow_mul] at h
  have h := norm_sub_one_lt_one_of_pow_prime_pow₅ k h
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  have e := congrArg (Polynomial.eval x) (Polynomial.X_pow_sub_one_eq_prod (Nat.pos_of_ne_zero hN0) hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at e
  rw [e, norm_prod] at h
  by_contra hc
  push Not at hc
  refine absurd h (not_lt.2 (Finset.one_le_prod₀ fun ω hω => hc N ω hN ?_))
  exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hN0) 1).1 hω

theorem norm_algHom_eq_norm_algHom {K : Type} [Field K] [Algebra ℚ_[p] K] (f g : K →ₐ[ℚ_[p]] PadicAlgCl p) (x : K) :
    ‖f x‖ = ‖g x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralNorm,
    minpoly.algHom_eq f f.injective, minpoly.algHom_eq g g.injective]

theorem norm_algEquiv_apply_padicAlgCl {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ :=
  norm_algHom_eq_norm_algHom ((σ : PadicAlgCl p →ₐ[L] PadicAlgCl p).restrictScalars ℚ_[p]) (AlgHom.id _ _) x

end ProPGrothendieck.AbsoluteGenusZero
