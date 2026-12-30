import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximation
import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

set_option autoImplicit false

open Filter NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

variable {p : ℕ} [Fact p.Prime]

theorem IsFree.free {σ : Type} {t : σ → ℂ_[p]} {s ρ : ℕ} (h : IsFree t s ρ) (i : σ) :
    MumfordTateTateForms.LG.Free (t i) s ρ := by
  classical
  intro P P0 deg co
  have eq : P.toMvPolynomial i =
      ∑ k ∈ Finset.range (s + 1), MvPolynomial.monomial (Finsupp.single i k) (P.coeff k) := by
    rw [Polynomial.toMvPolynomial, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le deg)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have size : SizeLE s (P.toMvPolynomial i) := by
    rw [eq]
    refine ⟨MvPolynomial.totalDegree_finsetSum_le fun k hk =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_, fun μ => ?_⟩
    · simpa [Nat.lt_succ_iff] using hk
    · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases e : ∃ k, Finsupp.single i k = μ
      · obtain ⟨k, rfl⟩ := e
        simp only [(Finsupp.single_injective i).eq_iff, Finset.sum_ite_eq']
        split_ifs
        exacts [co k, by simp]
      · simp [not_exists.1 e]
  simpa using h _ ((map_ne_zero_iff _ (Polynomial.toMvPolynomial_injective i)).2 P0) size

theorem Approximation.transcendental_of_mem_free {n : ℕ} {x : Fin n → ℂ_[p]}
    (P : Approximation x) {i : Fin n} (hi : i ∈ P.free) : Transcendental ℚ (x i) := by
  intro alg
  obtain ⟨F, F0, root⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ_[p]).2 alg
  obtain ⟨j, free, deg, co⟩ := (P.isFree.and ((P.tendsto_scale.eventually_ge_atTop F.natDegree).and
    (P.tendsto_scale.eventually_ge_atTop (F.support.sup fun k => (F.coeff k).natAbs)))).exists
  have le := free.free ⟨i, hi⟩ F F0 deg fun k => by
    by_cases hk : k ∈ F.support
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast ((Finset.le_sup (f := fun k => (F.coeff k).natAbs) hk).trans co).trans
        Nat.lt_two_pow_self.le
    · simp [Polynomial.notMem_support_iff.1 hk]
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [root, norm_zero] at le
  exact le.not_gt (by positivity)

theorem exists_parameters (primes : MumfordTateTateForms.LG.DegreeOnePlacePrimes) (K : Type) [Field K] [NumberField K]
    {F : Filter ℕ} {s : ℕ → ℕ} (hs : Tendsto s F atTop) {D b : ℕ} (D0 : 0 < D) (b0 : 0 < b) :
    ∃ Q κ r : ℕ → ℕ, Tendsto κ F atTop ∧ (∀ j, 0 < r j) ∧
      (∀ᶠ j in F, κ j ^ D ≤ s j ∧ s j ≤ κ j ^ (2 * D) ∧ r j = κ j ^ b ∧ r j ^ 6 ≤ Q j ∧
        Q j ≤ κ j ^ (12 * b)) ∧
      ∃ u > (0 : ℝ), ∀ᶠ j in F, u * Q j / Real.log (Q j) ≤
        Set.ncard {q ∈ Set.Icc (Q j) (2 * Q j) | q.Prime ∧ Nonempty (𝓞 K →+* ZMod q)} := by
  obtain ⟨u, u0, hu⟩ := primes K
  obtain ⟨Q, hQ⟩ := hu.choice
  obtain ⟨κ, lo, hi⟩ : ∃ κ : ℕ → ℕ, (∀ j, κ j ^ D ≤ s j) ∧ ∀ j, s j < (κ j + 1) ^ D :=
    ⟨fun j => Nat.nthRoot D (s j), fun _ => Nat.pow_nthRoot_le (.inl D0.ne'),
      fun _ => Nat.lt_pow_nthRoot_add_one D0.ne' _⟩
  have top : Tendsto κ F atTop := tendsto_atTop.2 fun M =>
    (hs.eventually_ge_atTop (M ^ D)).mono fun j h =>
      Nat.lt_succ_iff.1 (lt_of_pow_lt_pow_left₀ D (Nat.zero_le _) (h.trans_lt (hi j)))
  have top' : Tendsto (fun j => (κ j ^ b) ^ 6) F atTop :=
    (tendsto_pow_atTop (by norm_num)).comp ((tendsto_pow_atTop b0.ne').comp top)
  refine ⟨fun j => Q ((κ j ^ b) ^ 6), κ, fun j => max 1 (κ j ^ b), top,
    fun j => lt_max_of_lt_left one_pos, ?_, u, u0, (top'.eventually hQ).mono fun j h => h.2⟩
  filter_upwards [top'.eventually hQ, top.eventually_ge_atTop 2] with j h two
  rw [max_eq_right (Nat.one_le_pow _ _ (by omega))]
  refine ⟨lo j, (hi j).le.trans ?_, rfl, h.1.1, h.1.2.trans_eq (by ring)⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem error_le_entropy {M C y k s : ℝ} (M0 : 0 < M) (k0 : 0 < k) (hk : 16 * M * (C * y) ≤ k)
    (hs : 1 ≤ 2 * M * s) : 0 < k * s ∧ 4 * √(C * y + 1 / (16 * M) * k) ^ 2 ≤ k * s := by
  have s0 : 0 < s := pos_of_mul_pos_right (one_pos.trans_le hs) (by positivity)
  refine ⟨by positivity, ?_⟩
  have a : C * y ≤ 1 / (16 * M) * k := by
    rwa [one_div, le_inv_mul_iff₀ (by positivity)]
  have b : 1 / (16 * M) * k ≤ k * s / 8 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have : √(C * y + 1 / (16 * M) * k) ^ 2 ≤ k * s / 4 := by
    rw [Real.sq_sqrt']
    exact max_le (by linarith) (by positivity)
  linarith

end MainClauses.AnabelianReciprocity.ProP.Bound
