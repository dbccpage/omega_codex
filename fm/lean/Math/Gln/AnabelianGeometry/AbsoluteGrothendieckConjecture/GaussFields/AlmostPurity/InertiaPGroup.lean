import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Classical

theorem af4_Use_thm : almostPurityTraceConsequence := by
  intro K N _ _ _ v n a b c hc ha hid H h1
  have hsum : ∑ i, a i * ∑ σ ∈ H, σ (b i) = c := by
    calc ∑ i, a i * ∑ σ ∈ H, σ (b i) = ∑ σ ∈ H, ∑ i, a i * σ (b i) := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ = ∑ σ ∈ H, if σ = 1 then c else 0 := Finset.sum_congr rfl (fun σ _ => hid σ)
      _ = c := by rw [Finset.sum_ite_eq' H 1]; simp [h1]
  by_contra hne
  simp only [not_exists, not_le] at hne
  have hct : v c ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  have hlt : v c < v (∑ i, a i * ∑ σ ∈ H, σ (b i)) := by
    refine AddValuation.map_lt_sum v hct fun i _ => ?_
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le (hne i) (le_add_of_nonneg_left (ha i))
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

theorem addValuation_natCast_nonneg {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (n : ℕ) :
    0 ≤ v (n : N) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact AddValuation.map_le_add v ih (by rw [AddValuation.map_one])

theorem addValuation_intCast_nonneg {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (n : ℤ) :
    0 ≤ v (n : N) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast addValuation_natCast_nonneg v m
  · push_cast
    rw [AddValuation.map_neg]
    exact addValuation_natCast_nonneg v m

theorem not_addValuation_pos_of_coprime {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (p l : ℕ)
    (hp : 0 < v (p : N)) (hcop : Nat.Coprime l p) : ¬ 0 < v (l : N) := by
  intro hl
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 : ((s : N) * l + (t : N) * p) = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : N)) hst
  have : (0 : WithTop ℝ) < v ((s : N) * l + (t : N) * p) := by
    refine lt_of_lt_of_le ?_ (AddValuation.map_add v _ _)
    refine lt_min ?_ ?_
    · rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hl (le_add_of_nonneg_left (addValuation_intCast_nonneg v s))
    · rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hp (le_add_of_nonneg_left (addValuation_intCast_nonneg v t))
  rw [h1, AddValuation.map_one] at this
  exact lt_irrefl _ this

theorem inertiaIsPGroup_holds : inertiaIsPGroup := by
  intro K N _ _ _ p hp v C hCK hval hp0 σ hfin hvσ hin
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos_iff.mpr hfin).ne'
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.out.ne_one
  by_cases hm : m = 1
  · exact ⟨e, by rw [hnm, hm, mul_one]⟩
  exfalso
  obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd hm
  have hlp : Nat.Coprime l p := by
    rw [Nat.coprime_primes hl hp.out]
    rintro rfl
    exact hpm hlm
  have hld : l ∣ orderOf σ := hnm ▸ Dvd.dvd.mul_left hlm _
  set τ := σ ^ (orderOf σ / l) with hτ
  have hτo : orderOf τ = l := orderOf_pow_orderOf_div hn0 hld
  have hvpow : ∀ k : ℕ, ∀ x, v ((σ ^ k) x) = v x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, AlgEquiv.mul_apply, ih, hvσ]
  have hinpow : ∀ k : ℕ, ∀ w, 0 ≤ v w → 0 < v ((σ ^ k) w - w) := by
    intro k
    induction k with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw
      rw [pow_succ, AlgEquiv.mul_apply]
      have h1 := ih (σ w) (by rw [hvσ]; exact hw)
      have h2 := hin w hw
      have : (σ ^ k) (σ w) - w = ((σ ^ k) (σ w) - σ w) + (σ w - w) := by ring
      rw [this]
      exact lt_of_lt_of_le (lt_min h1 h2) (AddValuation.map_add v _ _)
  have hvτ : ∀ j : ℕ, ∀ x, v ((τ ^ j) x) = v x := by
    intro j x; rw [hτ, ← pow_mul]; exact hvpow _ x
  have hinτ : ∀ j : ℕ, ∀ w, 0 ≤ v w → 0 < v ((τ ^ j) w - w) := by
    intro j w hw; rw [hτ, ← pow_mul]; exact hinpow _ w hw
  have hτ1 : τ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hτo
    exact hl.one_lt.ne' hτo.symm
  obtain ⟨u, hu⟩ : ∃ u, τ u ≠ u := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hτ1 (AlgEquiv.ext h)
  set w0 := τ u - u with hw0
  have hw0ne : w0 ≠ 0 := sub_ne_zero.mpr hu
  have hsum0 : ∑ i ∈ Finset.range l, (τ ^ i) w0 = 0 := by
    have : ∀ i, (τ ^ i) w0 = (τ ^ (i + 1)) u - (τ ^ i) u := by
      intro i; rw [hw0, map_sub, pow_succ, AlgEquiv.mul_apply]
    simp only [this]
    rw [Finset.sum_range_sub (fun i => (τ ^ i) u), ← hτo, pow_orderOf_eq_one]
    simp
  obtain ⟨c, hcC, hvc⟩ := hval w0 hw0ne
  obtain ⟨k, hk⟩ := hCK hcC
  have hc0 : c ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hvc
    exact hw0ne ((AddValuation.top_iff v).mp hvc.symm)
  have hfix : ∀ i : ℕ, (τ ^ i) c⁻¹ = c⁻¹ := by
    intro i; rw [map_inv₀, ← hk, AlgEquiv.commutes]
  set w := w0 * c⁻¹ with hw
  have hvw : v w = 0 := by
    have hwc : w * c = w0 := by rw [hw, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    have e1 : v w + v c = v c := by rw [← AddValuation.map_mul, hwc, hvc]
    have hwne : w ≠ 0 := by rw [hw]; exact mul_ne_zero hw0ne (inv_ne_zero hc0)
    have h1 : v w ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
    have h2 : v c ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
    revert e1
    lift v w to ℝ using h1 with r
    lift v c to ℝ using h2 with s
    intro e1
    have : r + s = s := by exact_mod_cast e1
    have : r = 0 := by linarith
    rw [this]; rfl
  have hsum : ∑ i ∈ Finset.range l, (τ ^ i) w = 0 := by
    simp only [hw, map_mul, hfix, ← Finset.sum_mul, hsum0, zero_mul]
  have hsplit : (l : N) * w = - ∑ i ∈ Finset.range l, ((τ ^ i) w - w) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hpos : 0 < v ((l : N) * w) := by
    rw [hsplit, AddValuation.map_neg]
    exact AddValuation.map_lt_sum v (by simp) fun i _ => hinτ i w (le_of_eq hvw.symm)
  rw [AddValuation.map_mul, hvw, add_zero] at hpos
  exact not_addValuation_pos_of_coprime v p l hp0 hlp hpos

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
