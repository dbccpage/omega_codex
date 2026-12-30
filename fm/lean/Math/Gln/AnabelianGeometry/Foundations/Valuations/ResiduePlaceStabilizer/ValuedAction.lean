import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ResidueActionValuation

variable {R K G : Type} [CommRing R] [Field K] [Group G]
  (ρ : G →* RingAut R) (red : R →+* K) (y : ValuationSubring K)

theorem mulApply (g h : G) (r : R) : ρ (g * h) r = ρ g (ρ h r) := by
  rw [map_mul]; rfl

theorem oneApply (r : R) : ρ 1 r = r := by
  rw [map_one]; rfl

theorem invApply (g : G) (r : R) : ρ g⁻¹ (ρ g r) = r := by
  rw [← mulApply, inv_mul_cancel, oneApply]

theorem redNe (hker : ∀ g r, red r = 0 → red (ρ g r) = 0) (g : G) (r : R) (h : red r ≠ 0) :
    red (ρ g r) ≠ 0 := by
  intro h0
  apply h
  have := hker g⁻¹ _ h0
  rwa [invApply] at this

theorem invImg (hker : ∀ g r, red r = 0 → red (ρ g r) = 0) (g : G) (t t' : R)
    (ht' : red t' * red t = 1) : red (ρ g t') * red (ρ g t) = 1 := by
  have h0 : red (t' * t - 1) = 0 := by simp [map_sub, map_mul, ht']
  have := hker g _ h0
  rw [map_sub, map_mul, map_one, map_sub, map_mul, map_one, sub_eq_zero] at this
  exact this

theorem leKey (a b b' : K) (hb : b' * b = 1) :
    y.valuation a ≤ y.valuation b ↔ a * b' ∈ y := by
  have hb0 : b ≠ 0 := right_ne_zero_of_mul_eq_one hb
  have : b' = b⁻¹ := eq_inv_of_mul_eq_one_left hb
  subst this
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
  have hv : y.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
  constructor
  · intro h
    calc y.valuation a * (y.valuation b)⁻¹ ≤ y.valuation b * (y.valuation b)⁻¹ := by
          gcongr
      _ = 1 := mul_inv_cancel₀ hv
  · intro h
    calc y.valuation a = y.valuation a * (y.valuation b)⁻¹ * y.valuation b := by
          rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
      _ ≤ 1 * y.valuation b := by gcongr
      _ = y.valuation b := one_mul _

theorem leIff (hker : ∀ g r, red r = 0 → red (ρ g r) = 0)
    (hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1)
    (hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y) (g : G) (s t : R) (ht : red t ≠ 0) :
    y.valuation (red s) ≤ y.valuation (red t) ↔
      y.valuation (red (ρ g s)) ≤ y.valuation (red (ρ g t)) := by
  obtain ⟨t', ht'⟩ := hinv t ht
  have e1 := invImg ρ red hker g t t' ht'
  rw [leKey y _ _ _ ht', leKey y _ _ _ e1, ← map_mul, ← map_mul, ← map_mul, hkeep g (s * t')]

theorem ltImp (hker : ∀ g r, red r = 0 → red (ρ g r) = 0)
    (hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1)
    (hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y) (g : G) (s t : R) (hs : red s ≠ 0)
    (h : y.valuation (red s) < y.valuation (red t)) :
    y.valuation (red (ρ g s)) < y.valuation (red (ρ g t)) := by
  have := (leIff ρ red y hker hinv hkeep g t s hs).not
  rw [not_le, not_le] at this
  exact this.1 h

theorem notLt (hker : ∀ g r, red r = 0 → red (ρ g r) = 0)
    (hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1)
    (hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y)
    (hfin : ∀ r : R, ∃ M : ℕ, 0 < M ∧ y.valuation (M : K) = 1 ∧ ∀ g : G, ρ (g ^ M) r = r)
    (g : G) (s : R) (hs : red s ≠ 0) :
    ¬ y.valuation (red (ρ g s)) < y.valuation (red s) := by
  intro h
  obtain ⟨M, hM, -, hMs⟩ := hfin s
  let f : ℕ → _ := fun n => y.valuation (red (ρ (g ^ n) s))
  have hne : ∀ n, red (ρ (g ^ n) s) ≠ 0 := fun n => redNe ρ red hker _ _ hs
  have hstep : ∀ n, f (n + 1) < f n := by
    intro n
    induction n with
    | zero =>
      simp only [f, zero_add, pow_one, pow_zero, oneApply]
      exact h
    | succ n ih =>
      have := ltImp ρ red y hker hinv hkeep g _ _ (hne (n + 1)) ih
      simp only [f]
      have e1 : ρ (g ^ (n + 1 + 1)) s = ρ g (ρ (g ^ (n + 1)) s) := by rw [pow_succ', mulApply]
      have e2 : ρ (g ^ (n + 1)) s = ρ g (ρ (g ^ n) s) := by rw [pow_succ', mulApply]
      rw [← e1, ← e2] at this
      exact this
  have hanti : StrictAnti f := strictAnti_nat_of_succ_lt hstep
  have := hanti hM
  simp only [f, pow_zero, oneApply, hMs] at this
  exact lt_irrefl _ this

theorem valEq (hker : ∀ g r, red r = 0 → red (ρ g r) = 0)
    (hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1)
    (hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y)
    (hfin : ∀ r : R, ∃ M : ℕ, 0 < M ∧ y.valuation (M : K) = 1 ∧ ∀ g : G, ρ (g ^ M) r = r)
    (g : G) (s : R) : y.valuation (red (ρ g s)) = y.valuation (red s) := by
  by_cases hs : red s = 0
  · rw [hker g s hs, hs]
  have h1 := notLt ρ red y hker hinv hkeep hfin g s hs
  have h2 := notLt ρ red y hker hinv hkeep hfin g⁻¹ (ρ g s) (redNe ρ red hker g s hs)
  rw [invApply] at h2
  exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

end ResidueActionValuation
end G
end PadicSections
