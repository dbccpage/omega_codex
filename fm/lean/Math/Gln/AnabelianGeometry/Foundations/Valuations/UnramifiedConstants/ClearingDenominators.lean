import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.RingValues

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

def IntegralBaseElements (W : ValuationSubring A) : Set A :=
  {a | ∃ u : E, algebraMap E A u = a ∧ W.valuation a ≤ 1}

theorem exists_pow_mul_mem_integralBaseElements (W : ValuationSubring A) {t : E} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap E A t) < 1)
    (hU : ∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    (e : E) : ∃ M : ℕ, algebraMap E A t ^ M * algebraMap E A e ∈ IntegralBaseElements (E := E) W := by
  set T := W.valuation (algebraMap E A t) with hT
  have hT0 : T ≠ 0 := by rw [hT]; simpa using ht0
  by_cases he : e = 0
  · exact ⟨0, 0, by rw [he, map_zero, mul_zero], by rw [he, map_zero, mul_zero, map_zero]; exact zero_le⟩
  obtain ⟨k, hk⟩ := hU e he
  refine ⟨(-k).toNat, t ^ (-k).toNat * e, by rw [map_mul, map_pow], ?_⟩
  rw [map_mul, map_pow, hk, ← hT, ← zpow_natCast, ← zpow_add₀ hT0]
  have hj : 0 ≤ (((-k).toNat : ℕ) : ℤ) + k := by
    have := Int.self_le_toNat (-k)
    omega
  rw [show (((-k).toNat : ℕ) : ℤ) + k = ((((-k).toNat : ℕ) : ℤ) + k).toNat by
    rw [Int.toNat_of_nonneg hj], zpow_natCast]
  exact pow_le_one₀ zero_le hvt.le

variable {p : ℕ}

theorem exists_pow_mul_mem_subringAdjoinFrobeniusPeriodic (W : ValuationSubring A) {t : E} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap E A t) < 1)
    (hU : ∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    {x : A} (hx : x ∈ Algebra.adjoin E (FrobeniusPeriodicElements p)) :
    ∃ M : ℕ, algebraMap E A t ^ M * x ∈ SubringAdjoinFrobeniusPeriodic p (IntegralBaseElements (E := E) W) := by
  have htR : algebraMap E A t ∈ SubringAdjoinFrobeniusPeriodic p (IntegralBaseElements (E := E) W) :=
    Subring.subset_closure (Or.inl ⟨t, rfl, hvt.le⟩)
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_mul]; exact Subring.subset_closure (Or.inr hx)⟩
  | algebraMap e =>
    obtain ⟨M, hM⟩ := exists_pow_mul_mem_integralBaseElements W ht0 hvt hU e
    exact ⟨M, Subring.subset_closure (Or.inl hM)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨M1, h1⟩ := ihx
    obtain ⟨M2, h2⟩ := ihy
    refine ⟨M1 + M2, ?_⟩
    rw [show algebraMap E A t ^ (M1 + M2) * (x + y) =
      algebraMap E A t ^ M2 * (algebraMap E A t ^ M1 * x) +
        algebraMap E A t ^ M1 * (algebraMap E A t ^ M2 * y) by ring]
    exact add_mem (mul_mem (pow_mem htR _) h1) (mul_mem (pow_mem htR _) h2)
  | mul x y hx hy ihx ihy =>
    obtain ⟨M1, h1⟩ := ihx
    obtain ⟨M2, h2⟩ := ihy
    refine ⟨M1 + M2, ?_⟩
    rw [show algebraMap E A t ^ (M1 + M2) * (x * y) =
      (algebraMap E A t ^ M1 * x) * (algebraMap E A t ^ M2 * y) by ring]
    exact mul_mem h1 h2

end G
end PadicSections
