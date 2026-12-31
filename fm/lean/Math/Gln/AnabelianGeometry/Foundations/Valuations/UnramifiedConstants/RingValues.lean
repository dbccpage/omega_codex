import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.RingDecomposition

namespace PadicSections
namespace G

variable {A : Type} [Field A] {p : ℕ}

theorem mem_of_mem_subringAdjoinFrobeniusPeriodic (W : ValuationSubring A) (hp : p.Prime) (S : Set A) (hSW : ∀ u ∈ S, u ∈ W)
    {r : A} (hr : r ∈ SubringAdjoinFrobeniusPeriodic p S) : r ∈ W := by
  have : SubringAdjoinFrobeniusPeriodic p S ≤ W.toSubring := by
    rw [Subring.closure_le]
    intro x hx
    rcases hx with hx | hx
    · exact hSW x hx
    · exact mem_valuationSubring_of_mem_frobeniusPeriodic W hp hx
  exact this hr

variable [Fact p.Prime] [CharP A p] [IsAlgClosed A]

theorem exists_valuation_eq_parameter_mul (W : ValuationSubring A) (S : Set A) (t : A)
    (hT : ∀ u ∈ S, ∃ N : ℕ, 1 ≤ N ∧ W.valuation (u ^ (p ^ N) - u) < 1 ∧
      ∃ w ∈ S, u ^ (p ^ N) - u = t * w) (hSW : ∀ u ∈ S, u ∈ W) (hvt : W.valuation t < 1)
    {r : A} (hr : r ∈ SubringAdjoinFrobeniusPeriodic p S) (hlt : W.valuation r < 1) :
    ∃ r' ∈ SubringAdjoinFrobeniusPeriodic p S, W.valuation r = W.valuation t * W.valuation r' := by
  obtain ⟨c, hc, s, -, hv, r', hr', e⟩ := exists_frobeniusPeriodic_sub_inParameterIdeal W S t hT hSW hr
  have hp : p.Prime := Fact.out
  have he : W.valuation (r - c) = W.valuation t * W.valuation r' := by
    have := congrArg W.valuation e
    rwa [map_mul, map_mul, hv, one_mul] at this
  by_cases h0 : c = 0
  · rw [h0, sub_zero] at he
    exact ⟨r', hr', he⟩
  exfalso
  have hr1 : W.valuation r' ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (mem_of_mem_subringAdjoinFrobeniusPeriodic W hp S hSW hr')
  have hlt2 : W.valuation (r - c) < W.valuation c := by
    rw [valuation_eq_one_of_mem_frobeniusPeriodic W hp hc h0, he]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr1) hvt
  have : W.valuation r = 1 := by
    rw [show r = (r - c) + c by ring, Valuation.map_add_eq_of_lt_right _ hlt2,
      valuation_eq_one_of_mem_frobeniusPeriodic W hp hc h0]
  rw [this] at hlt
  exact lt_irrefl _ hlt

theorem exists_valuation_eq_pow_of_pow_lt (W : ValuationSubring A) (S : Set A) (t : A)
    (hT : ∀ u ∈ S, ∃ N : ℕ, 1 ≤ N ∧ W.valuation (u ^ (p ^ N) - u) < 1 ∧
      ∃ w ∈ S, u ^ (p ^ N) - u = t * w) (hSW : ∀ u ∈ S, u ∈ W) (hvt : W.valuation t < 1) :
    ∀ n : ℕ, ∀ r ∈ SubringAdjoinFrobeniusPeriodic p S, W.valuation t ^ n < W.valuation r →
      ∃ k : ℕ, W.valuation r = W.valuation t ^ k := by
  have hp : p.Prime := Fact.out
  intro n
  induction n with
  | zero =>
    intro r hr hlt
    rw [pow_zero] at hlt
    have := (ValuationSubring.valuation_le_one_iff _ _).2 (mem_of_mem_subringAdjoinFrobeniusPeriodic W hp S hSW hr)
    exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
  | succ n ih =>
    intro r hr hlt
    have hle := (ValuationSubring.valuation_le_one_iff _ _).2 (mem_of_mem_subringAdjoinFrobeniusPeriodic W hp S hSW hr)
    rcases eq_or_lt_of_le hle with h1 | h1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    obtain ⟨r', hr', e⟩ := exists_valuation_eq_parameter_mul W S t hT hSW hvt hr h1
    have hlt' : W.valuation t ^ n < W.valuation r' := by
      by_contra hno
      push Not at hno
      have : W.valuation r ≤ W.valuation t ^ (n + 1) := by
        rw [e, pow_succ, mul_comm (W.valuation t ^ n)]
        gcongr
      exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
    obtain ⟨k, hk⟩ := ih r' hr' hlt'
    exact ⟨k + 1, by rw [e, hk, pow_succ, mul_comm]⟩

end G
end PadicSections
