import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem div_pow_mem_of_div_pow_mem {L : Type} [Field L] (Q₁ Q₂ : ValuationSubring L) (R : Set L) (d : L) (hd0 : d ≠ 0)
    (hd1 : Q₁.valuation d < 1) (hR1 : R ⊆ Q₁) (hR2 : R ⊆ Q₂)
    (hstep : ∀ r ∈ R, Q₁.valuation r < 1 →
      ∃ s ∈ R, Q₂.valuation s = 1 ∧ ∃ r' ∈ R, s * r = d * r') :
    ∀ n : ℕ, ∀ r ∈ R, r / d ^ n ∈ Q₁ → r / d ^ n ∈ Q₂ := by
  intro n
  induction n with
  | zero => intro r hr _; simpa using hR2 hr
  | succ n ih =>
    intro r hr hx
    have hrx : r = r / d ^ (n + 1) * d ^ (n + 1) := by field_simp
    have hr1 : Q₁.valuation r < 1 := by
      rw [hrx, map_mul, map_pow]
      refine (mul_le_of_le_one_left' ((Q₁.valuation_le_one_iff _).2 hx)).trans_lt ?_
      exact pow_lt_one₀ zero_le' hd1 (Nat.succ_ne_zero n)
    obtain ⟨s, hs, hs1, r', hr', hsr⟩ := hstep r hr hr1
    have he : s * (r / d ^ (n + 1)) = r' / d ^ n := by
      rw [mul_div_assoc', hsr, pow_succ]; field_simp
    have h1 : r' / d ^ n ∈ Q₁ := by
      rw [← he]; exact Q₁.mul_mem _ _ (hR1 hs) hx
    have h2 := ih r' hr' h1
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at hs1
    have hsinv : s⁻¹ ∈ Q₂ := by
      rw [← Q₂.valuation_le_one_iff, map_inv₀, hs1, inv_one]
    have he2 : r / d ^ (n + 1) = s⁻¹ * (r' / d ^ n) := by
      rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [he2]
    exact Q₂.mul_mem _ _ hsinv h2

def ValuationCoeffPolySubring {F F' : Type} [Field F] [Field F'] [Algebra F F'] (P : ValuationSubring F)
    (θ : F') : Set F' :=
  {x | ∃ p : F[X], (∀ i, p.coeff i ∈ P) ∧ x = aeval θ p}

theorem valuationCoeffPolySubring_sub {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (P : ValuationSubring F) (Q : ValuationSubring F') (hQ : Q.comap (algebraMap F F') = P)
    {θ : F'} (hθ : θ ∈ Q) : ValuationCoeffPolySubring P θ ⊆ Q := by
  rintro x ⟨p, hp, rfl⟩
  rw [aeval_eq_sum_range]
  refine Q.toSubring.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  refine Q.mul_mem _ _ ?_ (Q.pow_mem hθ _)
  have : p.coeff i ∈ Q.comap (algebraMap F F') := by rw [hQ]; exact hp i
  exact this

theorem exists_eq_valuationCoeffPoly_div_pow {F F' : Type} [Field F] [Field F'] [Algebra F F'] (P : ValuationSubring F)
    (θ d : F') (δ : F) (k : ℕ) (hδ : δ ∈ P) (hδd : algebraMap F F' δ = d ^ k) (hd : d ≠ 0)
    (hgen : ∀ x : F', ∃ q : F[X], x = aeval θ q) (hN : ∀ a : F, ∃ N : ℕ, a * δ ^ N ∈ P) :
    ∀ x : F', ∃ n : ℕ, ∃ r ∈ ValuationCoeffPolySubring P θ, x = r / d ^ n := by
  classical
  intro x
  obtain ⟨q, rfl⟩ := hgen x
  choose N hN using hN
  set M := ∑ i ∈ Finset.range (q.natDegree + 1), N (q.coeff i)
  refine ⟨k * M, aeval θ (C (δ ^ M) * q), ⟨C (δ ^ M) * q, fun i => ?_, rfl⟩, ?_⟩
  · rw [coeff_C_mul]
    by_cases hi : i ∈ Finset.range (q.natDegree + 1)
    · have hle : N (q.coeff i) ≤ M := Finset.single_le_sum (f := fun j => N (q.coeff j))
        (fun _ _ => Nat.zero_le _) hi
      have : δ ^ M * q.coeff i = (q.coeff i * δ ^ N (q.coeff i)) * δ ^ (M - N (q.coeff i)) := by
        rw [mul_comm (q.coeff i), mul_assoc, mul_comm (q.coeff i), ← mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hle]
      rw [this]
      exact P.mul_mem _ _ (hN _) (P.pow_mem hδ _)
    · have : q.coeff i = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        simp only [Finset.mem_range, not_lt] at hi
        omega
      rw [this, mul_zero]; exact P.zero_mem
  · rw [map_mul, aeval_C, map_pow, hδd, ← pow_mul, mul_comm k M]
    field_simp

end G
end PadicSections
