import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.CofinalChain

namespace PadicSections
namespace G

variable {A : Type} [Field A] [IsAlgClosed A]

theorem exists_compatible_roots_and_primitiveRoots {p : ℕ} (hp : p.Prime) (hchar : ∀ n : ℕ, ¬ p ∣ n → (n : A) ≠ 0) (t : A) :
    ∃ y ζ : ℕ → A, y 0 = t ∧ (∀ k, y (k + 1) ^ PrimeToStepFactor p k = y k) ∧
      (∀ k, IsPrimitiveRoot (ζ k) (PrimeToCofinalChain p k)) ∧ (∀ k, ζ (k + 1) ^ PrimeToStepFactor p k = ζ k) := by
  have step : ∀ (k : ℕ) (a : A × A), ∃ b : A × A, b.1 ^ PrimeToStepFactor p k = a.1 ∧
      (IsPrimitiveRoot a.2 (PrimeToCofinalChain p k) →
        IsPrimitiveRoot b.2 (PrimeToCofinalChain p (k + 1)) ∧ b.2 ^ PrimeToStepFactor p k = a.2) := by
    intro k a
    obtain ⟨b1, hb1⟩ := IsAlgClosed.exists_pow_nat_eq a.1 (primeToStepFactor_pos p k)
    by_cases ha : IsPrimitiveRoot a.2 (PrimeToCofinalChain p k)
    · obtain ⟨ω, hω, hω'⟩ := exists_isPrimitiveRoot_mul_pow_eq (primeToCofinalChain_pos p k) (primeToStepFactor_pos p k)
        (hchar _ (by rw [← primeToCofinalChain_succ]; exact not_dvd_primeToCofinalChain hp (k + 1))) ha
      exact ⟨(b1, ω), hb1, fun _ => ⟨by rw [primeToCofinalChain_succ]; exact hω, hω'⟩⟩
    · exact ⟨(b1, 0), hb1, fun h => absurd h ha⟩
  choose g hg using step
  let s : ℕ → A × A := fun k => Nat.rec (t, 1) (fun k a => g k a) k
  have hs0 : s 0 = (t, 1) := rfl
  have hsS : ∀ k, s (k + 1) = g k (s k) := fun k => rfl
  have hprim : ∀ k, IsPrimitiveRoot (s k).2 (PrimeToCofinalChain p k) := by
    intro k
    induction k with
    | zero => rw [hs0]; simp [PrimeToCofinalChain, IsPrimitiveRoot.one]
    | succ k ih => rw [hsS]; exact ((hg k (s k)).2 ih).1
  refine ⟨fun k => (s k).1, fun k => (s k).2, rfl, fun k => ?_, hprim, fun k => ?_⟩
  · show (s (k + 1)).1 ^ _ = _
    rw [hsS]; exact (hg k (s k)).1
  · show (s (k + 1)).2 ^ _ = _
    rw [hsS]; exact ((hg k (s k)).2 (hprim k)).2

theorem pow_primeToCofinalChain_eq_of_compatible {p : ℕ} {y : ℕ → A} {t : A} (h0 : y 0 = t)
    (hS : ∀ k, y (k + 1) ^ PrimeToStepFactor p k = y k) (k : ℕ) : y k ^ PrimeToCofinalChain p k = t := by
  induction k with
  | zero => simp [PrimeToCofinalChain, h0]
  | succ k ih => rw [primeToCofinalChain_succ, mul_comm, pow_mul, hS, ih]

end G
end PadicSections
