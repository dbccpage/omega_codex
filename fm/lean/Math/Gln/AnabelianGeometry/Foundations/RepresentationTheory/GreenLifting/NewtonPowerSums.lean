import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.CharacterPowerStatements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.NewtonIdentities

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Finset MvPolynomial

theorem newton_polynomial_recursion_step (a : ℕ) (ha : 0 < a) (Qf : ℕ → MvPolynomial ℕ ℤ)
    (hQf : ∀ b, 0 < b ∧ b < a → ∀ s : Multiset ℂ,
      (s.map (· ^ b)).sum = MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => s.esymm i) (Qf b))
    (s : Multiset ℂ) :
    (s.map (· ^ a)).sum = MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => s.esymm i)
      ((-1) ^ (a + 1) * (a : MvPolynomial ℕ ℤ) * X a -
        ∑ p ∈ antidiagonal a with p.1 ∈ Set.Ioo 0 a, (-1) ^ p.1 * X p.1 * Qf p.2) := by
  classical
  rw [multiset_newton_identity s a ha]
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_neg, eval₂_one, eval₂_natCast, eval₂_X,
    MvPolynomial.eval₂_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Set.mem_Ioo] at hp
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.1
  rw [hQf p.2 ⟨by omega, by omega⟩ s]

theorem newtonIdentitiesPosPowerSum_holds : NewtonIdentitiesPosPowerSum := by
  intro a ha
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have hQ : ∀ b, ∃ Q : MvPolynomial ℕ ℤ, 0 < b ∧ b < a → ∀ s : Multiset ℂ,
        (s.map (· ^ b)).sum = MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => s.esymm i) Q := by
      intro b
      by_cases hb : 0 < b ∧ b < a
      · obtain ⟨Q, hQ⟩ := ih b hb.2 hb.1
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose Qf hQf using hQ
    exact ⟨_, newton_polynomial_recursion_step a ha Qf hQf⟩

end GreenBrauerCharacters
end G
end PadicSections
