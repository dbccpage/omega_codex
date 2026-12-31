import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroLemmas.PadicApproximation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem compatibleRoot_pow_prime_pow_eq_one {ε : ℕ → ℂ_[p]} (he : isCompatibleRootsOfUnity p ε) (ν : ℕ) : ε ν ^ p ^ ν = 1 := by
  induction ν with
  | zero => simp [he.1]
  | succ ν ih => rw [pow_succ', pow_mul, he.2.2, ih]

theorem tor_pair_compatibleRoot_pow {ε : ℕ → ℂ_[p]} (he : isCompatibleRootsOfUnity p ε) (ν a b : ℕ) : DeterminantFactorization.Tor p ![ε ν ^ a, ε ν ^ b] := by
  have h : ∀ c : ℕ, (ε ν ^ c) ^ p ^ ν = 1 := fun c => by
    rw [← pow_mul, mul_comm, pow_mul, compatibleRoot_pow_prime_pow_eq_one he, one_pow]
  refine ⟨ν, fun i => ?_⟩
  fin_cases i
  · exact h a
  · exact h b

def torsionPairClauses (N : ℕ) (φ : Fin N → ℂ_[p] → ℂ_[p]) : Prop := ∀ ζ ζ' : ℂ_[p], DeterminantFactorization.Tor p ![ζ, ζ'] → ∀ e e' : Fin N,
      (e ≠ e' → ∃ k : ℤ, φ e ζ + φ e' ζ⁻¹ = k) ∧
      (∀ e'' : Fin N, e ≠ e' → e ≠ e'' → e' ≠ e'' → ∃ k : ℤ, φ e ζ + φ e' ζ' + φ e'' (ζ * ζ')⁻¹ = k) ∧
      ∃ k : ℤ, φ e ζ - φ e' ζ = k

theorem exists_int_map_compatibleRoot_pow_add {N : ℕ} {φ : Fin N → ℂ_[p] → ℂ_[p]} (hN : 3 ≤ N) (hc : torsionPairClauses N φ) {ε : ℕ → ℂ_[p]}
    (he : isCompatibleRootsOfUnity p ε) (ν a b : ℕ) :
    ∃ k : ℤ, φ ⟨0, by omega⟩ (ε ν ^ (a + b)) = φ ⟨0, by omega⟩ (ε ν ^ a) + φ ⟨0, by omega⟩ (ε ν ^ b) + k := by
  have n01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
  have n02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp
  have n12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp
  obtain ⟨k1, h1⟩ := (hc _ _ (tor_pair_compatibleRoot_pow he ν a b) ⟨0, by omega⟩ ⟨1, by omega⟩).2.1 ⟨2, by omega⟩ n01 n02 n12
  obtain ⟨k2, h2⟩ := (hc _ _ (tor_pair_compatibleRoot_pow he ν (a + b) (a + b)) ⟨0, by omega⟩ ⟨2, by omega⟩).1 n02
  obtain ⟨k3, h3⟩ := (hc _ _ (tor_pair_compatibleRoot_pow he ν b b) ⟨1, by omega⟩ ⟨0, by omega⟩).2.2
  refine ⟨k2 - k1 + k3, ?_⟩
  rw [← pow_add] at h1
  push_cast
  linear_combination h2 - h1 + h3

theorem exists_int_map_compatibleRoot_pow {N : ℕ} {φ : Fin N → ℂ_[p] → ℂ_[p]} (hN : 3 ≤ N) (hc : torsionPairClauses N φ) {ε : ℕ → ℂ_[p]}
    (he : isCompatibleRootsOfUnity p ε) (h0 : ∀ i, φ i 1 = 0) (ν a : ℕ) :
    ∃ k : ℤ, φ ⟨0, by omega⟩ (ε ν ^ a) = (a : ℂ_[p]) * φ ⟨0, by omega⟩ (ε ν) + k := by
  induction a with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ a ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := exists_int_map_compatibleRoot_pow_add hN hc he ν a 1
    refine ⟨k + k', ?_⟩
    rw [hk', hk, pow_one]; push_cast; ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
