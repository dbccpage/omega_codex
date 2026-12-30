import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.PowerNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.PadicNormLemmas

noncomputable section

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
open Finset
variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem norm_pow_sub_one_eq_zpow_neg_add_atEveryPrime (hp2 : 2 ≤ p) {i : ℕ} (hi : 1 ≤ i) :
    ∃ k : ℕ, ∀ (u : ℤ_[p]) (n : ℕ), 2 ≤ n → ‖u - 1‖ = (p : ℝ) ^ (-(n : ℤ)) →
      ‖u ^ i - 1‖ = (p : ℝ) ^ (-((n + k : ℕ) : ℤ)) := by
  obtain ⟨k, j, hj, hij⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p
    hp.out.one_lt.ne'
  refine ⟨k, fun u n hn hu => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : ‖u - 1‖ < 1 := by
    rw [hu]; exact zpow_lt_one_of_neg₀ hp1 (by omega)
  have huj : ‖u ^ j - 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by rw [pow_coprime hlt hj, hu]
  have := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one_atEveryPrime hp2 hn huj k
  rw [hij, mul_comm, pow_mul]
  exact this

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
