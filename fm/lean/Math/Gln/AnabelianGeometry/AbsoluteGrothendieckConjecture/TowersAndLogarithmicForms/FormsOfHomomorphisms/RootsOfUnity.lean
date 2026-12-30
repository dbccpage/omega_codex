import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCompatibleRootsOfUnity_eps₄ : isCompatibleRootsOfUnity p (eps p) :=
  Classical.epsilon_spec (AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.exists_isCompatibleRootsOfUnity (p := p) (CC := ℂ_[p]))

theorem eps_pow_prime_pow_eq_one₂ (n : ℕ) : eps p n ^ p ^ n = 1 := by
  induction n with
  | zero => simpa using (isCompatibleRootsOfUnity_eps₄ p).1
  | succ n ih => rw [pow_succ', pow_mul, (isCompatibleRootsOfUnity_eps₄ p).2.2, ih]

theorem algebraMap_epsK_eq_eps (n : ℕ) : algebraMap (Qb p) ℂ_[p] (algClosureRootOfUnity p n) = eps p n := by
  obtain ⟨a, ha, -⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one n (eps p n) (eps_pow_prime_pow_eq_one₂ p n)
  exact Classical.epsilon_spec (p := fun a : Qb p => algebraMap (Qb p) ℂ_[p] a = eps p n) ⟨a, ha⟩

theorem epsK_succ_pow_prime (n : ℕ) : algClosureRootOfUnity p (n + 1) ^ p = algClosureRootOfUnity p n :=
  (algebraMap (Qb p) ℂ_[p]).injective (by rw [map_pow, algebraMap_epsK_eq_eps, algebraMap_epsK_eq_eps, (isCompatibleRootsOfUnity_eps₄ p).2.2])

theorem isPrimitiveRoot_epsK (n : ℕ) : IsPrimitiveRoot (algClosureRootOfUnity p n) (p ^ n) := by
  have h1 : ∀ n, algClosureRootOfUnity p n ^ p ^ n = 1 := fun n =>
    (algebraMap (Qb p) ℂ_[p]).injective (by rw [map_pow, algebraMap_epsK_eq_eps, eps_pow_prime_pow_eq_one₂, map_one])
  cases n with
  | zero =>
    have := h1 0
    rw [pow_zero, pow_one] at this
    rw [this, pow_zero]
    exact IsPrimitiveRoot.one
  | succ n =>
    have h2 : ¬ algClosureRootOfUnity p (n + 1) ^ p ^ n = 1 := by
      have := compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow_prime p) 1 n
      rw [add_comm] at this
      rw [this]
      intro h
      exact (isCompatibleRootsOfUnity_eps₄ p).2.1 (by rw [← algebraMap_epsK_eq_eps, h, map_one])
    rw [← orderOf_eq_prime_pow h2 (h1 _)]
    exact IsPrimitiveRoot.orderOf _

end
end AbsoluteGrothendieck.CrossedProductTowers.DE
