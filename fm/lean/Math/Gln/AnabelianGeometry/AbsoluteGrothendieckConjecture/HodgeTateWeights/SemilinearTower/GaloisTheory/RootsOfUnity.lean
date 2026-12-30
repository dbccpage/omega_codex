import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCompatibleRootsOfUnity_eps₆ : isCompatibleRootsOfUnity p (eps p) :=
  Classical.epsilon_spec (AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.exists_isCompatibleRootsOfUnity (p := p) (CC := ℂ_[p]))

theorem eps_pow_prime_pow₅ (n : ℕ) : eps p n ^ p ^ n = 1 := by
  induction n with
  | zero => simpa using (isCompatibleRootsOfUnity_eps₆ p).1
  | succ n ih => rw [pow_succ', pow_mul, (isCompatibleRootsOfUnity_eps₆ p).2.2, ih]

theorem algebraMap_epsK₃ (n : ℕ) : algebraMap (Qb p) ℂ_[p] (algClosureRootOfUnity p n) = eps p n := by
  obtain ⟨a, ha, -⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one n (eps p n) (eps_pow_prime_pow₅ p n)
  exact Classical.epsilon_spec (p := fun a : Qb p => algebraMap (Qb p) ℂ_[p] a = eps p n) ⟨a, ha⟩

theorem epsK_succ_pow_prime₂ (n : ℕ) : algClosureRootOfUnity p (n + 1) ^ p = algClosureRootOfUnity p n :=
  (algebraMap (Qb p) ℂ_[p]).injective (by rw [map_pow, algebraMap_epsK₃, algebraMap_epsK₃, (isCompatibleRootsOfUnity_eps₆ p).2.2])

theorem isPrimitiveRoot_epsK₃ (n : ℕ) : IsPrimitiveRoot (algClosureRootOfUnity p n) (p ^ n) := by
  have hp : p.Prime := Fact.out
  have h1 : ∀ n, algClosureRootOfUnity p n ^ p ^ n = 1 := fun n =>
    (algebraMap (Qb p) ℂ_[p]).injective (by rw [map_pow, algebraMap_epsK₃, eps_pow_prime_pow₅, map_one])
  cases n with
  | zero =>
    have := h1 0
    rw [pow_zero, pow_one] at this
    rw [this, pow_zero]
    exact IsPrimitiveRoot.one
  | succ n =>
    have h2 : ¬ algClosureRootOfUnity p (n + 1) ^ p ^ n = 1 := by
      have := compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow_prime₂ p) 1 n
      rw [add_comm] at this
      rw [this]
      intro h
      exact (isCompatibleRootsOfUnity_eps₆ p).2.1 (by rw [← algebraMap_epsK₃, h, map_one])
    rw [← orderOf_eq_prime_pow h2 (h1 _)]
    exact IsPrimitiveRoot.orderOf _

theorem epsK_ne_zero₂ (n : ℕ) : algClosureRootOfUnity p n ≠ 0 := (isPrimitiveRoot_epsK₃ p n).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
