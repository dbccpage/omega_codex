import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.AdelicInclusion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {k' : Type} [Field k'] [NumberField k'] [Algebra k k']

def quadraticBasisCombination (X : Dat k k') {ι : Type} (x y : ι → Ad k) : ι → Ad k' := fun i => X.ι (x i) + algebraMap k' _ X.θ * X.ι (y i)

theorem continuous_zz (X : Dat k k') {ι : Type} : Continuous fun q : (ι → Ad k) × (ι → Ad k) => quadraticBasisCombination X q.2 q.1 := by
  have := X.cont
  unfold quadraticBasisCombination
  fun_prop

theorem zz_zero_right (X : Dat k k') {ι : Type} (x : ι → Ad k) : quadraticBasisCombination X x 0 = X.ι ∘ x := by
  ext i; simp [quadraticBasisCombination]

theorem zz_ra_add_eq_ra_add_zz (X : Dat k k') {ι : Type} (x y : ι → Ad k) (η : ι → k) :
    quadraticBasisCombination X x (ra η + y) = ra (fun i => X.θ * algebraMap k k' (η i)) + quadraticBasisCombination X x y := by
  ext i
  simp only [quadraticBasisCombination, ra, Pi.add_apply, map_add, X.alg, map_mul]
  ring

theorem mul_rational_dotProduct_zz (X : Dat k k') {ι : Type} [Fintype ι] (x y : ι → Ad k) (ξ : ι → k) :
    algebraMap k' _ X.c * (ra (algebraMap k k' ∘ ξ) ⬝ᵥ quadraticBasisCombination X x y) =
      algebraMap k' _ X.c * X.ι (ra ξ ⬝ᵥ x) + algebraMap k' _ (X.c * X.θ) * X.ι (ra ξ ⬝ᵥ y) := by
  simp only [dotProduct, quadraticBasisCombination, ra, map_sum, map_mul, X.alg, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem psi_mul_rational_dotProduct_zz (hpsi : St_psi) (X : Dat k k') (hc : ∀ x, psi (algebraMap k' _ X.c * X.ι x) = 1) {ι : Type} [Fintype ι]
    (x y : ι → Ad k) (ξ : ι → k) : psi (algebraMap k' _ X.c * (ra (algebraMap k k' ∘ ξ) ⬝ᵥ quadraticBasisCombination X x y)) = psi (ra ξ ⬝ᵥ y) := by
  rw [mul_rational_dotProduct_zz, (hpsi k').1, hc, X.hψ, one_mul]

theorem psi_zero (hpsi : St_psi) : psi (0 : Ad k) = 1 := by
  have := (hpsi k).2.2.2.1 0
  rwa [map_zero] at this

theorem psi_per (hpsi : St_psi) {ι : Type} [Fintype ι] (c : k) (ξ η : ι → k) (w : ι → Ad k) :
    psi (algebraMap k _ c * (ra ξ ⬝ᵥ (ra η + w))) = psi (algebraMap k _ c * (ra ξ ⬝ᵥ w)) := by
  have : algebraMap k (Ad k) c * (ra ξ ⬝ᵥ ra η) = algebraMap k _ (c * (ξ ⬝ᵥ η)) := by
    simp only [dotProduct, ra, map_mul, map_sum]
  rw [dotProduct_add, mul_add, (hpsi k).1, this, (hpsi k).2.2.2.1, one_mul]

theorem cont_chr (hpsi : St_psi) {ι : Type} [Fintype ι] (c : k) (ξ : ι → k) :
    Continuous fun w : ι → Ad k => conj (psi (algebraMap k _ c * (ra ξ ⬝ᵥ w))) := by
  refine continuous_conj.comp ((hpsi k).2.2.1.comp (continuous_const.mul ?_))
  unfold dotProduct
  fun_prop

end GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
