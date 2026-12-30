import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.Cocycle

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {K' : Type} [Field K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}
  {y : MaximalSolvablePrimeToPExtension₂ p c} {N : ℕ} {r : RatFunc F}

theorem actionRatioCocycle_pow_eq_one (hp : p.Prime) (hN : 1 ≤ N) (hpN : ¬ p ∣ N) (hj : ConstIso p j)
    (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) (g : GK K') :
    actionRatioCocycle th j y g ^ N = 1 := by
  have h1 := actionRatio_pow th hy hr g
  rw [actionRatioCocycle, ← constIso_map_pow_of_pow_mem hj (coe_pow_mem_constants_of_pow_eq_one hp hN hpN h1), ← SubmonoidClass.coe_pow, h1]
  exact hj.2.1

theorem actionRatioCocycle_mul (hp : p.Prime) (hN : 1 ≤ N) (hpN : ¬ p ∣ N) (hj : ConstIso p j)
    (hj3 : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) (g h : GK K') :
    actionRatioCocycle th j y (g * h) = actionRatioCocycle th j y g * g (actionRatioCocycle th j y h) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hy
    exact hr ((map_eq_zero_iff _ (algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c)).injective).1 hy.symm)
  have hh := actionRatio_pow th hy hr h
  have hg := actionRatio_pow th hy hr g
  have hgh : th g (actionRatio th y h) ^ N = 1 := by rw [← map_pow, hh, map_one]
  rw [actionRatioCocycle, actionRatio_mul th hy0, MulMemClass.coe_mul,
    (hj.2.2 _ (by simpa using coe_pow_mem_constants_of_pow_eq_one hp hN hpN hgh 1) _ (by simpa using coe_pow_mem_constants_of_pow_eq_one hp hN hpN hg 1)).2,
    hj3 g _ (by simpa using coe_pow_mem_constants_of_pow_eq_one hp hN hpN hh 1), actionRatioCocycle, actionRatioCocycle, mul_comm]

theorem actionRatioCocycle_eq_one_of_fixed (hj : ConstIso p j) (hy0 : y ≠ 0) {g : GK K'} (hg : th g y = y) :
    actionRatioCocycle th j y g = 1 := by
  rw [actionRatioCocycle, actionRatio_one th hg hy0]
  exact hj.2.1

theorem exists_isOpen_actionRatioCocycle_eq_one (hth : Continuous th) (hj : ConstIso p j) (hN : 1 ≤ N)
    (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) :
    ∃ U : Subgroup (GK K'), IsOpen (U : Set (GK K')) ∧ ∀ g ∈ U, actionRatioCocycle th j y g = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hy
    exact hr ((map_eq_zero_iff _ (algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c)).injective).1 hy.symm)
  have hint : IsIntegral (RatFunc F) y := by
    refine ⟨Polynomial.X ^ N - Polynomial.C r, Polynomial.monic_X_pow_sub_C r (by omega), ?_⟩
    simp [hy]
  let E : IntermediateField (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) := IntermediateField.adjoin (RatFunc F) {y}
  have : FiniteDimensional (RatFunc F) E := IntermediateField.adjoin.finiteDimensional hint
  refine ⟨E.fixingSubgroup.comap th, hth.isOpen_preimage _ E.fixingSubgroup_isOpen, ?_⟩
  intro g hg
  apply actionRatioCocycle_eq_one_of_fixed hj hy0
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y
    (IntermediateField.mem_adjoin_simple_self _ _)

end KummerReductionSourceData
end G
end PadicSections
