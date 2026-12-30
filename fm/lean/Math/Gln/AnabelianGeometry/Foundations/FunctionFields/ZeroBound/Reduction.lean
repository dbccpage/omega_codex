import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.RestrictedStatement
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.ZerosOfVariable
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace H

open B V Polynomial

theorem zero_bound_of_approx_residue_count (hApp : PlaceWeakApproximation) (hRes : ResidueBasisLifts) (hCnt : IndependentModIrreducibleCount) :
    ZeroCountLeDegreeOnZeros := by
  classical
  intro E FE _ _ _ hF z hz D hD0 hDz
  have halg := CPDeg1_alg hF hz
  set ψ := CPBase_lift hz
  letI : Algebra (RatFunc E) FE := ψ.toRingHom.toAlgebra
  have : IsScalarTower E (RatFunc E) FE :=
    IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  have : FiniteDimensional (RatFunc E) FE := CPBase_findim hF (CPBase_lift_X hz) halg
  have hxF : algebraMap (RatFunc E) FE RatFunc.X = z := CPBase_lift_X hz
  have hDisc : AllPlacesDiscrete E FE := fun W => (placesDiscreteFiniteDegree_holds E FE hF W).1
  have hfr : ψ.fieldRange = IntermediateField.adjoin E {z} := by
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
      Set.image_singleton, CPBase_lift_X hz]
  let i : RatFunc E ≃+* IntermediateField.adjoin E ({z} : Set FE) :=
    ((AlgEquiv.ofInjectiveField ψ).trans (IntermediateField.equivOfEq hfr)).toRingEquiv
  have hrank : Module.finrank (RatFunc E) FE =
      Module.finrank (IntermediateField.adjoin E ({z} : Set FE)) FE :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl FE) (by ext r; rfl)
  have hpos : ∀ V ∈ D.support, 0 < D V := fun V hV =>
    lt_of_le_of_ne (hD0 V) (Ne.symm (Finsupp.mem_support_iff.1 hV))
  have hm : ∀ V ∈ D.support, ∀ t : FE, IsUnif V t →
      V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ V.1.valuation t ^ (D V).toNat := by
    intro V hV t ht
    rw [hxF, ← zpow_natCast, Int.toNat_of_nonneg (hD0 V)]
    exact hDz V t ht (hpos V hV)
  have hsum := sum_mul_deg_le_finrank_ratFunc hApp hRes hCnt hDisc D.support (fun V => (D V).toNat) hm
  rw [hrank] at hsum
  have hdeg : D.deg = ((∑ V ∈ D.support, (D V).toNat * V.deg : ℕ) : ℤ) := by
    rw [HDiv.deg, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Nat.cast_mul, Int.toNat_of_nonneg (hD0 V)]
  rw [hdeg]
  exact_mod_cast hsum

end H
end PadicSections
