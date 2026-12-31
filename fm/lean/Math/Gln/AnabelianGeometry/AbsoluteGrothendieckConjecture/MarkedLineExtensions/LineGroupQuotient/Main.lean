import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.QuotientMapContinuous
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.CuspPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.Eigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.RationalFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lineGroupFromField_main : LineGroupFromField p := by
  intro k _ _ E _ _ _ _ _ _ pr m x _ ι N _ KK _ _ ac t y hM hN hι hs hT
  let _ : Algebra ℚ_[p] KK := ((algebraMap (Qb p) KK).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) KK := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (RatFunc ℚ_[p]) KK := (ratFuncEvalTranscendental t hT.tr).toAlgebra
  have hXK : algebraMap (RatFunc ℚ_[p]) KK RatFunc.X = t := ratFuncEvalTranscendental_X₂ t hT.tr
  have hCK : ∀ c : ℚ_[p], algebraMap (RatFunc ℚ_[p]) KK (RatFunc.C c) =
      algebraMap (Qb p) KK (algebraMap ℚ_[p] (Qb p) c) := ratFuncEvalTranscendental_C₂ t hT.tr
  have : IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) KK := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [RatFunc.algebraMap_eq_C, hCK]
    rfl
  have : Algebra.IsAlgebraic (RatFunc ℚ_[p]) KK := ⟨isAlgebraic_over_ratFunc_padic hT hXK⟩
  have : IsAlgClosure (RatFunc ℚ_[p]) (AlgebraicClosure KK) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans (RatFunc ℚ_[p]) KK (AlgebraicClosure KK)⟩
  have hX : algebraMap (RatFunc ℚ_[p]) (AlgebraicClosure KK) RatFunc.X = algebraMap KK (AlgebraicClosure KK) t := by
    rw [IsScalarTower.algebraMap_apply (RatFunc ℚ_[p]) KK (AlgebraicClosure KK), hXK]
  refine ⟨AlgebraicClosure KK, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (algebraMap (Qb p) (AlgebraicClosure KK)).comp ι, lineGroupToQuotient hT hM.cont hs hX,
    ⟨fun c ↦ ?_, continuous_lineGroupToQuotient hT hM.cont hs hX, fun γ e he z ↦ lineGroupToQuotient_compatible_constants hT hM.cont hs hX hN γ e he z,
      lineGroupToQuotient_inertia_eq_one hT hM.cont hs hX, exists_place_onto_finite_cusp hT hM.cont hs hX hXK hCK hN hM.mem,
      exists_place_onto_cusp_at_infinity hT hM.cont hs hX hXK hCK hN hM.mem⟩,
    fun ε M hK hF ↦ eigenforms_on_closure_of_eigenforms hT hM.cont hs hX hN ε M hK hF⟩
  rw [RingHom.comp_apply, hι]
  exact (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) (AlgebraicClosure KK) _).symm

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
