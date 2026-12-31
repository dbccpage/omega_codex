import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.LinearAction
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.MatrixActionMultiplicative

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ht : Idx X.J X.t → Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))

def ScalingSubgroupEquiv : ScalingSubgroup X Kt yt ht ≃ ScalingGaloisElements X Kt yt ht where
  toFun g := ⟨g.1, g.2⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem modelSumAction_eq_groupRingAction [Fintype (ScalingSubgroup X Kt yt ht)] (κ n : ℕ)
    (i' : ScalingGaloisElements X Kt yt ht → Fin n → Wkk X om (κ + 1)) (i : ScalingSubgroup X Kt yt ht → Fin n → WittRingOfSource X om)
    (hi : ∀ g c, Ideal.Quotient.mk _ (i g c) = i' (ScalingSubgroupEquiv X Kt yt ht g) c) (a : Gt.A (κ + 1)) :
    modelSumAction Gt.toModel (κ + 1) (LevelLinearAction X om Gt Kt yt ht act) i a = groupRingAction X om Gt Kt yt ht act κ i' a := by
  funext c
  letI : Fintype (ScalingGaloisElements X Kt yt ht) := Fintype.ofEquiv _ (ScalingSubgroupEquiv X Kt yt ht)
  unfold modelSumAction groupRingAction
  rw [finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (ScalingSubgroupEquiv X Kt yt ht) _ _ fun g => ?_
  rw [hi]
  show (i' (ScalingSubgroupEquiv X Kt yt ht g) c • (act (κ + 1) g.1 a : Gt.A (κ + 1))) = _
  rw [Algebra.smul_def, mul_comm]
  rfl

theorem monoidAlgebraAction_invariant_mul [Fintype (ScalingSubgroup X Kt yt ht)] (κ : ℕ) (e : Gt.A κ)
    (he : ∀ g : ScalingSubgroup X Kt yt ht, act κ g.1 e = e) (Φ : MonoidAlgebra (WittRingOfSource X om) (ScalingSubgroup X Kt yt ht))
    (a : Gt.A κ) :
    ModelMonoidAlgebraAction Gt.toModel κ (LevelLinearAction X om Gt Kt yt ht act) Φ (e * a : Gt.A κ) =
      e * @id (Gt.A κ) (ModelMonoidAlgebraAction Gt.toModel κ (LevelLinearAction X om Gt Kt yt ht act) Φ a) := by
  unfold ModelMonoidAlgebraAction
  show (Φ.coeff.sum fun g w => ((Ideal.Quotient.mk _ w : Wkk X om κ) • (act κ g.1 (e * a) : Gt.A κ))) =
    e * Φ.coeff.sum fun g w => ((Ideal.Quotient.mk _ w : Wkk X om κ) • (act κ g.1 a : Gt.A κ))
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_mul, he, mul_smul_comm]

theorem matrixAction_invariant_mul [Fintype (ScalingSubgroup X Kt yt ht)] (κ : ℕ) (e : Gt.A κ)
    (he : ∀ g : ScalingSubgroup X Kt yt ht, act κ g.1 e = e) {n : ℕ}
    (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) (ScalingSubgroup X Kt yt ht))) (m : Fin n → Gt.A κ) (c : Fin n) :
    phM Gt.toModel κ (LevelLinearAction X om Gt Kt yt ht act) ph (fun c => (e * m c : Gt.A κ)) c =
      e * @id (Gt.A κ) (phM Gt.toModel κ (LevelLinearAction X om Gt Kt yt ht act) ph m c) := by
  show ∑ d, ModelMonoidAlgebraAction Gt.toModel κ (LevelLinearAction X om Gt Kt yt ht act) (ph c d) (e * m d : Gt.A κ) =
    e * ∑ d, @id (Gt.A κ) (ModelMonoidAlgebraAction Gt.toModel κ (LevelLinearAction X om Gt Kt yt ht act) (ph c d) (m d))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact monoidAlgebraAction_invariant_mul X om Gt Kt yt ht act κ e he _ _

end

end Hzk
end G
end PadicSections
