import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.SumProductData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.BilinearProductRule
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open scoped Kronecker
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def tensorStructureConstants (I J : Type) [DecidableEq I] [DecidableEq J] : I × J → I → J → ℤ :=
  fun q i j => if i = q.1 then if j = q.2 then 1 else 0 else 0

theorem bilinear_tensorStructureConstants (x : I → ℂ_[p]) (y : J → ℂ_[p]) :
    AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil p (tensorStructureConstants I J) x y = fun q => x q.1 * y q.2 := by
  funext q
  simp [AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil, tensorStructureConstants, Int.cast_ite]

theorem alg_theta_prod (H1 H2 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen ((H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)))
    (B1 : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (B2 : padicInertiaSubgroup p → Matrix J J ℤ_[p])
    (Θ1 : I → I → ℂ_[p]) (Θ2 : J → J → ℂ_[p]) (Θ3 : I × J → I × J → ℂ_[p])
    (h1 : isSenDerivMatrix p H1 (repMatrixComplexPadic p B1) Θ1) (h2 : isSenDerivMatrix p H2 (repMatrixComplexPadic p B2) Θ2)
    (h3 : isSenDerivMatrix p (H1 ⊓ H2) (repMatrixComplexPadic p fun σ => B1 σ ⊗ₖ B2 σ) Θ3) (q q' : I × J) :
    Θ3 q q' = Θ1 q.1 q'.1 * (if q.2 = q'.2 then 1 else 0) + (if q.1 = q'.1 then 1 else 0) * Θ2 q.2 q'.2 := by
  have hM : ∀ σ ∈ H1 ⊓ H2, ∀ (x : I → ℂ_[p]) (y : J → ℂ_[p]),
      infiniteMatrixMulVec p (repMatrixComplexPadic p (fun σ => B1 σ ⊗ₖ B2 σ) σ) (AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil p (tensorStructureConstants I J) x y) =
      AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_bil p (tensorStructureConstants I J) (infiniteMatrixMulVec p (repMatrixComplexPadic p B1 σ) x)
        (infiniteMatrixMulVec p (repMatrixComplexPadic p B2 σ) y) := by
    intro σ _ x y
    rw [bilinear_tensorStructureConstants, bilinear_tensorStructureConstants]
    funext q
    obtain ⟨i, j⟩ := q
    simp only [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq, repMatrixComplexPadic, Fintype.sum_prod_type, Finset.sum_mul_sum, Matrix.kronecker_apply,
      padicIntToComplexPadic_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e := congrFun (AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_rule p (H1 ⊓ H2) H1 H2 (H1 ⊓ H2) _ _ _ (tensorStructureConstants I J) Θ1 Θ2 Θ3
    hH le_rfl hM h1 h2 h3 (Pi.single q'.1 1) (Pi.single q'.2 1)) q
  rw [bilinear_tensorStructureConstants, bilinear_tensorStructureConstants, bilinear_tensorStructureConstants] at e
  have a3 : infiniteMatrixMulVec p Θ3 (fun x => (Pi.single q'.1 (1 : ℂ_[p]) : I → ℂ_[p]) x.1 *
      (Pi.single q'.2 (1 : ℂ_[p]) : J → ℂ_[p]) x.2) q = Θ3 q q' := by
    rw [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq, Finset.sum_eq_single q']
    · simp
    · rintro ⟨b1, b2⟩ _ hb
      by_cases h : b1 = q'.1
      · have h2 : b2 ≠ q'.2 := fun h2 => hb (Prod.ext h h2)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h]
    · simp
  have a1 : ∀ i i' : I, infiniteMatrixMulVec p Θ1 (Pi.single i' 1) i = Θ1 i i' := by
    intro i i'
    rw [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq]
    simp [Pi.single_apply]
  have a2 : ∀ j j' : J, infiniteMatrixMulVec p Θ2 (Pi.single j' 1) j = Θ2 j j' := by
    intro j j'
    rw [AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra.app_eq]
    simp [Pi.single_apply]
  rw [a3] at e
  simp only [Pi.add_apply, a1, a2] at e
  rw [e]
  simp [Pi.single_apply]
end

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
