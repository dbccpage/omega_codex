import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.TeichmullerUnit
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.PsiEquivariance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ht : Idx X.J X.t → Kt)

def AutomorphismScalingConstant (de : ScalingSubgroup X Kt yt ht) (i : Idx X.J X.t) : X.k :=
  Classical.choose ((de.2 : de.1 ∈ ScalingGaloisElements X Kt yt ht) i)

theorem automorphismScalingConstant_spec (de : ScalingSubgroup X Kt yt ht) (i : Idx X.J X.t) :
    de.1 (ht i) = algebraMap X.k Kt (AutomorphismScalingConstant X Kt yt ht de i) * ht i :=
  Classical.choose_spec ((de.2 : de.1 ∈ ScalingGaloisElements X Kt yt ht) i)

theorem automorphismScalingConstant_ne (hnz : ∀ i, ht i ≠ 0) (de : ScalingSubgroup X Kt yt ht) (i : Idx X.J X.t) :
    AutomorphismScalingConstant X Kt yt ht de i ≠ 0 := by
  intro h
  have h1 := automorphismScalingConstant_spec X Kt yt ht de i
  rw [h, map_zero, zero_mul] at h1
  exact hnz i (de.1.injective (h1.trans (map_zero _).symm))

def ScalingTeichmullerCharacter (de : ScalingSubgroup X Kt yt ht) (d : LetterTuple X) : (WittRingOfSource X om)ˣ :=
  TeichmullerUnitOrOne X om (∏ i, AutomorphismScalingConstant X Kt yt ht de i ^ (d i : ℕ))

theorem omU_prod {ι : Type} (s : Finset ι) (f : ι → X.k) (hf : ∀ i, f i ≠ 0) :
    TeichmullerUnitOrOne X om (∏ i ∈ s, f i) = ∏ i ∈ s, TeichmullerUnitOrOne X om (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [teichmullerUnitOrOne_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      teichmullerUnitOrOne_mul X om (hf a) (Finset.prod_ne_zero_iff.2 fun i _ => hf i), ih]

end

section
variable {W : Type} [CommRing W] {A : Type} [CommRing A] (κ : ℕ)

theorem scalingCharacter_zero (pW : W) [Algebra (W ⧸ Ideal.span {pW ^ 0}) A] (x y : A) : x = y := by
  have h1 : (1 : W ⧸ Ideal.span {pW ^ 0}) = 0 := by
    rw [pow_zero, Ideal.span_singleton_one]
    exact Subsingleton.elim _ _
  have : (1 : A) = 0 := by
    rw [← map_one (algebraMap (W ⧸ Ideal.span {pW ^ 0}) A), h1, map_zero]
  calc x = 1 * x := (one_mul x).symm
    _ = 1 * y := by rw [this, zero_mul, zero_mul]
    _ = y := one_mul y

end

end Hzk
end G
end PadicSections
