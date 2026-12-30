import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.DivisorOfVariable
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveA

open B HR

variable {k : Type} [Field k]

def fx (k : Type) [Field k] : RatFunc k := RatFunc.X * (RatFunc.X - algebraMap k (RatFunc k) 1)

theorem fx_eq : fx k = algebraMap (Polynomial k) (RatFunc k)
    (Polynomial.X * (Polynomial.X - Polynomial.C 1)) := by
  rw [fx, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem branchFunction_ne_zero : fx k ≠ 0 := by
  rw [fx_eq]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 ?_
  exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)

theorem branchFunction_not_cube : ∀ b : RatFunc k, b ^ 3 ≠ fx k := by
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact branchFunction_ne_zero (by rw [← hb]; ring)
  have h1 := congrArg RatFunc.intDegree hb
  rw [show b ^ 3 = b * b * b by ring, RatFunc.intDegree_mul (mul_ne_zero hb0 hb0) hb0,
    RatFunc.intDegree_mul hb0 hb0, fx_eq, RatFunc.intDegree_polynomial] at h1
  have h2 : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  rw [h2] at h1
  omega

section Div

variable [IsAlgClosed k]

theorem isDivOf_X_sub_algebraMap (a : k) {Va Vi : HPlace k (RatFunc k)} (ha : OverPt (some a) Va) (hi : OverPt none Vi) :
    IsDivOf k (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)
      (Finsupp.single Va 1 - Finsupp.single Vi 1) := by
  intro V t ht
  have hne : Va ≠ Vi := fun h => by
    rw [h] at ha
    exact absurd (RationalPlacesOverPoints.over_inj ha hi) (by simp)
  obtain ⟨x, hx⟩ := RationalPlacesOverPoints.over_all V
  cases x with
  | none =>
    have hV : V = Vi := place_over_point_unique _ _ _ _ hx hi
    subst hV
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
    have hu := isUnif_inv_X_of_overPt_infty V hx
    have ho := inf_other V hx a
    rw [← CoordinateDivisorAndNorm.unif_eq hu ht, map_inv₀]
    have hX0 : V.1.valuation (RatFunc.X : RatFunc k) ≠ 0 := by simp [RatFunc.X_ne_zero]
    rw [map_mul, map_inv₀] at ho
    have he : V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) a) = V.1.valuation RatFunc.X :=
      (mul_inv_eq_one₀ hX0).1 ho
    rw [he]
    simp
  | some c =>
    by_cases hc : c = a
    · subst hc
      have hV : V = Va := place_over_point_unique _ _ _ _ hx ha
      subst hV
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
      have hu := isUnif_X_sub_C_of_overPt V c hx
      rw [← CoordinateDivisorAndNorm.unif_eq hu ht]
      norm_num
    · have h1 : V ≠ Va := fun h => hc (Option.some_injective _ (RationalPlacesOverPoints.over_inj hx (h ▸ ha)))
      have h2 : V ≠ Vi := fun h => absurd (RationalPlacesOverPoints.over_inj hx (h ▸ hi)) (by simp)
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
      rw [valuation_X_sub_C_eq_one_of_ne V c a hx (fun h => hc h.symm)]
      simp

end Div

section Pl

def V0 (k : Type) [Field k] : HPlace k (RatFunc k) := (exists_place_over_point k (some 0)).choose
def V1 (k : Type) [Field k] : HPlace k (RatFunc k) := (exists_place_over_point k (some 1)).choose
def PlaceAtInfinityOfLine (k : Type) [Field k] : HPlace k (RatFunc k) := (exists_place_over_point k none).choose

theorem placeZero_overPt_zero : OverPt (some 0) (V0 k) := (exists_place_over_point k (some 0)).choose_spec
theorem V1_over : OverPt (some 1) (V1 k) := (exists_place_over_point k (some 1)).choose_spec
theorem overPt_none_Vi : OverPt none (PlaceAtInfinityOfLine k) := (exists_place_over_point k none).choose_spec

theorem placeZero_ne_placeOne : V0 k ≠ V1 k := fun h => by
  have := RationalPlacesOverPoints.over_inj (placeZero_overPt_zero (k := k)) (h ▸ V1_over)
  simp at this
theorem placeZero_ne_placeAtInfinity : V0 k ≠ PlaceAtInfinityOfLine k := fun h => by
  have := RationalPlacesOverPoints.over_inj (placeZero_overPt_zero (k := k)) (h ▸ overPt_none_Vi)
  simp at this
theorem placeOne_ne_placeAtInfinity : V1 k ≠ PlaceAtInfinityOfLine k := fun h => by
  have := RationalPlacesOverPoints.over_inj (V1_over (k := k)) (h ▸ overPt_none_Vi)
  simp at this

def BranchFunctionDivisor (k : Type) [Field k] : HDiv k (RatFunc k) :=
  (Finsupp.single (V0 k) 1 - Finsupp.single (PlaceAtInfinityOfLine k) 1) + (Finsupp.single (V1 k) 1 - Finsupp.single (PlaceAtInfinityOfLine k) 1)

theorem isDivOf_branchFunction [IsAlgClosed k] : IsDivOf k (RatFunc k) (fx k) (BranchFunctionDivisor k) := by
  have h0 := isDivOf_X_sub_algebraMap (0 : k) placeZero_overPt_zero overPt_none_Vi
  have h1 := isDivOf_X_sub_algebraMap (1 : k) V1_over overPt_none_Vi
  rw [map_zero, sub_zero] at h0
  intro V t ht
  rw [fx, map_mul, h0 V t ht, h1 V t ht, BranchFunctionDivisor, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem branchDivisor_V0 : BranchFunctionDivisor k (V0 k) = 1 := by
  simp [BranchFunctionDivisor, placeZero_ne_placeOne, placeZero_ne_placeAtInfinity]
theorem branchDivisor_V1 : BranchFunctionDivisor k (V1 k) = 1 := by
  simp [BranchFunctionDivisor, placeOne_ne_placeAtInfinity, placeZero_ne_placeOne.symm]
theorem branchDivisor_Vi : BranchFunctionDivisor k (PlaceAtInfinityOfLine k) = -2 := by
  simp [BranchFunctionDivisor, placeZero_ne_placeAtInfinity.symm, placeOne_ne_placeAtInfinity.symm]
theorem branchDivisor_eq_zero_of_ne {V : HPlace k (RatFunc k)} (h0 : V ≠ V0 k) (h1 : V ≠ V1 k) (hi : V ≠ PlaceAtInfinityOfLine k) :
    BranchFunctionDivisor k V = 0 := by
  simp [BranchFunctionDivisor, Ne.symm h0, Ne.symm h1, Ne.symm hi]

open Classical in
def S3 (k : Type) [Field k] : Finset (HPlace k (RatFunc k)) := {V0 k, V1 k, PlaceAtInfinityOfLine k}

open Classical in
theorem S3_card : (S3 k).card = 3 := by
  rw [S3, Finset.card_insert_of_notMem (by simp [placeZero_ne_placeOne, placeZero_ne_placeAtInfinity]),
    Finset.card_insert_of_notMem (by simp [placeOne_ne_placeAtInfinity]), Finset.card_singleton]

open Classical in
theorem branchFunction_mem_twU [IsAlgClosed k] : Units.mk0 (fx k) branchFunction_ne_zero ∈ twU k (RatFunc k) (S3 k) 3 := by
  refine ⟨BranchFunctionDivisor k, isDivOf_branchFunction, fun V hV => ?_⟩
  simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hV
  rw [branchDivisor_eq_zero_of_ne hV.1 hV.2.1 hV.2.2]
  exact dvd_zero _

open Classical in
theorem S3_filter : ((S3 k).filter fun V => ¬ (3 : ℤ) ∣ BranchFunctionDivisor k V) = S3 k := by
  apply Finset.filter_true_of_mem
  intro V hV
  simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl
  · rw [branchDivisor_V0]; decide
  · rw [branchDivisor_V1]; decide
  · rw [branchDivisor_Vi]; decide

end Pl

end ExG1CurveA
end G
end PadicSections
