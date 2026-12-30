import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.PlacesStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

attribute [local instance] constantExtensionAlgebra

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem algebraMap_constant_mem_valuationSubring₂ (R : ValuationSubring (ConstantFieldCompositum₃ ka K)) (c : closureConstantSubfield ka K) :
    algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c ∈ R := by
  obtain ⟨n, hn, hc⟩ := exists_constant_pow_card_pow_eq_self ka K c
  refine mem_valSub R (N := Nat.card ka ^ n) ?_ ?_
  · have h1 := one_lt_card ka
    calc 2 ≤ Nat.card ka := h1
      _ ≤ Nat.card ka ^ n := Nat.le_self_pow (by omega) _
  · apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hc

theorem constExt_place_deg_eq_one (hK : IsFunField ka K) (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) : W.deg = 1 :=
  tGen_deg_one _ _ (isAlgClosed_closureConstantSubfield ka K) (constantExtension_isFunField ka K hK)
    (fun V c => algebraMap_constant_mem_valuationSubring₂ ka K V c) W

theorem mem_constantExtensionPlacesOver_singleton (V : HPlace ka K) (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :
    W ∈ constantExtensionPlacesOver ka K {V} ↔ W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 := by
  simp [constantExtensionPlacesOver]

def ConormPlace (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (V : HPlace ka K) :
    HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) :=
  ∑ W ∈ (hP ka K {V} hK).1.toFinset, Finsupp.single W 1

def ConormDivisor (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K) :
    HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) :=
  ∑ V ∈ D.support, D V • ConormPlace ka K hP hK V

variable {ka K}

open Classical in
theorem conormDivisor_apply (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K)
    (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :
    ConormDivisor ka K hP hK D W = ∑ V ∈ D.support,
      D V * (if W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 then 1 else 0) := by
  classical
  unfold ConormDivisor ConormPlace
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  congr 1
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' ]
  simp [mem_constantExtensionPlacesOver_singleton]

theorem conormDivisor_eq (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K)
    (V : HPlace ka K) (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    (hW : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1) : ConormDivisor ka K hP hK D W = D V := by
  classical
  rw [conormDivisor_apply]
  by_cases hV : V ∈ D.support
  · rw [Finset.sum_eq_single V]
    · simp only [hW, if_true, mul_one]
    · intro b _ hbV
      have : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) ≠ b.1 := fun h => hbV (Subtype.ext (h.symm.trans hW))
      simp only [this, if_false, mul_zero]
    · intro h; exact absurd hV h
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.1 hV]
    intro b hb
    have : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) ≠ b.1 := fun h => hV ((Subtype.ext (h.symm.trans hW)) ▸ hb)
    simp only [this, if_false, mul_zero]

theorem conormDivisor_congr (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K)
    (W W' : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    (h : W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = W'.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K))) :
    ConormDivisor ka K hP hK D W = ConormDivisor ka K hP hK D W' := by
  rw [conormDivisor_apply, conormDivisor_apply, h]

theorem divisor_deg_single_one {k F : Type} [Field k] [Field F] [Algebra k F] (W : HPlace k F) :
    HDiv.deg (Finsupp.single W (1 : ℤ)) = W.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem deg_chi (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (V : HPlace ka K) :
    (ConormPlace ka K hP hK V).deg = V.deg := by
  unfold ConormPlace
  have e : HDiv.deg (∑ W ∈ (hP ka K {V} hK).1.toFinset, Finsupp.single W (1 : ℤ)) =
      ∑ W ∈ (hP ka K {V} hK).1.toFinset, HDiv.deg (Finsupp.single W (1 : ℤ)) :=
    map_sum (degHom (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) _ _
  rw [e]
  simp only [divisor_deg_single_one, constExt_place_deg_eq_one ka K hK, Nat.cast_one, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have h2 := (hP ka K {V} hK).2
  rw [Set.ncard_eq_toFinset_card _ (hP ka K {V} hK).1] at h2
  rw [h2, hcDegS, Finset.sum_singleton]

theorem deg_conormDivisor (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K) :
    (ConormDivisor ka K hP hK D).deg = D.deg := by
  unfold ConormDivisor
  have e : (∑ V ∈ D.support, D V • ConormPlace ka K hP hK V).deg =
      ∑ V ∈ D.support, (D V • ConormPlace ka K hP hK V).deg :=
    map_sum (degHom (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) _ _
  rw [e]
  have e2 : ∀ V, (D V • ConormPlace ka K hP hK V).deg = D V * V.deg := fun V => by
    rw [show (D V • ConormPlace ka K hP hK V).deg =
      degHom (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (D V • ConormPlace ka K hP hK V) from rfl, map_zsmul,
      smul_eq_mul]
    rw [show degHom (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (ConormPlace ka K hP hK V) =
      (ConormPlace ka K hP hK V).deg from rfl, deg_chi]
  simp only [e2]
  rfl

end

end G
end PadicSections

end
