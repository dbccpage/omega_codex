import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.FiniteSumBound

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem indFun_one_eq_index₂ {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E] [CharZero E]
    (C : Subgroup G) [DecidablePred (· ∈ C)] (η : C →* Eˣ) : indFun C η 1 = (C.index : E) := by
  have hs : (∑ x : G, if h : x * 1 * x⁻¹ ∈ C then ((η ⟨x * 1 * x⁻¹, h⟩ : Eˣ) : E) else 0) =
      (Fintype.card G : E) := by
    rw [← Finset.card_univ, Finset.cast_card]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hm : x * 1 * x⁻¹ ∈ C := by simp
    rw [dif_pos hm]
    have e1 : (⟨x * 1 * x⁻¹, hm⟩ : C) = 1 := Subtype.ext (by simp)
    rw [e1, map_one, Units.val_one]
  rw [indFun, hs]
  have hc := C.index_mul_card
  rw [Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := C)] at hc
  have h0 : (Fintype.card C : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← hc, Nat.cast_mul]
  field_simp

theorem tS_const_of_finite {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) (m : ℕ)
    (hs : {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m}.Finite) (c : R) :
    tS pi S (fun _ => c) ch m = c * tS pi S (fun _ => (1 : R)) ch m := by
  rw [tS_eq_sum_toFinset pi S _ ch m hs, tS_eq_sum_toFinset pi S _ ch m hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem charP_subfield_fixedField {ka K : Type} [Field ka] [Field K] [Algebra ka K] (p : ℕ) [CharP ka p]
    (H : Subgroup (HE.GK K)) (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) : CharP ka' p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) p := charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)).injective p
  exact Subfield.charP ka' p

end FunctionFieldLFunctionRoots
end G
end PadicSections
