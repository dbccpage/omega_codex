import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Transcendence
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {c d : F} {Y : Type} [Field Y]
  [Algebra (RatFuncClosure F) Y] {z y : Y} {σ : HE.GK (RatFunc F) →* RingAut Y}
  {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)} {io : Y ≃ₐ[RatFuncClosure F] Y}

abbrev DicksonQuotientCoordW (io : Y ≃ₐ[RatFuncClosure F] Y) (z y : Y) : DicksonQuotientField io z y :=
  ⟨z + io z, IntermediateField.subset_adjoin _ _ (Or.inl rfl)⟩

abbrev DicksonQuotientCoordY (io : Y ≃ₐ[RatFuncClosure F] Y) (z y : Y) : DicksonQuotientField io z y :=
  ⟨y, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

theorem dicksonQuotientCoordY_sq_add_eq_aeval (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    DicksonQuotientCoordY io z y ^ 2 + DicksonQuotientCoordY io z y =
      aeval (DicksonQuotientCoordW io z y) (DicksonPolyRec (DicksonQuotientParam F c d) 21) := by
  apply Subtype.val_injective
  have h := sq_add_eq_dicksonPolyRec_eval_trace hG
  rw [← map_dicksonPolyRec, eval_map_algebraMap] at h
  have h2 := aeval_algHom_apply (DicksonQuotientField io z y).val (DicksonQuotientCoordW io z y)
    (DicksonPolyRec (DicksonQuotientParam F c d) 21)
  simp only [IntermediateField.coe_val] at h2
  push_cast
  rw [← h2]
  exact h

theorem dicksonQuotientCoordY_sq_add_eq_eval (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    DicksonQuotientCoordY io z y ^ 2 + DicksonQuotientCoordY io z y =
      (DicksonPolyRec (algebraMap (RatFuncClosure F) (DicksonQuotientField io z y) (DicksonQuotientParam F c d)) 21).eval
        (DicksonQuotientCoordW io z y) := by
  rw [← map_dicksonPolyRec, eval_map_algebraMap]
  exact dicksonQuotientCoordY_sq_add_eq_aeval hG

theorem dicksonQuotient_adjoin_coords_eq_top (io : Y ≃ₐ[RatFuncClosure F] Y) (z y : Y) :
    IntermediateField.adjoin (RatFuncClosure F) ({DicksonQuotientCoordW io z y, DicksonQuotientCoordY io z y} :
      Set (DicksonQuotientField io z y)) = ⊤ :=
  eq_top_iff.2 fun b _ => mem_adjoin_pair_of_adjoin_pair (K := RatFuncClosure F) (z + io z) y b

theorem transcendental_dicksonQuotientCoordW (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    Transcendental (RatFuncClosure F) (DicksonQuotientCoordW io z y) := by
  intro h
  exact transcendental_add_involution hG ((isAlgebraic_algHom_iff (DicksonQuotientField io z y).val
    Subtype.val_injective).2 h)

theorem dicksonQuotientCoordY_isAlgebraic (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    IsAlgebraic (IntermediateField.adjoin (RatFuncClosure F)
      ({DicksonQuotientCoordW io z y} : Set (DicksonQuotientField io z y))) (DicksonQuotientCoordY io z y) := by
  haveI : CharP Y 2 := charP_two_of_algebra_ratFuncClosure F Y
  haveI : CharP (DicksonQuotientField io z y) 2 :=
    charP_of_injective_ringHom (f := (algebraMap (RatFuncClosure F) (DicksonQuotientField io z y)).comp (algebraMap F (RatFuncClosure F)))
      ((algebraMap (RatFuncClosure F) _).injective.comp (algebraMap F (RatFuncClosure F)).injective) 2
  set L' := IntermediateField.adjoin (RatFuncClosure F) ({DicksonQuotientCoordW io z y} : Set (DicksonQuotientField io z y))
  have hmem : aeval (DicksonQuotientCoordW io z y) (DicksonPolyRec (DicksonQuotientParam F c d) 21) ∈ L' := by
    have h1 := Polynomial.aeval_mem_adjoin_singleton (RatFuncClosure F) (DicksonQuotientCoordW io z y)
      (p := DicksonPolyRec (DicksonQuotientParam F c d) 21)
    have h2 : Algebra.adjoin (RatFuncClosure F) {DicksonQuotientCoordW io z y} ≤ L'.toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (IntermediateField.subset_adjoin _ _ rfl))
    exact h2 h1
  let c' : L' := ⟨_, hmem⟩
  refine ⟨X ^ 2 - X - C c', (monic_X_pow_sub_X_sub_C 2 le_rfl c').ne_zero, ?_⟩
  rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C]
  change DicksonQuotientCoordY io z y ^ 2 - DicksonQuotientCoordY io z y -
    aeval (DicksonQuotientCoordW io z y) (DicksonPolyRec (DicksonQuotientParam F c d) 21) = 0
  rw [CharTwo.sub_eq_add (DicksonQuotientCoordY io z y ^ 2), dicksonQuotientCoordY_sq_add_eq_aeval hG, sub_self]

theorem isAlgebraic_adjoin_dicksonQuotientCoordW (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    Algebra.IsAlgebraic (IntermediateField.adjoin (RatFuncClosure F)
      ({DicksonQuotientCoordW io z y} : Set (DicksonQuotientField io z y))) (DicksonQuotientField io z y) := by
  set L' := IntermediateField.adjoin (RatFuncClosure F) ({DicksonQuotientCoordW io z y} : Set (DicksonQuotientField io z y))
  have hle : IntermediateField.adjoin (RatFuncClosure F) ({DicksonQuotientCoordW io z y, DicksonQuotientCoordY io z y} :
      Set (DicksonQuotientField io z y)) ≤
      (algebraicClosure L' (DicksonQuotientField io z y)).restrictScalars (RatFuncClosure F) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | hu)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨DicksonQuotientCoordW io z y, IntermediateField.subset_adjoin _ _ rfl⟩ : L'))
    · rw [Set.mem_singleton_iff] at hu; subst hu
      exact mem_algebraicClosure_iff.mpr (dicksonQuotientCoordY_isAlgebraic hG)
  rw [dicksonQuotient_adjoin_coords_eq_top] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hle IntermediateField.mem_top)⟩

theorem isFunField_dicksonQuotientField (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    IsFunField (RatFuncClosure F) (DicksonQuotientField io z y) := by
  classical
  refine ⟨⟨{DicksonQuotientCoordW io z y, DicksonQuotientCoordY io z y}, ?_⟩,
    ⟨DicksonQuotientCoordW io z y, transcendental_dicksonQuotientCoordW hG, isAlgebraic_adjoin_dicksonQuotientCoordW hG⟩, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]; exact dicksonQuotient_adjoin_coords_eq_top io z y
  · intro a ha
    exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one _ a
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral)))

end G
end PadicSections
