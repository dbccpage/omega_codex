import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.NormDivisor
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Defs

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.H PadicSections.B

theorem divisorOfNormFormula_holds : PadicSections.G.FunctionFieldLFunctionRoots.DivisorOfNormFormula := by
  intro ka K _ _ _ _ hF K1 hfd hsep ka1 _ _ _ hF1
  haveI := hfd
  haveI := hsep
  haveI : Fact (B.IsFunField ka K) := ⟨hF⟩
  let cv : B.HPlace ka1 K1 → B.HPlace ka K1 := fun w =>
    ⟨w.1, fun c => algebraMap_mem_valuationSubring_of_finite₃ w.1 c, w.2.2⟩
  let cv' : B.HPlace ka K1 → B.HPlace ka1 K1 := fun Q =>
    ⟨Q.1, fun c => algebraMap_mem_valuationSubring_of_finite₃ Q.1 c, Q.2.2⟩
  have hU : ∀ Q : B.HPlace ka K1, ∃ t : K1, B.IsUnif Q t := fun Q =>
    PadicSections.Y.exists_isUnif_of_isFunField₆ hF1 (cv' Q)
  refine ⟨fun w => LNormA_res (F' := K) (cv w), fun w => RelativeResidueDegree (F' := K) (k := ka) (cv w),
    fun w => rfl, ?_, ?_⟩
  · intro w
    have hc := card_residueField_restrict (F' := K) (cv w)
    by_cases hfin : Finite (IsLocalRing.ResidueField (LNormA_res (F' := K) (cv w)).1)
    · have hw : Finite (IsLocalRing.ResidueField w.1) := by
        have h0 : Nat.card (IsLocalRing.ResidueField (cv w).1) ≠ 0 := by
          rw [hc]; exact pow_ne_zero _ Nat.card_pos.ne'
        exact Nat.finite_of_card_ne_zero h0
      rw [card_pow_deg_eq_card_residueField w hw, pow_mul, card_pow_deg_eq_card_residueField _ hfin]
      exact hc
    · have hw : ¬ Finite (IsLocalRing.ResidueField w.1) := fun h =>
        hfin (finite_residueField_restrict (F' := K) (cv w) h)
      rw [place_deg_eq_zero_of_infinite_residueField w hw, place_deg_eq_zero_of_infinite_residueField _ hfin]
      simp
  · intro b hb D1 hD1
    have hinj : Function.Injective cv := fun w1 w2 h =>
      Subtype.ext (congrArg (fun Q : B.HPlace ka K1 => Q.1) h)
    have hD : B.IsDivOf ka K1 b (D1.mapDomain cv) := by
      intro Q t ht
      have e : (D1.mapDomain cv) Q = D1 (cv' Q) := by
        show (D1.mapDomain cv) (cv (cv' Q)) = _
        rw [Finsupp.mapDomain_apply_of_injective hinj]
      rw [e]
      exact hD1 (cv' Q) t ht
    have h := isDivOf_algebraNorm (F' := K) hU b hb (D1.mapDomain cv) hD
    rw [Finsupp.sum_mapDomain_index] at h
    · exact h
    · intro Q
      simp
    · intro Q n m
      rw [add_mul, Finsupp.single_add]

end FunctionFieldLFunctionRoots
end G
end PadicSections
