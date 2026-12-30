import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Cardinal

theorem exists_separating_transcendental₄ {k1 F1 : Type} [Field k1] [Field F1] [Algebra k1 F1] (hk : IsAlgClosed k1)
    (hF : IsFunField k1 F1) :
    ∃ t : F1, Transcendental k1 t ∧
      Algebra.IsSeparable (IntermediateField.adjoin k1 ({t} : Set F1)) F1 := by
  have := hk
  have : Algebra.EssFiniteType k1 F1 := IntermediateField.fg_top_iff.1 hF.1
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k1 F1
  obtain ⟨x, hx, halg⟩ := hF.2.1
  have hb : IsTranscendenceBasis k1 (fun _ : Unit => x) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨(algebraicIndependent_singleton_iff ()).2 hx, ?_⟩
    have h2 : Set.range (fun _ : Unit => x) = {x} := Set.range_const
    rw [h2, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact halg
  have hcard : #s = #Unit := hs.cardinalMk_eq hb
  have hc1 : s.card = 1 := by
    have : #s = 1 := by rw [hcard, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]
    rw [Cardinal.mk_fintype, Fintype.card_coe] at this
    exact_mod_cast this
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hc1
  refine ⟨t, ?_, by rw [Finset.coe_singleton] at hsep; exact hsep⟩
  have := hs.1.transcendental ⟨t, Finset.mem_singleton_self t⟩
  simpa using this

theorem cardinal_le_aleph0_of_isFunField {k1 F1 : Type} [Field k1] [Field F1] [Algebra k1 F1] [Countable k1]
    (hF : IsFunField k1 F1) : #F1 ≤ ℵ₀ := by
  obtain ⟨S, hS⟩ := hF.1
  have h1 : #F1 = #(⊤ : IntermediateField k1 F1) :=
    (Cardinal.mk_congr (IntermediateField.topEquiv (F := k1) (E := F1)).toEquiv).symm
  rw [h1, ← hS]
  refine (IntermediateField.cardinalMk_adjoin_le k1 _).trans ?_
  refine max_le (max_le (Cardinal.mk_le_aleph0) ?_) le_rfl
  exact (Cardinal.lt_aleph0_of_finite _).le

end UltralimitFunctionField
end G
end PadicSections
