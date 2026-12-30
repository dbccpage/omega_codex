import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem isTranscendenceBasis_of_isAlgebraic_adjoin₂ {x : F} (hx : Transcendental κ x) (ha : Algebra.IsAlgebraic κ⟮x⟯ F) :
    IsTranscendenceBasis κ (fun _ : Unit => x) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨(algebraicIndependent_singleton_iff (x := fun _ : Unit => x) ()).mpr hx, ?_⟩
  rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  exact ha

theorem trdeg_eq_one_of_isAlgebraic_adjoin₂ {x : F} (hx : Transcendental κ x) (ha : Algebra.IsAlgebraic κ⟮x⟯ F) :
    Algebra.trdeg κ F = 1 := by
  rw [← (isTranscendenceBasis_of_isAlgebraic_adjoin₂ hx ha).cardinalMk_eq_trdeg]; simp

theorem isAlgebraic_adjoin_of_transcendental₆ (hF : PadicSections.B.IsFunField κ F) {y : F} (hy : Transcendental κ y) :
    Algebra.IsAlgebraic κ⟮y⟯ F := by
  obtain ⟨x, hx, ha⟩ := hF.2.1
  have ht := trdeg_eq_one_of_isAlgebraic_adjoin₂ hx ha
  have hyb : IsTranscendenceBasis κ (fun _ : Unit => y) :=
    ((algebraicIndependent_singleton_iff (x := fun _ : Unit => y) ()).mpr hy).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [ht]; simp)
  have := hyb.isAlgebraic_field
  rwa [Set.range_const] at this

theorem exists_separating_transcendental₃ [PerfectField κ] (hF : PadicSections.B.IsFunField κ F) :
    ∃ x : F, Transcendental κ x ∧ Algebra.IsSeparable κ⟮x⟯ F := by
  have : Algebra.EssFiniteType κ F := IntermediateField.fg_top_iff.mp hF.1
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField κ F
  obtain ⟨x, hx, ha⟩ := hF.2.1
  have h1 : Cardinal.mk s = 1 := by rw [hs.cardinalMk_eq_trdeg, trdeg_eq_one_of_isAlgebraic_adjoin₂ hx ha]
  have h2 : s.card = 1 := by
    have := h1; rw [Cardinal.mk_coe_finset] at this; exact_mod_cast this
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h2
  refine ⟨y, hs.1.transcendental ⟨y, Finset.mem_singleton_self y⟩, ?_⟩
  rw [Finset.coe_singleton] at hsep
  exact hsep

end PadicSections.G
