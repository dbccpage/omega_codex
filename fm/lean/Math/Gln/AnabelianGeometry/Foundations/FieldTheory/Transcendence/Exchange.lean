import Mathlib
noncomputable section
open Classical Cardinal
namespace PadicSections.G.MvA3
open IntermediateField

theorem isAlgebraic_adjoin_of_transcendental₂ {k F : Type} [Field k] [Field F] [Algebra k F] (a b : F)
    (ha : Algebra.IsAlgebraic k⟮a⟯ F) (hb : Transcendental k b) : Algebra.IsAlgebraic k⟮b⟯ F := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({a} : Set F)) F :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).mp ha
  have htr : Algebra.trdeg k F ≤ #({a} : Set F) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({a} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => b) := algebraicIndependent_unique_type_iff.mpr hb
  have hbas := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htr)
  have := hbas.isAlgebraic_field
  have hr : Set.range (fun _ : Unit => b) = {b} := Set.range_const
  rw [hr] at this
  exact this
end PadicSections.G.MvA3
