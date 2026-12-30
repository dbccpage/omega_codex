import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u

namespace PadicSections
namespace Y

open B

theorem isAlgebraic_adjoin_of_transcendental₉ {K' F : Type u} [Field K'] [Field F] [Algebra K' F]
    (hF : IsFunField K' F) {s : F} (hs : Transcendental K' s) (a : F) :
    IsAlgebraic (Algebra.adjoin K' ({s} : Set F)) a := by
  obtain ⟨x, -, halg⟩ := hF.2.1
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin K' ({x} : Set F)) F :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have h2 : Algebra.trdeg K' F ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk K' ({x} : Set F)
    rwa [Cardinal.mk_singleton] at this
  have hi : AlgebraicIndependent K' (fun _ : PUnit.{u+1} => s) :=
    algebraicIndependent_unique_type_iff.2 hs
  have hb : IsTranscendenceBasis K' (fun _ : PUnit.{u+1} => s) :=
    hi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [Cardinal.mk_punit]; exact h2)
  have h3 := hb.isAlgebraic
  rw [Set.range_const] at h3
  exact h3.isAlgebraic a

end Y
end PadicSections
