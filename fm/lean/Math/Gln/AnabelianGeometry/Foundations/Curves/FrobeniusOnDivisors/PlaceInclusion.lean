import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.PlaceStabilizerOpen
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem place_eq_of_le_of_isAlgClosed {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hL : B.IsFunField k L)
    {y' y : B.HPlace k L} (h : ∀ f, f ∈ y'.1 → f ∈ y.1) : y' = y := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k L hL
  exact place_eq_of_le₃ hu hdiv y' y (fun f hf => h f hf)

theorem rp_up_of_reduction {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {x : B.HPlace κ F} {y : B.HPlace k L}
    (hup : x.1.comap (algebraMap L F) = y.1) : rp x = y := by
  refine place_eq_of_le_of_isAlgClosed hL fun f hf => ?_
  have h1 := (hR.2.2.2.2.1 x f hf).1
  rw [← hup]; exact h1

theorem rp_of_vl {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {x : B.HPlace κ F} {y : B.HPlace k L}
    (hx : ∀ f : L, algebraMap L F f ∈ x.1 ∧ (vl x (algebraMap L F f) ∈ w ↔ f ∈ y.1)) : rp x = y := by
  refine place_eq_of_le_of_isAlgClosed hL fun f hf => ?_
  exact ((hx f).2).1 (hR.2.2.2.2.1 x f hf).2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
