import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.UnitCoefficientStatement

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open scoped IntermediateField.algebraAdjoinAdjoin
open Cardinal

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt]

theorem isAlgebraic_rationalBaseField_of_transcendental {y : Kt} (hK : B.IsFunField k0 Kt) (hy : Transcendental k0 y) :
    Algebra.IsAlgebraic (RationalBaseField₂ k0 y) Kt := by
  obtain ⟨-, ⟨x0, -, halg⟩, -⟩ := hK
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k0 ({x0} : Set Kt)) Kt :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  have htr : Algebra.trdeg k0 Kt ≤ #({x0} : Set Kt) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k0 ({x0} : Set Kt)
  have hind : AlgebraicIndependent k0 (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.2 hy
  have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (htr.trans (by simp))
  have := hb.isAlgebraic_field
  rw [Set.range_const] at this
  exact this

end InverseFrobeniusLinearOrders
end G
end PadicSections
