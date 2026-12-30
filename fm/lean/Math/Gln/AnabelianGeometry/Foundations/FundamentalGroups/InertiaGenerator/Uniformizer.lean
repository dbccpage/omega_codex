import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.DecompositionGroupOrder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.ValueAtPoint
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H

theorem exists_uniformizer_pow_card_decomposition {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra L E]
    [Algebra k E] [IsScalarTower k L E] [IsAlgClosed k] (hL : IsFunField k L)
    [FiniteDimensional L E] [IsGalois L E] (W : ValuationSubring E) (hW : W ≠ ⊤)
    (hk : ∀ c : k, algebraMap k E c ∈ W) (V : HPlace k L) (hV : W.comap (algebraMap L E) = V.1)
    {t : L} (ht : IsUnif V t) :
    ∃ π : E, π ≠ 0 ∧ W.valuation π < 1 ∧
      (∀ y : E, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j) ∧
      W.valuation (algebraMap L E t) = W.valuation π ^ Nat.card (valuationDecompositionGroup (F' := L) W) ∧
      (∀ w ∈ W, ∃ c : k, W.valuation (w - algebraMap k E c) < 1) := by
  have hE : IsFunField k E := isFunField_of_finiteDimensional₅ hL
  let Q : HPlace k E := ⟨W, hk, hW⟩
  obtain ⟨-, hU, hD, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨π, hπ⟩ := hU Q
  have hπ0 : π ≠ 0 := fun h => Voc_unif_ne_zero Q hπ (by rw [h, map_zero])
  letI : Algebra V.1 E := ((algebraMap L E).comp V.1.subtype).toAlgebra
  haveI : IsScalarTower V.1 L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsDiscreteValuationRing V.1 := place_isDiscreteValuationRing₂ hL V
  have hQ : LNormA_res (F' := L) Q = V := Subtype.ext hV
  refine ⟨π, hπ0, hπ.1, fun y hy => ?_, ?_, fun w hw => PadicSections.K.RDiscC4_res (hdeg Q) hw⟩
  · obtain ⟨D, hDy⟩ := hD y hy
    exact ⟨D Q, hDy Q π hπ⟩
  · rw [card_decompositionGroup_place_above V hE Q hQ]
    have := valuation_uniformizer_eq_pow_ramificationIdx V ht (heightOnePrimeOfPlaceAbove V Q hQ) (tQ := π) (by rw [placeAboveOfHeightOnePrime_v]; exact hπ)
    rw [placeAboveOfHeightOnePrime_v] at this
    exact this

end G
end PadicSections
