import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.MonogenicTransport
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.ResidueTransport
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem galoisExtTransferToClosure_holds : GaloisExtTransferToClosure := by
  intro K3 k3 E _ _ _ _ _ _ _ halg y Fs hT
  obtain ⟨Kt, hfin, hgal, hfun, ⟨tht, hmd⟩, hss⟩ := hT
  haveI : Algebra.IsAlgebraic K3 Kt := Algebra.IsAlgebraic.of_finite K3 Kt
  let φ : Kt →ₐ[K3] AlgebraicClosure K3 := IsAlgClosed.lift
  let Kt' : IntermediateField K3 (AlgebraicClosure K3) := φ.fieldRange
  let e : Kt ≃ₐ[K3] Kt' := AlgEquiv.ofInjectiveField φ
  let σ : Kt ≃ₐ[k3] Kt' := e.restrictScalars k3
  have hy : σ (algebraMap K3 Kt y) = algebraMap K3 Kt' y := e.commutes y
  refine ⟨Kt', LinearEquiv.finiteDimensional e.toLinearEquiv, ?_, ?_, ⟨σ tht, ?_⟩, ?_⟩
  · rw [← hy]; exact isGalois_adjoin_simple_algEquiv σ _ hgal
  · exact B.UnivA.isFunField_transfer (RingEquiv.refl k3) σ.toRingEquiv
      (fun c => σ.commutes c) hfun
  · rw [← hy]; exact MD_algEquiv_map σ _ Fs tht hmd
  · rw [← hy]; exact card_residueField_eq_of_mem_SS_map σ _ Fs _ hss

end KummerReductionSourceData
end G
end PadicSections
