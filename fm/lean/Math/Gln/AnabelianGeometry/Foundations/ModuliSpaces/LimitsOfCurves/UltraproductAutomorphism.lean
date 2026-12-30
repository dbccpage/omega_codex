import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

namespace PadicSections
namespace G
namespace LabelledCurveModuli
namespace UltraproductAutomorphism
noncomputable section
variable {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)]

theorem null_eq (e : ∀ i, R i ≃+* R i) :
    UltralimitFunctionField.eventuallyZeroIdeal U R = (UltralimitFunctionField.eventuallyZeroIdeal U R).map (RingEquiv.piCongrRight e : (∀ i, R i) ≃+* ∀ i, R i) := by
  ext x
  rw [Ideal.mem_map_of_equiv]
  constructor
  · intro hx
    have hx' : ∀ᶠ i in (U : Filter ℕ), x i = 0 := hx
    refine ⟨(RingEquiv.piCongrRight e).symm x, ?_, RingEquiv.apply_symm_apply _ x⟩
    show ∀ᶠ i in (U : Filter ℕ), (RingEquiv.piCongrRight e).symm x i = 0
    filter_upwards [hx'] with i hi
    change (e i).symm (x i) = 0
    rw [hi, map_zero]
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ᶠ i in (U : Filter ℕ), y i = 0 := hy
    show ∀ᶠ i in (U : Filter ℕ), (RingEquiv.piCongrRight e) y i = 0
    filter_upwards [hy'] with i hi
    change e i (y i) = 0
    rw [hi, map_zero]

def upMap (e : ∀ i, R i ≃+* R i) : UltralimitFunctionField.UP U R ≃+* UltralimitFunctionField.UP U R :=
  Ideal.quotientEquiv _ _ (RingEquiv.piCongrRight e) (null_eq e)

theorem upMap_mk (e : ∀ i, R i ≃+* R i) (f : ∀ i, R i) :
    upMap (U := U) e (UltralimitFunctionField.mk U f) = UltralimitFunctionField.mk U fun i => e i (f i) := rfl

theorem upMap_symm_mk (e : ∀ i, R i ≃+* R i) (f : ∀ i, R i) :
    (upMap (U := U) e).symm (UltralimitFunctionField.mk U f) = UltralimitFunctionField.mk U fun i => (e i).symm (f i) := by
  rw [RingEquiv.symm_apply_eq, upMap_mk]
  congr 1; funext i; exact ((e i).apply_symm_apply (f i)).symm

end
end UltraproductAutomorphism
end LabelledCurveModuli
end G
end PadicSections
