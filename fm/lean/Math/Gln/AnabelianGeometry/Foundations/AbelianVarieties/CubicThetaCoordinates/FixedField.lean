import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.FirstClause
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PurelyInseparableBound
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def AutomorphismFixedField₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (σ : Ω ≃ₐ[K] Ω) :
    IntermediateField K Ω where
  carrier := {a | σ a = a}
  mul_mem' := by
    intro a b ha hb
    show σ (a * b) = a * b
    rw [map_mul, show σ a = a from ha, show σ b = b from hb]
  add_mem' := by
    intro a b ha hb
    show σ (a + b) = a + b
    rw [map_add, show σ a = a from ha, show σ b = b from hb]
  algebraMap_mem' := fun c => σ.commutes c
  inv_mem' := by
    intro a ha
    show σ a⁻¹ = a⁻¹
    rw [map_inv₀, show σ a = a from ha]

theorem lift_fixes_rational_functions {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (σ : Ω ≃ₐ[K] Ω) (L : IntermediateField K Ω) (hσL : ∀ c ∈ L, σ c = c) :
    ∀ f ∈ C.FunctionSubfieldOver L, (C.lift σ).σ f = f := by
  have hσ := hC.2.2.2.2.2.2.1 σ
  have hle : C.FunctionSubfieldOver L ≤ RingHom.eqLocusField ((C.lift σ).σ : C.F →+* C.F) (RingHom.id C.F) := by
    unfold Cv.FunctionSubfieldOver
    rw [Subfield.closure_le]
    rintro f (hf | ⟨a, ha, rfl⟩)
    · exact hσ.2 f hf
    · show (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
      rw [hσ.1 a, hσL a ha]
  intro f hf
  exact hle hf

theorem pointField_le_fixedField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (σ : Ω ≃ₐ[K] Ω) (L : IntermediateField K Ω) (hσL : ∀ c ∈ L, σ c = c) (V : C.CurvePlace₂)
    (hV : C.gp σ V = V) : C.ptF L V ≤ AutomorphismFixedField₂ σ := by
  have hσ := hC.2.2.2.2.2.2.1 σ
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro a (ha | ⟨f, hf, hfV, rfl⟩)
  · exact hσL a ha
  · show σ (C.vl V f) = C.vl V f
    rw [← placeValue_gp_lift C σ hσ V f, hV, lift_fixes_rational_functions C hC σ L hσL f hf]

end PadicSections.G.Mv
