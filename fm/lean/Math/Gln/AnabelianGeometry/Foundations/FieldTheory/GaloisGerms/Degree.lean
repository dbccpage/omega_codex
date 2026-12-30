import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.FixedField
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.ActionStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]

def BaseGermEquivFixedField {R0 F0 : Subfield (UP U Om)} (hle : F0 ≤ R0) (FP : Subfield R0)
    (hP : ∀ x : R0, x ∈ FP ↔ (x : UP U Om) ∈ F0) : F0 ≃+* FP where
  toFun f := ⟨Subfield.inclusion hle f, (hP _).2 f.2⟩
  invFun y := ⟨((y : R0) : UP U Om), (hP _).1 y.2⟩
  left_inv f := rfl
  right_inv y := rfl
  map_mul' a b := rfl
  map_add' a b := rfl

theorem germExtensionDegree_holds : GermExtensionDegree (U := U) (Nb := Nb) (Om := Om) := by
  intro M dg d R ys R0 F0 hle hH
  obtain ⟨hG, hinv, ⟨C, hyC⟩, hys, hR, hF1, hF2⟩ := hH
  obtain ⟨hd, i0, hc0, hiso⟩ := exists_eventually_galoisGroup_mulEquiv hG
  haveI : Finite (M i0 ≃ₐ[Nb i0] M i0) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype (M i0 ≃ₐ[Nb i0] M i0) := Fintype.ofFinite _
  have hφ := eventually_galoisGroupComparisonMap_mul (M := M) i0 hiso
  letI := GermMulSemiringAction (GaloisGroupComparisonMap i0) R0 hR hinv hφ
  haveI := germ_action_faithful i0 R0 hR hinv hφ ys hyC hys hiso
  have hfr := FixedPoints.finrank_eq_card (M i0 ≃ₐ[Nb i0] M i0) R0
  rw [Fintype.card_eq_nat_card, hc0] at hfr
  have hP := germ_action_fixedField i0 R0 F0 hR hinv hφ (hG.mono fun i h => ⟨h.1, h.2.1⟩) hiso hF1 hF2
  letI : Algebra F0 R0 := (Subfield.inclusion hle).toAlgebra
  rw [← hfr]
  exact Algebra.finrank_eq_of_equiv_equiv (BaseGermEquivFixedField hle _ hP) (RingEquiv.refl R0) (by ext f; rfl)

end UltralimitFunctionField
end G
end PadicSections
