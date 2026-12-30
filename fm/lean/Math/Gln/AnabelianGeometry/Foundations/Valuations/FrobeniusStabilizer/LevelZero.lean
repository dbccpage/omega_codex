import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement

noncomputable section

namespace PadicSections
namespace G

theorem levelZeroGroupEqFixing_holds : LevelZeroGroupEqFixing := by
  intro K _ l D m
  unfold HE.GLa
  congr 1
  apply sup_eq_left.mpr
  unfold HE.adjRoots
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [pow_zero, pow_one, Set.mem_setOf_eq] at hx
  rw [hx]; exact one_mem _

theorem inertialAtTopTrivial_holds : InertialAtTopTrivial := by
  intro E _ g hg
  apply AlgEquiv.ext
  intro a
  rw [AlgEquiv.one_apply]
  by_contra hne
  have hb : g a - a ≠ 0 := sub_ne_zero.mpr hne
  have hlt := hg.2 a trivial
  let u : (⊤ : ValuationSubring (HE.Cl E))ˣ :=
    ⟨⟨g a - a, trivial⟩, ⟨(g a - a)⁻¹, trivial⟩, Subtype.ext (mul_inv_cancel₀ hb),
      Subtype.ext (inv_mul_cancel₀ hb)⟩
  have h1 := ValuationSubring.valuation_unit (⊤ : ValuationSubring (HE.Cl E)) u
  have : ((u : (⊤ : ValuationSubring (HE.Cl E))) : HE.Cl E) = g a - a := rfl
  rw [this] at h1
  rw [h1] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections

end
