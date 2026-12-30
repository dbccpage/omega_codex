import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces

open Matrix
open scoped Classical ComplexOrder MatrixOrder

namespace GeneralLinearForms.LanglandsGroupStatements

theorem unitarization_by_averaging : UnitarisationStatement := by
  intro G _ d r hr
  have : Finite r.range := hr
  have := Fintype.ofFinite r.range
  have pd : (∑ s : r.range, s.1.valᴴ * s.1.val).PosDef :=
    posDef_sum Finset.univ_nonempty fun s _ => PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit s.1.isUnit)
  have inv : ∀ g, (r g).valᴴ * (∑ s : r.range, s.1.valᴴ * s.1.val) * (r g).val = ∑ s : r.range, s.1.valᴴ * s.1.val := fun g => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight ⟨r g, g, rfl⟩) _ _ fun s => ?_
    simp [mul_assoc]
  obtain ⟨y, ⟨P, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp pd.isStrictlyPositive
  refine ⟨P, fun g => mem_unitaryGroup_iff'.2 ?_⟩
  have h := inv g
  rw [e] at h
  have k : star (P⁻¹).val * star P.val = 1 := by rw [← star_mul, Units.mul_inv, star_one]
  calc star (P * r g * P⁻¹).val * (P * r g * P⁻¹).val
      = star (P⁻¹).val * ((r g).valᴴ * (star P.val * P.val) * (r g).val) * (P⁻¹).val := by
        simp only [Units.val_mul, star_mul, mul_assoc, star_eq_conjTranspose]
    _ = 1 := by rw [h, ← mul_assoc, k, one_mul, Units.mul_inv]

end GeneralLinearForms.LanglandsGroupStatements
