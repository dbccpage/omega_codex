import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.LocalForms
import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.IdeleQuotient

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_principalCongruenceIdeles_of_valuation_sub_one (M : B.HDiv ka K) (h : Ide ka K)
    (h1 : ∀ w : B.HPlace ka K, w.1.valuation ((h : B.HPlace ka K → Kˣ) w : K) = 1)
    (h2 : ∀ w : B.HPlace ka K, w.1.valuation (((h : B.HPlace ka K → Kˣ) w : K) - 1) < 1) :
    h ∈ principalMulCongruenceIdeles ka K M :=
  Subgroup.subset_closure (Or.inr ⟨h1, fun w _ => h2 w⟩)

theorem valuation_localUnitIdeleOfResidue (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) (w : B.HPlace ka K) :
    w.1.valuation (((localUnitIdeleOfResidue v r : Ide ka K) : B.HPlace ka K → Kˣ) w : K) = 1 := by
  by_cases hw : w = v
  · subst hw
    simp only [localUnitIdeleOfResidue, Function.update_self, Units.val_mk0]
    exact valuation_resLift_unit w r
  · simp [localUnitIdeleOfResidue, Function.update_of_ne hw]

theorem loc_isLocU (v : B.HPlace ka K) (r : (PlaceResidueField ka K v)ˣ) : IsLocU v (localUnitIdeleOfResidue v r) :=
  ⟨fun w hw => by simp [localUnitIdeleOfResidue, Function.update_of_ne hw], valuation_localUnitIdeleOfResidue v r v⟩

theorem valuation_mul_inv_sub_one_lt_one (w : B.HPlace ka K) (X Y : K) (hY : w.1.valuation Y = 1)
    (h : w.1.valuation (X - Y) < 1) : w.1.valuation (X * Y⁻¹ - 1) < 1 := by
  have hY0 : Y ≠ 0 := by intro h0; rw [h0, map_zero] at hY; exact zero_ne_one hY
  rw [show X * Y⁻¹ - 1 = (X - Y) * Y⁻¹ by field_simp, map_mul, map_inv₀, hY, inv_one, mul_one]
  exact h

def localResidueCharacter (M : B.HDiv ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (hcH : ∀ h ∈ principalMulCongruenceIdeles ka K M, ch h = 1) (v : B.HPlace ka K) : (PlaceResidueField ka K v)ˣ →* (PadicAlgCl l)ˣ where
  toFun r := ch (localUnitIdeleOfResidue v r)
  map_one' := by
    apply hcH
    apply mem_principalCongruenceIdeles_of_valuation_sub_one M _ (valuation_localUnitIdeleOfResidue v 1)
    intro w
    by_cases hw : w = v
    · subst hw
      simp only [localUnitIdeleOfResidue, Function.update_self, Units.val_mk0, Units.val_one]
      have := valuation_resLift_residue_sub_lt_one w 1
      rwa [map_one, OneMemClass.coe_one] at this
    · simp [localUnitIdeleOfResidue, Function.update_of_ne hw]
  map_mul' r s := by
    have hmem : localUnitIdeleOfResidue v (r * s) * (localUnitIdeleOfResidue v r * localUnitIdeleOfResidue v s)⁻¹ ∈ principalMulCongruenceIdeles ka K M := by
      apply mem_principalCongruenceIdeles_of_valuation_sub_one M
      · intro w
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
          Units.val_inv_eq_inv_val, map_mul, map_inv₀, valuation_localUnitIdeleOfResidue]
        simp
      · intro w
        by_cases hw : w = v
        · subst hw
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
            Units.val_inv_eq_inv_val, localUnitIdeleOfResidue, Function.update_self, Units.val_mk0]
          show w.1.valuation (resLift w ((r : PlaceResidueField ka K w) * (s : PlaceResidueField ka K w)) *
            (resLift w (r : PlaceResidueField ka K w) * resLift w (s : PlaceResidueField ka K w))⁻¹ - 1) < 1
          exact valuation_mul_inv_sub_one_lt_one w _ _ (by rw [map_mul, valuation_resLift_unit, valuation_resLift_unit, mul_one])
            (valuation_resLift_mul_sub_lt_one w _ _)
        · simp [localUnitIdeleOfResidue, Function.update_of_ne hw]
    have := hcH _ hmem
    rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at this
    exact this

end FunctionFieldLFunctionRoots
end G
end PadicSections
