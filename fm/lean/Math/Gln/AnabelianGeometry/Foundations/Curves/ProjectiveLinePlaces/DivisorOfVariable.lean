import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlacesOffCusps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorLemmas

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace CoordinateDivisorAndNorm

open B

section Div

variable {k : Type} [Field k]

theorem unif_eq {F : Type} [Field F] [Algebra k F] {V : HPlace k F} {t t' : F} (ht : IsUnif V t)
    (ht' : IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem div_X [IsAlgClosed k] {V0 Vi : HPlace k (RatFunc k)} (h0 : OverPt (some 0) V0)
    (hi : OverPt none Vi) :
    IsDivOf k (RatFunc k) RatFunc.X (Finsupp.single V0 1 - Finsupp.single Vi 1) := by
  intro V t ht
  have hne : V0 ≠ Vi := fun h => by
    rw [h] at h0
    exact absurd (RationalPlacesOverPoints.over_inj h0 hi) (by simp)
  obtain ⟨x, hx⟩ := RationalPlacesOverPoints.over_all V
  cases x with
  | none =>
    have hV : V = Vi := place_over_point_unique _ _ _ _ hx hi
    subst hV
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
    have hu := isUnif_inv_X_of_overPt_infty V hx
    rw [← unif_eq hu ht, map_inv₀]
    norm_num
  | some c =>
    by_cases hc : c = 0
    · subst hc
      have hV : V = V0 := place_over_point_unique _ _ _ _ hx h0
      subst hV
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
      have hu := isUnif_X_sub_C_of_overPt V 0 hx
      simp only [map_zero, sub_zero] at hu
      rw [← unif_eq hu ht]
      norm_num
    · have h1 : V ≠ V0 := fun h => hc (Option.some_injective _ (RationalPlacesOverPoints.over_inj hx (h ▸ h0)))
      have h2 : V ≠ Vi := fun h => absurd (RationalPlacesOverPoints.over_inj hx (h ▸ hi)) (by simp)
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
      have := valuation_X_sub_C_eq_one_of_ne V c 0 hx (Ne.symm hc)
      simp only [map_zero, sub_zero] at this
      rw [this]
      simp

end Div

end CoordinateDivisorAndNorm
end HR
end G
end PadicSections
