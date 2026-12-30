import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.ValuationSubrings
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.GenusZeroGenerator
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.DegreeOneResidues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlaceDivisorDegree

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem fp_val (hU : ∀ V : HPlace k L, ∃ t, IsUnif V t)
    (hDv : ∀ f : L, f ≠ 0 → ∃ D, IsDivOf k L f D) (a : L ≃ₐ[k] L) (P : HPlace k L)
    (hP : ∀ x, a x ∈ P.1 ↔ x ∈ P.1) (x : L) : P.1.valuation (a x) = P.1.valuation x := by
  have hh : ∀ x, x ∈ P.1 ↔ a.toRingEquiv x ∈ P.1 := fun x => (hP x).symm
  have hle := ValuationSubringImage₂.valuation_le_iff_map_of_mem_iff a.toRingEquiv hh
  have hlt := ValuationSubringImage₂.valuation_lt_one_iff_map_of_mem_iff a.toRingEquiv hh
  have ea : ∀ y, a.toRingEquiv y = a y := fun _ => rfl
  simp only [ea] at hle hlt
  obtain ⟨t, ht⟩ := hU P
  have hat : IsUnif P (a t) := by
    refine ⟨(hlt t).1 ht.1, fun y hy => ?_⟩
    have h1 : P.1.valuation (a.symm y) < 1 := (hlt (a.symm y)).2 (by simpa using hy)
    have h2 := (hle _ _).1 (ht.2 _ h1)
    simpa using h2
  have hvt : P.1.valuation (a t) = P.1.valuation t := le_antisymm (ht.2 _ hat.1) (hat.2 _ ht.1)
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨E, hE⟩ := hDv x hx0
  have e1 : P.1.valuation x = P.1.valuation (t ^ E P) := by rw [map_zpow₀]; exact hE P t ht
  have e2 : P.1.valuation (a x) = P.1.valuation (a (t ^ E P)) :=
    le_antisymm ((hle _ _).1 e1.le) ((hle _ _).1 e1.ge)
  rw [e2, map_zpow₀, map_zpow₀, hvt, e1, map_zpow₀]


theorem deg_nonneg (hdeg1 : ∀ V : HPlace k L, V.deg = 1) (D : HDiv k L) (hD : ∀ V, 0 ≤ D V) :
    0 ≤ D.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => by rw [hdeg1]; simpa using hD V

theorem zero_off (hdeg1 : ∀ V : HPlace k L, V.deg = 1) (E : HDiv k L) (hE0 : E.deg = 0)
    (hP : (PadicSections.O.DivisorPolePart₂ E).deg = 1) (P₀ : HPlace k L) (h0 : 1 ≤ E P₀) :
    ∀ V, V ≠ P₀ → E V ≤ 0 := by
  classical
  intro V hV
  by_contra hc
  push Not at hc
  let Ep : HDiv k L := Finsupp.mapRange (fun n : ℤ => max n 0) (by simp) E
  have hsplit : E = Ep - PadicSections.O.DivisorPolePart₂ E := by
    ext W
    simp only [Ep, PadicSections.O.DivisorPolePart₂, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply]
    omega
  have hEp : Ep.deg = 1 := by
    have := congrArg HDiv.deg hsplit
    rw [PadicSections.V.CPMove_deg_sub] at this
    omega
  let R : HDiv k L := Ep - Finsupp.single P₀ 1 - Finsupp.single V 1
  have hR : ∀ W, 0 ≤ R W := by
    intro W
    simp only [R, Ep, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.single_apply]
    by_cases h1 : P₀ = W
    · subst h1
      rw [if_pos rfl, if_neg hV]
      omega
    · rw [if_neg h1]
      by_cases h2 : V = W
      · subst h2; rw [if_pos rfl]; omega
      · rw [if_neg h2]; omega
  have hRd : R.deg = -1 := by
    simp only [R, PadicSections.V.CPMove_deg_sub, PadicSections.V.CPMove_deg_single, hdeg1, hEp]
    norm_num
  have := deg_nonneg hdeg1 R hR
  omega

end FixedPlaceDivisorDegree
end G
end PadicSections
