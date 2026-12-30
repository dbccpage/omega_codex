import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace PadicSections
namespace B

section
variable (k : Type) [Field k] [CharZero k] (F : Type) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def Bridge_place : HPlace k F ≃ AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F := Equiv.refl _

noncomputable def Bridge_div : HDiv k F ≃+ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F := AddEquiv.refl _

end

def PlaceDegreeOneOfAlgClosed : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (V : HPlace k F), V.deg = 1

def PlaceHasUniformizer : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (V : HPlace k F), ∃ t : F, IsUnif V t


section Glue
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

omit [CharZero k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] in
theorem Bridge_isUnif_iff (V : HPlace k F) (t : F) :
    IsUnif V t ↔ AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (Bridge_place k F V) t := by
  constructor
  · intro ht
    exact ⟨fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero]), ht.1, ht.2⟩
  · intro ht
    exact ⟨ht.2.1, ht.2.2⟩

theorem Bridge_ord_eq (h2 : PlaceHasUniformizer) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D)
    (V : HPlace k F) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord (Bridge_place k F V) f = D V := by
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  obtain ⟨t0, ht0⟩ := h2 k F V
  have hex : ∃ n : ℤ, ∃ t : F, AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (Bridge_place k F V) t ∧
      (Bridge_place k F V).1.valuation f = (Bridge_place k F V).1.valuation t ^ n :=
    ⟨D V, t0, (Bridge_isUnif_iff V t0).1 ht0, hD V t0 ht0⟩
  rw [dif_pos hex]
  obtain ⟨t, ht, hv⟩ := hex.choose_spec
  have ht' : IsUnif V t := (Bridge_isUnif_iff V t).2 ht
  have h3 : V.1.valuation f = V.1.valuation t ^ D V := hD V t ht'
  change V.1.valuation f = V.1.valuation t ^ hex.choose at hv
  rw [h3] at hv
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht.1)
  exact ((zpow_right_strictAnti₀ h0 ht.2.1).injective hv).symm

theorem Bridge_deg (h1 : PlaceDegreeOneOfAlgClosed) [IsAlgClosed k] (D : HDiv k F) :
    HDiv.deg D = (Finsupp.liftAddHom fun _ : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F => AddMonoidHom.id ℤ)
      (Bridge_div k F D) := by
  unfold HDiv.deg
  rw [Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun V _ => ?_
  rw [h1 k F V]
  simp

end Glue

end B
end PadicSections
