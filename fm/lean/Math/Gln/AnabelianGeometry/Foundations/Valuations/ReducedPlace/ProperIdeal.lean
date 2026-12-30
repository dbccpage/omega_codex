import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.ImageRing

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceIdealProper

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem mem_residueDiscIdeal_iff (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) (r : ReducedImageSubring D i) :
    r ∈ ReducedImageIdeal D i W hW ↔ ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i, congruentToMaximalConstant W.1 (cH l a) u x ∧
      (((r : ReducedImageSubring D i) : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ := Iff.rfl

theorem coe_one_reducedImageSubring (D : Dat l a u) (i : Fin n) :
    (((1 : ReducedImageSubring D i) : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) = 1 := by
  rw [OneMemClass.coe_one, OneMemClass.coe_one]

theorem reducedPlaceIdeal_Ir_ne_top (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) : ReducedImageIdeal D i W hW ≠ ⊤ := by
  intro h
  have h1m : (1 : ReducedImageSubring D i) ∈ ReducedImageIdeal D i W hW := by rw [h]; exact Submodule.mem_top
  obtain ⟨x, hx, hm, e⟩ := (mem_residueDiscIdeal_iff D i W hW 1).1 h1m
  have e1 : ps D ⟨x, hx.1⟩ = 1 := by rw [← e, coe_one_reducedImageSubring]
  have hx1 : x - 1 ∈ ResidueDiscSubring D i := (ResidueDiscSubring D i).sub_mem hx (ResidueDiscSubring D i).one_mem
  have hj : ps D ⟨x - 1, hx1.1⟩ = 0 := by
    have e2 : (⟨x - 1, hx1.1⟩ : D.w) = ⟨x, hx.1⟩ - 1 := Subtype.ext rfl
    rw [e2, map_sub, map_one, e1, sub_self]
  have hv := w_lt_of D _ hx1.1 hj
  have hm1 := kc D i W hW _ hx1 hv
  have := congruentToMaximalConstant_add hm (congruentToMaximalConstant_neg hm1)
  have e3 : x + -(x - 1) = 1 := by ring
  rw [e3] at this
  exact not_congruentToMaximalConstant_one (h1 W) this

end ReducedPlaceIdealProper
end G
end PadicSections
