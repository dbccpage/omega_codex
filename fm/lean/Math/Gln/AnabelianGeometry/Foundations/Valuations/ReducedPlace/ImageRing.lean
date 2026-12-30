import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.ResidueDiscRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.DistinctResidues

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceImageRing

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem congruentToMaximalConstant_tM_sub_cM (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (be : Option (HE.Cl K)) (hbe : Over l a be W') (c : HE.Cl K) (hc : c ∈ u)
    (hred : redPt u be = some (res u c hc)) : congruentToMaximalConstant W'.1 (cH l a) u (tM l a - cM l a c) := by
  cases be with
  | none => exact absurd hred (by simp [redPt])
  | some c' =>
    by_cases hc' : c' ∈ u
    · rw [redSome u c' hc'] at hred
      have he : res u c' hc' = res u c hc := Option.some_inj.1 hred
      refine ⟨c' - c, ?_, ?_⟩
      · have h0 : IsLocalRing.residue u ⟨c' - c, u.sub_mem hc' hc⟩ = 0 := by
          rw [show (⟨c' - c, u.sub_mem hc' hc⟩ : u) = ⟨c', hc'⟩ - ⟨c, hc⟩ from rfl, map_sub]
          exact sub_eq_zero.2 he
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
        exact h0
      · have := over_some hbe
        rw [show tM l a - cM l a c - cH l a (c' - c) = tM l a - cM l a c' by
          rw [map_sub]; simp only [constantHom_apply₃]; ring]
        exact this
    · rw [redNot u c' hc'] at hred
      exact absurd hred (by simp)

theorem congruentToMaximalConstant_tM_inv (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (be : Option (HE.Cl K)) (hbe : Over l a be W') (hred : redPt u be = none) :
    congruentToMaximalConstant W'.1 (cH l a) u (tM l a)⁻¹ := by
  cases be with
  | none =>
    have ht := over_none hbe
    have h0t : 0 < W'.1.valuation (tM l a) :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 tM_ne_zero))
    refine ⟨0, by rw [Valuation.map_zero]; exact zero_lt_one, ?_⟩
    rw [map_zero, sub_zero, map_inv₀]; exact (inv_lt_one₀ h0t).2 ht
  | some c' =>
    by_cases hc' : c' ∈ u
    · rw [redSome u c' hc'] at hred; exact absurd hred (by simp)
    · have hc0 : c' ≠ 0 := fun h0 => hc' (h0 ▸ u.zero_mem)
      refine ⟨c'⁻¹, ?_, inv_cong (h1 W') hc0 (over_some hbe)⟩
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff]
      exact Or.inr hc'

end ReducedPlaceImageRing
end G
end PadicSections

namespace PadicSections
namespace G
namespace ReducedPlaceImageRing

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def ps (D : Dat l a u) : D.w →+* AlgebraicClosure (RatFunc (ClosureResidueField u)) := D.j.comp (IsLocalRing.residue D.w)

def ReducedImageSubring (D : Dat l a u) (i : Fin n) : Subring (MarkedLineTower l (abar u a)) where
  carrier := {r | ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i,
    ((r : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩}
  zero_mem' := ⟨0, (ResidueDiscSubring D i).zero_mem, by
    rw [show (⟨0, (ResidueDiscSubring D i).zero_mem.1⟩ : D.w) = 0 from rfl, map_zero]; rfl⟩
  one_mem' := ⟨1, (ResidueDiscSubring D i).one_mem, by
    rw [show (⟨1, (ResidueDiscSubring D i).one_mem.1⟩ : D.w) = 1 from rfl, map_one]; rfl⟩
  add_mem' := by
    rintro r r' ⟨x, hx, e⟩ ⟨x', hx', e'⟩
    refine ⟨x + x', (ResidueDiscSubring D i).add_mem hx hx', ?_⟩
    rw [show (⟨x + x', ((ResidueDiscSubring D i).add_mem hx hx').1⟩ : D.w) = ⟨x, hx.1⟩ + ⟨x', hx'.1⟩ from rfl, map_add, ← e, ← e']
    rfl
  mul_mem' := by
    rintro r r' ⟨x, hx, e⟩ ⟨x', hx', e'⟩
    refine ⟨x * x', (ResidueDiscSubring D i).mul_mem hx hx', ?_⟩
    rw [show (⟨x * x', ((ResidueDiscSubring D i).mul_mem hx hx').1⟩ : D.w) = ⟨x, hx.1⟩ * ⟨x', hx'.1⟩ from rfl, map_mul, ← e, ← e']
    rfl
  neg_mem' := by
    rintro r ⟨x, hx, e⟩
    refine ⟨-x, (ResidueDiscSubring D i).neg_mem hx, ?_⟩
    rw [show (⟨-x, ((ResidueDiscSubring D i).neg_mem hx).1⟩ : D.w) = -⟨x, hx.1⟩ from rfl, map_neg, ← e]
    rfl

theorem mem_reducedImageSubring (D : Dat l a u) (i : Fin n) (r : MarkedLineTower l (abar u a)) :
    r ∈ ReducedImageSubring D i ↔ ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i,
      ((r : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ := Iff.rfl

theorem coe_mul_reducedImageSubring (D : Dat l a u) (i : Fin n) (c r : ReducedImageSubring D i) :
    (((c * r : ReducedImageSubring D i) : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
      ((c : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) * ((r : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) := rfl

def ReducedImageIdeal (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) : Ideal (ReducedImageSubring D i) where
  carrier := {r | ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i, congruentToMaximalConstant W.1 (cH l a) u x ∧
    (((r : ReducedImageSubring D i) : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩}
  zero_mem' := ⟨0, (ResidueDiscSubring D i).zero_mem, congruentToMaximalConstant_zero, by
    rw [show (⟨0, (ResidueDiscSubring D i).zero_mem.1⟩ : D.w) = 0 from rfl, map_zero]; rfl⟩
  add_mem' := by
    rintro r r' ⟨x, hx, hm, e⟩ ⟨x', hx', hm', e'⟩
    refine ⟨x + x', (ResidueDiscSubring D i).add_mem hx hx', congruentToMaximalConstant_add hm hm', ?_⟩
    rw [show (⟨x + x', ((ResidueDiscSubring D i).add_mem hx hx').1⟩ : D.w) = ⟨x, hx.1⟩ + ⟨x', hx'.1⟩ from rfl, map_add, ← e, ← e']
    rfl
  smul_mem' := by
    intro c r hr
    obtain ⟨x', hx', e'⟩ := (mem_reducedImageSubring D i _).1 c.2
    obtain ⟨x, hx, hm, e⟩ := hr
    refine ⟨x' * x, (ResidueDiscSubring D i).mul_mem hx' hx, congruentToMaximalConstant_mul (hO W) (hx'.2 W (a i) hW rfl) hm, ?_⟩
    have h2 : ps D ⟨x' * x, ((ResidueDiscSubring D i).mul_mem hx' hx).1⟩ = ps D ⟨x', hx'.1⟩ * ps D ⟨x, hx.1⟩ := by
      rw [← map_mul]; rfl
    rw [smul_eq_mul, coe_mul_reducedImageSubring, h2, ← e, ← e']

end ReducedPlaceImageRing
end G
end PadicSections
