import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Datum

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR SpecialisationDatum

def SpecialisedInertiaLeStabiliser : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
    Over l a (a i) W →
    ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
      Over l (abar u a) (abar u a i) Wb ∧
      (twStab W).map D.sp.toMulEquiv.toMonoidHom ≤ twStab Wb

def SpecialisedInertiaEqStabiliser : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a))),
    Over l a (a i) W → Over l (abar u a) (abar u a i) Wb →
    (twStab W).map D.sp.toMulEquiv.toMonoidHom ≤ twStab Wb →
    (twStab W).map D.sp.toMulEquiv.toMonoidHom = twStab Wb

def CanonicalGeneratorsCorrespond : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a))),
    Over l a (a i) W → Over l (abar u a) (abar u a i) Wb →
    (twStab W).map D.sp.toMulEquiv.toMonoidHom = twStab Wb →
    ∀ (b : ℕ) (ze : HE.Cl K) (hz : ze ∈ u) (si : MarkedLineGaloisGroup l a), ze ^ (l ^ b) = 1 →
      (FrattiniFrame.IsCanonicalGeneratorAtLevel l b ze W si ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (res u ze hz) Wb (D.sp si))

theorem specialisationRespectsInertia_of (hL : SpecialisedInertiaLeStabiliser) (hE : SpecialisedInertiaEqStabiliser) (hC : CanonicalGeneratorsCorrespond) : SpecialisationRespectsInertia := by
  intro K _ p l n a u hl hn ha hu D i W hW
  obtain ⟨Wb, hWb, hle⟩ := hL K p l n a u hl hn ha hu D i W hW
  have heq := hE K p l n a u hl hn ha hu D i W Wb hW hWb hle
  exact ⟨Wb, hWb, heq, fun b ze hz si hze => hC K p l n a u hl hn ha hu D i W Wb hW hWb heq b ze hz si hze⟩

end G
end PadicSections
