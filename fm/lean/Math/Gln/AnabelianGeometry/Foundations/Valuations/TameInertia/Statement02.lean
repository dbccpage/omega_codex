import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def inG {K : Type} [Field K] (w : ValuationSubring (HE.Cl K)) : Subgroup (HE.GK K) :=
  Subgroup.closure {i | HE.InertAt i w}

def TmL : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (N' : Subgroup (HE.GK K)) [N'.Normal], IsOpen (N' : Set (HE.GK K)) →
  ∀ (w : ValuationSubring (HE.Cl K)) (x : B.HPlace ka K), HE.below w = x.1 →
    ¬ p ∣ Nat.card ((inG w).map (QuotientGroup.mk' N')) →
    (∀ i i' : HE.GK K, HE.InertAt i w → HE.InertAt i' w →
      (QuotientGroup.mk' N' (i * i') : HE.GK K ⧸ N') = QuotientGroup.mk' N' (i' * i)) ∧
    ∀ gg i : HE.GK K, HE.FrobAt gg w → HE.InertAt i w →
      (QuotientGroup.mk' N' (gg * i * gg⁻¹) : HE.GK K ⧸ N') =
        QuotientGroup.mk' N' i ^ Nat.card (IsLocalRing.ResidueField x.1)

def PrimeToPCharacterConductor : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (xi : HE.GK K →* (PadicAlgCl l)ˣ), IsOpen ((xi.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, xi g ^ n = 1) →
  ∀ M' : Finset (B.HPlace ka K),
    (∀ x : B.HPlace ka K, x ∈ M' ↔ ∃ w : ValuationSubring (HE.Cl K), HE.below w = x.1 ∧
      ∃ i, HE.InertAt i w ∧ xi i ≠ 1) →
    ∃ ch : Ide ka K →* (PadicAlgCl l)ˣ, IsHecke M' ch ∧ GalOf pi M' ch xi ∧ HeckeConductorPlaces M' ch = M'

def EtRamL : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    IsHecke M ch → GalOf pi M ch et →
  ∀ x ∈ HeckeConductorPlaces M ch, ∃ w : ValuationSubring (HE.Cl K), HE.below w = x.1 ∧
    ∃ i, HE.InertAt i w ∧ et i ≠ 1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
