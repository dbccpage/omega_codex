import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.Tripod

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def FsHOut {K : Type} [Field K] (p l : ℕ)
    (ps : HE.GK K → (MarkedLineTower l (a0 (kF (K := K) p)) ≃+* MarkedLineTower l (a0 (kF (K := K) p)))) : Prop :=
  (∃ pi : MarkedLineTower l (a0 (kF (K := K) p)) →+* HE.Cl K, ∀ g x, pi (ps g x) = g (pi x)) ∨
  (∃ W : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS (a0 (kF (K := K) p))),
    twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) (ptS (a0 (kF (K := K) p))) _ W.1 ∧
    ∀ g y, ps g y ∈ W.1 ↔ y ∈ W.1) ∨
  ∀ g ∈ HE.barPart (K := K) p ⊤, ps g = 1

def FiniteSupportEquivariantMap : Prop :=
  ∀ (l p : ℕ), p.Prime → l.Prime → l ≠ p → Adm l p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ ps, FsPs (K := K) p l ps → ∀ S : Set (ValuationSubring K), S.Finite → ∀ x V,
    FsLoc p l ps S x V → FsHOut p l ps

def EquivariantMapOrTrivialSection : Prop :=
  ∀ (l p : ℕ), p.Prime → l.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ ps, FsPs (K := K) p l ps → ∀ S : Set (ValuationSubring K), S.Finite → ∀ x V,
    FsLoc p l ps S x V →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ¬ IsCuspPt (x u)) →
    (∃ pi : MarkedLineTower l (a0 (kF (K := K) p)) →+* HE.Cl K, ∀ g x, pi (ps g x) = g (pi x)) ∨
    ∀ g ∈ HE.barPart (K := K) p ⊤, ps g = 1

theorem finiteSupportEquivariantMap_of_trichotomy (hKF : ConstantsAlgClosedFrobeniusFixed) (hSH : ExistsTowerSheafRepresentation) (hCore : FiniteCuspPlacesOrAllExceptional) (hLa : CuspFixedOrSectionGeometricallyTrivial)
    (hTRI : EquivariantMapOrTrivialSection) (hV : ExistsValuationOverPrime) : FiniteSupportEquivariantMap := by
  intro l p hp hl hlp hAdm ka K _ _ _ _ _ hFF ps hps S hS x V hLoc
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hAC, hCh, hFin⟩ := hKF p ka K hp hFF
  haveI := hAC
  haveI := hCh
  obtain ⟨v, hv⟩ := hV l p hp hlp
  obtain ⟨D, E, _, _, _, j, rh, hD, hRh⟩ := hSH l p hp hlp hAdm v hv (kF (K := K) p) hFin
  letI : TopologicalSpace E := moduleTopology ℚ_[l] E
  haveI : IsModuleTopology ℚ_[l] E := ⟨rfl⟩
  obtain ⟨Z, hZ, hdich⟩ := hCore l p hp hlp v hv ka K hFF D E j rh hD hRh ps hps S hS x V hLoc
  rcases hdich with hfin | hall
  · set S' := S ∪ {w : ValuationSubring K | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧
        HE.below u = w ∧ HE.below u ∉ S ∧ IsCuspPt (x u)} with hS'
    have hLoc' : FsLoc p l ps S' x V := fun u hu hu' => hLoc u hu (fun h => hu' (Or.inl h))
    have hno : ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S' → ¬ IsCuspPt (x u) := by
      intro u hu hu' hc
      exact hu' (Or.inr ⟨u, hu, rfl, fun h => hu' (Or.inl h), hc⟩)
    rcases hTRI l p hp hl hlp ka K hFF ps hps S' (hS.union hfin) x V hLoc' hno with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases hLa l p hp hl hlp ka K hFF ps hps S hS x V hLoc Z hZ hall with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end FiniteSupportSections
end G
end PadicSections
