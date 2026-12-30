import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.AdmissiblePairs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.LocalSectionStatements

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def ConstantsAlgClosedFrobeniusFixed : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → B.IsFunField ka K →
    IsAlgClosed (kF (K := K) p) ∧ CharP (kF (K := K) p) p ∧
    ∀ c : kF (K := K) p, ∃ n : ℕ, 1 ≤ n ∧ c ^ (p ^ n) = c

def TripodReductionToConstantTower : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin 3 → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a))
    (S₀ : Set (ValuationSubring K)) (ty : ValuationSubring (HE.Cl K) → Option (Fin 3)),
  FiniteSupportHypotheses p l 3 ka K a s S₀ ty →
  ∃ ps, FsPs (K := K) p l ps ∧ ∃ S : Set (ValuationSubring K), S.Finite ∧ S₀ ⊆ S ∧ ∃ x V,
    FsLoc p l ps S x V ∧
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → (IsCuspPt (x u) ↔ ty u ≠ none)) ∧
    ((∃ W : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
        (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS (a0 (kF (K := K) p))),
      twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) (ptS (a0 (kF (K := K) p))) _ W.1 ∧
      ∀ g y, ps g y ∈ W.1 ↔ y ∈ W.1) →
     ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) (ptS a) _ W.1 ∧ ∀ g x, s g x ∈ W.1 ↔ x ∈ W.1) ∧
    ((∀ g ∈ HE.barPart (K := K) p ⊤, ps g = 1) →
     ∀ g ∈ HE.barPart (K := K) p ⊤, ∀ (σ : MarkedLineGaloisGroup l a) x, s g (σ x) = σ (s g x))

def ExistsValuationOverPrime : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∃ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1

theorem tripodFiniteSupport_of_reduction (hKF : ConstantsAlgClosedFrobeniusFixed) (hSH : ExistsTowerSheafRepresentation) (hCore : FiniteCuspPlacesOrAllExceptional) (hLa : CuspFixedOrSectionGeometricallyTrivial)
    (hRed : TripodReductionToConstantTower) (hV : ExistsValuationOverPrime) : TripodFiniteSupportTrichotomy := by
  intro p l ka K _ _ _ _ _ a s S₀ ty hH
  have hH' := hH
  obtain ⟨hp, hl, hpl, hAdm, -, hFF, -⟩ := hH
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hAC, hCh, hFin⟩ := hKF p ka K hp hFF
  haveI := hAC
  haveI := hCh
  obtain ⟨ps, hps, S, hSfin, hSS, x, V, hLoc, hCu, hW, hBar⟩ := hRed p l ka K a s S₀ ty hH'
  obtain ⟨v, hv⟩ := hV l p hp hpl.symm
  obtain ⟨D, E, _, _, _, j, rh, hD, hRh⟩ := hSH l p hp hpl.symm hAdm v hv (kF (K := K) p) hFin
  letI : TopologicalSpace E := moduleTopology ℚ_[l] E
  haveI : IsModuleTopology ℚ_[l] E := ⟨rfl⟩
  obtain ⟨Z, hZ, hdich⟩ := hCore l p hp hpl.symm v hv ka K hFF D E j rh hD hRh ps hps S hSfin x V hLoc
  rcases hdich with hfin | hall
  · left
    refine (hfin.union hSfin).subset ?_
    rintro w ⟨u, hu, rfl, hu0, hty⟩
    by_cases hS : HE.below u ∈ S
    · exact Or.inr hS
    · exact Or.inl ⟨u, hu, rfl, hS, (hCu u hu hS).2 hty⟩
  · rcases hLa l p hp hl hpl.symm ka K hFF ps hps S hSfin x V hLoc Z hZ hall with hW' | hb
    · exact Or.inr (Or.inl (hW hW'))
    · exact Or.inr (Or.inr (hBar hb))

end FiniteSupportSections
end G
end PadicSections
