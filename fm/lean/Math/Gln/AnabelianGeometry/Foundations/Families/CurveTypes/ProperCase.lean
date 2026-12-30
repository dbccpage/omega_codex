import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.ProperCaseReduction
import Gln.AnabelianGeometry.Foundations.Families.Statements.AllGenera
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Main
import Gln.AnabelianGeometry.Foundations.Families.DecompositionAction.Main
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.InnerActionSubgroup

noncomputable section

namespace PadicSections
namespace G
namespace HR

open FamCut

def UnpuncturedFamilyRoots : Prop := ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∀ C : CurveFamilyAnyGenus p l 0 K π, C.g = g → IsCurveFamilyWithTransports p l 0 π c PL C →
    ∃ ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p, PrimitiveCompatibleInvariantProperCase C PL ze

theorem proper_family_of_unpuncturedFamilyRoots (hZ : UnpuncturedFamilyRoots) : CurveFamilyProperCase := by
  intro p l g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy
  obtain ⟨C, hg, h1, h2, h3, h4, h5, h6, h7⟩ :=
    curveFamilyWithTransportsExists_of_decompositionActs FrobeniusDatumAction.decompositionActsOnCurve_holdsB p l 0 g ka K E π c S₀ PL hy
  obtain ⟨ze, hze⟩ := hZ p l g ka K E π c S₀ PL hy C hg ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨C, fun m b => (inner_mod_frattini_isSubgroup l K E π m b).choose, ze, hg,
    ⟨h1, h2, h3, h4, h5, h6, h7, fun m b g => (inner_mod_frattini_isSubgroup l K E π m b).choose_spec g,
      fun h0 => absurd h0 (lt_irrefl 0)⟩, hze⟩

end HR
end G
end PadicSections
