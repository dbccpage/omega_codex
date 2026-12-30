import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.KummerFamily
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.RootsOfUnityAlignment

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def alignedEquivariantPoints {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K)) (bU : PointsAtPlaces p K n) : Prop :=
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ (g : HE.GK K) i,
    Option.map (fun x => ((x : HR.kF (K := K) p) : HE.Cl K)) (bU (HE.act g u) i) =
      Option.map (fun x => g ((x : HR.kF (K := K) p) : HE.Cl K)) (bU u i)) ∧
  ((GenusZeroPrimeToP.closurePlacesOffSet S).Nonempty → ∃ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d0 b0 al0, isMarkedProEllDatum p l π c u0 d0 b0 al0 ∧
    ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d b al si, isMarkedProEllDatum p l π c u d b al ∧ isAlignmentOfProEllData p l π b0 al0 b al si ∧
      ∀ i, bU u i = (b i).map si)

def existsAlignedEquivariantPoints : Prop :=
  CofN fun p l K _ E _ _ _ π n c S => ∃ bU : PointsAtPlaces p K n, alignedEquivariantPoints p l π c S bU

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
