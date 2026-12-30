import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G

open NrLE

def TripodGeometricGroup : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (K : Type) [Field K] [NumberField K],
    IsTopologicalGroup (Fin0.TripodPairGroup K l) ∧
    CompactSpace (Fin0.Tpi K l).ker ∧ T2Space (Fin0.Tpi K l).ker ∧
    (∀ [IsTopologicalGroup (Fin0.TripodPairGroup K l)],
      Sep (Fin0.Tpi K l).ker ∧
      (∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm (Fin0.Tpi K l).ker j, ∀ N : ℕ, N ≠ 0 →
        y ^ N ∈ ClosedLowerCentralTerm (Fin0.Tpi K l).ker (j + 1) → y ∈ ClosedLowerCentralTerm (Fin0.Tpi K l).ker (j + 1))) ∧
    (∀ z : (Fin0.Tpi K l).ker, (∀ y : (Fin0.Tpi K l).ker, z * y = y * z) → z = 1) ∧
    Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => q.1 * (q.2 : Fin0.TripodPairGroup K l) * q.1⁻¹)

end G
end PadicSections
