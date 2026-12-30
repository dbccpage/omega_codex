import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G

def CuspGeneratorsGenerate : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (K : Type) [Field K] [NumberField K],
  ∃ x : Fin 2 → (Fin0.Tpi K l).ker, NrLE.Gen x ∧
    ∀ (p : ℕ), p.Prime → p ≠ l → ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) →
    ∀ e : Fin0.TripodPairGroup K l, HE.Fr p (Fin0.Tpi K l e) u 1 →
      ∀ i, ∃ g ∈ (Fin0.Tpi K l).ker,
        e * ((x i : Fin0.TripodPairGroup K l)) * e⁻¹ = g * (x i : Fin0.TripodPairGroup K l) ^ p * g⁻¹

end G
end PadicSections
