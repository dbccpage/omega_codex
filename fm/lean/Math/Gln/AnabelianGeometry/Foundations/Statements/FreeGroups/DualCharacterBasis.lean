import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.LiftGroupProfinite
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.RootsInTower
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def BasisOfDualCharacters : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (y : Fin m → H) (χ : Fin m → H →* Multiplicative (ZMod l)), (∀ r, IsOpen ((χ r).ker : Set H)) →
  (∀ r s : Fin m, χ r (y s) = 1 ↔ r ≠ s) → CgFreeOn l y
def CharacterKernelBasis : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (e : ℕ) (i : Fin m) (χ : H →* Multiplicative (ZMod (l ^ e))), IsOpen (χ.ker : Set H) → orderOf (χ (x i)) = l ^ e →
  (∀ k, k ≠ i → χ (x k) = 1) → CgProL l χ.ker ∧ ∃ (m' : ℕ) (ν : Fin m' ≃ Option ({k : Fin m // k ≠ i} × Fin (l ^ e))) (z : Fin m' → χ.ker), CgFreeOn l z ∧
    ∀ r : Fin m', (z r : H) = (ν r).elim (x i ^ l ^ e) fun q => x i ^ q.2.1 * x q.1.1 * (x i ^ q.2.1)⁻¹
def KummerCoverGroupFreeOfDualBasis : Prop := AuxiliaryStatementNine → AuxiliaryStatementSeventeen → SUnitRootsInTower → BasisOfDualCharacters → CharacterKernelBasis → KummerCoverGroupFree

end PuncturedLineSections
end G
end PadicSections
