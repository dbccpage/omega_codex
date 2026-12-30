import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Transport
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.InertiaGenerators
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeMagnus
import Gln.AnabelianGeometry.Foundations.GroupTheory.MagnusMap.CommutatorMembership
import Gln.AnabelianGeometry.Foundations.GroupTheory.MagnusMap.TruncatedMagnusMap
import Gln.AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.LyndonSpan
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B

def InertiaDualCharacters : Prop :=
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (l n : ℕ) (a : Fin n → Option k'), l.Prime → (l : k') ≠ 0 →
    ∀ hn : 3 ≤ n, HR.PtNorm a → ∀ x : Fin n → HR.MarkedLineGaloisGroup l a, PuncturedLineFrobeniusOrbits.AreInertiaGenerators l a x →
    ∀ c : ℕ, 1 ≤ c →
      (∃ δ : Fin (n - 1) → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))), (∀ i, Continuous (δ i)) ∧
        (∀ i m : Fin (n - 1), δ i (x (Fin.castLE (Nat.sub_le n 1) m)) =
          Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ c)) else 0)) ∧
        ∀ i, IsUnit (Multiplicative.toAdd (δ i (x ⟨n - 1, by omega⟩)))) ∧
      ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)), Continuous χ → Continuous χ' →
        (∀ m : Fin (n - 1), χ (x (Fin.castLE (Nat.sub_le n 1) m)) = χ' (x (Fin.castLE (Nat.sub_le n 1) m))) →
        χ = χ'

def LowerCentralGradedTorsionFree : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ), 3 ≤ n → ∀ (p : ℕ) (k : Type) [Field k], IsAlgClosureFiniteField p l k →
  ∀ a : Fin n → Option k, HR.PtNorm a →
    ∀ j, 1 ≤ j → ∀ y ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) j, ∀ N : ℕ, N ≠ 0 →
      y ^ N ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) (j + 1) → y ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) (j + 1)

end TypeZeroMarkedElements
end G
end PadicSections
