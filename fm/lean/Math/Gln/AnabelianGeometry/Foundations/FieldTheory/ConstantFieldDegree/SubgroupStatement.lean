import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

def ConstantsAreFrobeniusRoots : Prop := ∀ (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K], B.IsFunField ka K → ∀ M : IntermediateField K (HE.Cl K),
    FiniteDimensional K M → ∃ d0 : ℕ, 0 < d0 ∧
      ∀ c : HE.Cl K, (c ∈ M ∧ c ∈ HE.kSet (K := K) p) ↔ c ^ (p ^ d0) = c

def FrobeniusPowerLifts : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p]
    (M : IntermediateField E (HE.Cl E)) (n k : ℕ), 1 ≤ n →
    (∀ c ∈ M, c ^ (p ^ n) = c → c ^ (p ^ k) = c) →
    ∃ g ∈ M.fixingSubgroup, ∀ c : HE.Cl E, c ^ (p ^ n) = c → g c = c ^ (p ^ k)

def ProfiniteDegreeOfLevels : Prop := AbsoluteGaloisCompact → ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
    (M : IntermediateField E (HE.Cl E)) (b : ProfiniteInteger),
    (∀ n : ℕ+, ∃ g ∈ M.fixingSubgroup, ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c →
      g c = c ^ (p ^ (b.1 n).val)) →
    ∃ g ∈ M.fixingSubgroup, HE.CDegIs p g b

def KrullNhdsContainsCoset : Prop := ∀ (E : Type) [Field E] (M : IntermediateField E (HE.Cl E)),
    FiniteDimensional E M → ∀ (g : HE.GK E) (U : Set (HE.GK E)), IsOpen U → g ∈ U →
    ∃ L : IntermediateField E (HE.Cl E), FiniteDimensional E L ∧ M ≤ L ∧
      ∀ h ∈ L.fixingSubgroup, g * h ∈ U

end G
end PadicSections

end
